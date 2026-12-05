//! `axiomata`: run every axiom's checks, report their status, guard locked axioms.

use axiomata_cli::guard::{self, CheckOutcome, Decision};
use axiomata_cli::model::{self, AxiomReport, CheckRecord, Status, crate_of};
use axiomata_cli::workspace::{self, Scope};
use axiomata_cli::{kani, lock};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::io::{IsTerminal, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const USAGE: &str = "\
axiomata: state what must be true, and check it.

Usage:
  axiomata check [options]   Run every check, report each axiom's status, verify lockfiles.
  axiomata lock [options]    Run every check, then approve the current locked axioms by
                             writing each package's axiomata.lock. Commit them to make it count.

  axiomata explain <ID>      Show an axiom in full, as of the last check.
  axiomata hook <event>      For Claude Code hooks: `pre-tool-use` or `stop`. Reads the
                             hook's JSON on stdin.

  axiomata --version         Print the version.

Options:
  -v, --verbose          Also show formal statements and every check.
      --json             Print the manifest instead of the report.
  -p, --package <name>   Check only this workspace member (repeatable).
      --workspace        Check every workspace member, wherever it's run.

In a package's directory, the run covers that package. At a workspace root that isn't a
package, it covers every member. Writes .axiomata/manifest.json for other tools to read.";

struct Options {
    verbose: bool,
    json: bool,
    packages: Vec<String>,
    all: bool,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mode = match args.first().map(String::as_str) {
        Some("-V" | "--version") => {
            println!("axiomata {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        Some("hook") => return hook(args.get(1).map(String::as_str)),
        Some("explain") => return explain(args.get(1).map(String::as_str)),
        Some("check") => Mode::Check,
        Some("lock") => Mode::Lock,
        Some("-h" | "--help" | "help") | None => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Some(other) => {
            eprintln!("unknown command `{other}`\n\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let mut options = Options {
        verbose: false,
        json: false,
        packages: Vec::new(),
        all: false,
    };
    let mut rest = args.iter().skip(1);
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "-v" | "--verbose" => options.verbose = true,
            "--json" => options.json = true,
            "--workspace" => options.all = true,
            "-p" | "--package" => match rest.next() {
                Some(name) => options.packages.push(name.clone()),
                None => {
                    eprintln!("axiomata: {arg} needs a package name");
                    return ExitCode::from(2);
                }
            },
            other => {
                eprintln!("axiomata: unknown option `{other}`\n\n{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    run(mode, &options)
}

#[derive(PartialEq)]
enum Mode {
    Check,
    Lock,
}

fn run(mode: Mode, options: &Options) -> ExitCode {
    let paint = Paint(std::io::stdout().is_terminal());
    let scope = match workspace::resolve(&options.packages, options.all) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("axiomata: {e}");
            return ExitCode::from(2);
        }
    };
    let out = scope.root.join(".axiomata").join("run");
    let _ = std::fs::remove_dir_all(&out);
    if let Err(e) = std::fs::create_dir_all(&out) {
        eprintln!("axiomata: cannot create {}: {e}", out.display());
        return ExitCode::from(2);
    }

    if !options.json {
        eprintln!("{}", paint.dim("Running checks (cargo test)…"));
    }
    let mut cargo = Command::new("cargo");
    cargo.args(["test", "--no-fail-fast"]);
    for p in &scope.packages {
        cargo.args(["-p", &p.name]);
    }
    let test = match cargo
        .env("AXIOMATA_OUT", &out)
        .current_dir(&scope.root)
        .output()
    {
        Ok(o) => o,
        Err(e) => {
            eprintln!("axiomata: could not run cargo: {e}");
            return ExitCode::from(2);
        }
    };
    let stderr = String::from_utf8_lossy(&test.stderr);
    if stderr.contains("could not compile") {
        eprintln!("{stderr}");
        eprintln!("axiomata: the code does not compile, so no checks ran.");
        return ExitCode::from(2);
    }

    let mut run = match model::load(&out) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("axiomata: cannot read results: {e}");
            return ExitCode::from(2);
        }
    };
    if run.axioms.is_empty() {
        eprintln!("axiomata: no axioms found. Declare some with `axiomata::axioms! {{ ... }}`.");
        return ExitCode::from(2);
    }
    for a in &mut run.axioms {
        a.package = scope
            .package_of_crate(crate_of(&a.module))
            .map(|p| p.name.clone())
            .unwrap_or_else(|| "?".into());
    }

    let kani_note = run_proofs(&scope, &mut run.checks, &paint);
    let source_problems =
        model::fill_dependency_hashes(&mut run.checks, &scope.workspace_root, |krate| {
            scope.roots_of(krate)
        });

    let (reports, mut problems) = model::evaluate(&run);
    problems.extend(source_problems);
    if !test.status.success() && !run.checks.iter().any(|c| c.status == "failed") {
        problems.push("cargo test reported failures in tests that support no axiom".into());
    }

    let lockable: Vec<_> = scope
        .packages
        .iter()
        .filter(|p| {
            reports.iter().any(|r| r.def.package == p.name) || p.dir.join(lock::FILE).exists()
        })
        .collect();
    let of_package = |name: &str| -> Vec<AxiomReport> {
        reports
            .iter()
            .filter(|r| r.def.package == name)
            .cloned()
            .collect()
    };

    if mode == Mode::Lock {
        let mut built = Vec::new();
        for p in &lockable {
            let package_reports = of_package(&p.name);
            let has_locked = package_reports.iter().any(|r| r.def.state == "locked");
            if !has_locked && !p.dir.join(lock::FILE).exists() {
                continue;
            }
            match lock::build(&package_reports) {
                Ok(l) => built.push((p.dir.join(lock::FILE), l)),
                Err(e) => {
                    eprintln!("axiomata: not locking anything: {e}");
                    return ExitCode::FAILURE;
                }
            }
        }
        let mut approved = 0;
        for (path, l) in &built {
            if let Err(e) = std::fs::write(path, lock::to_toml(l)) {
                eprintln!("axiomata: cannot write {}: {e}", path.display());
                return ExitCode::from(2);
            }
            approved += l.axioms.len();
        }
        println!(
            "Approved {approved} locked axiom(s) in {} lockfile(s). Commit them to make the approval count.",
            built.len()
        );
        return ExitCode::SUCCESS;
    }

    let mut verdict = lock::Verdict::default();
    for p in &lockable {
        let path = p.dir.join(lock::FILE);
        let lockfile = match std::fs::read_to_string(&path) {
            Ok(text) => match toml::from_str::<lock::Lockfile>(&text) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("axiomata: {} is unreadable: {e}", path.display());
                    return ExitCode::from(2);
                }
            },
            Err(_) => lock::Lockfile::default(),
        };
        let v = lock::verify(&lockfile, &of_package(&p.name));
        verdict.violations.extend(v.violations);
        verdict.notes.extend(v.notes);
    }

    let manifest = write_manifest(&scope, &reports, &verdict, &problems);
    if options.json {
        println!("{}", serde_json::to_string_pretty(&manifest).unwrap());
    } else {
        print_report(
            &scope,
            &reports,
            &verdict,
            &problems,
            kani_note,
            options.verbose,
            &paint,
        );
    }

    let failing = reports.iter().any(|r| r.status == Status::Failing);
    let fatal = problems.iter().any(|p| model::is_fatal(p));
    if failing || fatal || !verdict.violations.is_empty() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// Runs Kani once for each package with proofs, if Kani is installed, and fills in results.
/// Returns a note for the report when proofs could not run.
fn run_proofs(scope: &Scope, checks: &mut [CheckRecord], paint: &Paint) -> Option<String> {
    let proofs = checks.iter().filter(|c| c.tier == "proof").count();
    if proofs == 0 {
        return None;
    }
    let installed = Command::new("cargo")
        .args(["kani", "--version"])
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !installed {
        return Some(format!(
            "Kani is not installed, so {proofs} proof check(s) did not run. \
             Install: cargo install --locked kani-verifier && cargo kani setup"
        ));
    }
    let mut notes = Vec::new();
    for package in &scope.packages {
        let in_package = |c: &CheckRecord| package.crates.iter().any(|k| k == crate_of(&c.module));
        if !checks.iter().any(|c| c.tier == "proof" && in_package(c)) {
            continue;
        }
        eprintln!(
            "{}",
            paint.dim(&format!("Running proofs in {} (cargo kani)…", package.name))
        );
        match Command::new("cargo")
            .args(["kani", "-p", &package.name])
            .current_dir(&scope.root)
            .output()
        {
            Ok(out) => {
                let results = kani::parse(&String::from_utf8_lossy(&out.stdout));
                let mut mine: Vec<CheckRecord> =
                    checks.iter().filter(|c| in_package(c)).cloned().collect();
                kani::apply(&results, &mut mine);
                for c in checks.iter_mut().filter(|c| in_package(c)) {
                    if let Some(updated) = mine.iter().find(|m| m.path() == c.path()) {
                        c.status = updated.status.clone();
                        c.message = updated.message.clone();
                    }
                }
            }
            Err(e) => notes.push(format!(
                "cargo kani failed to start for {}: {e}",
                package.name
            )),
        }
    }
    (!notes.is_empty()).then(|| notes.join("\n"))
}

fn write_manifest(
    scope: &Scope,
    reports: &[AxiomReport],
    verdict: &lock::Verdict,
    problems: &[String],
) -> serde_json::Value {
    let count = |s: Status| reports.iter().filter(|r| r.status == s).count();
    let manifest = json!({
        "version": 1,
        "scope": scope.label(),
        "packages": scope.packages.iter().map(|p| &p.name).collect::<Vec<_>>(),
        "summary": {
            "axioms": reports.len(),
            "holds": count(Status::Holds),
            "failing": count(Status::Failing),
            "assumed": count(Status::Assumed),
            "unchecked": count(Status::Unchecked),
            "unverified": count(Status::Unverified),
            "retired": count(Status::Retired),
        },
        "axioms": reports,
        "lock": {
            "ok": verdict.violations.is_empty(),
            "violations": verdict.violations,
            "notes": verdict.notes,
        },
        "problems": problems,
    });
    let path = scope.root.join(".axiomata").join("manifest.json");
    if let Err(e) = std::fs::write(&path, serde_json::to_string_pretty(&manifest).unwrap()) {
        eprintln!("axiomata: cannot write {}: {e}", path.display());
    }
    manifest
}

fn print_report(
    scope: &Scope,
    reports: &[AxiomReport],
    verdict: &lock::Verdict,
    problems: &[String],
    kani_note: Option<String>,
    verbose: bool,
    paint: &Paint,
) {
    let id_w = reports.iter().map(|r| r.def.id.len()).max().unwrap_or(0);
    println!("\n{}", paint.bold(&format!("axiomata · {}", scope.label())));

    let mut current_package = None;
    for r in reports {
        if current_package != Some(&r.def.package) {
            current_package = Some(&r.def.package);
            if scope.workspace {
                println!("\n {}", paint.bold(&r.def.package));
            } else {
                println!();
            }
        }
        let status = match r.status {
            Status::Holds => paint.green(r.status.label()),
            Status::Failing => paint.red(r.status.label()),
            Status::Unverified | Status::Unchecked => paint.yellow(r.status.label()),
            _ => paint.dim(r.status.label()),
        };
        let mut extra = Vec::new();
        if let Some(t) = &r.tier {
            extra.push(format!("by {t}"));
        }
        let not_run = r.checks.iter().filter(|c| c.status == "not_run").count();
        if not_run > 0 {
            extra.push(format!("{not_run} proof not run"));
        }
        if r.def.origin == "agent" {
            extra.push("proposed by agent, needs review".into());
        }
        if !r.at_risk_from.is_empty() {
            extra.push(format!(
                "at risk: depends on failing {}",
                r.at_risk_from.join(", ")
            ));
        }
        // NOTE: pad before painting so ANSI codes don't break alignment.
        let status_pad = " ".repeat(10usize.saturating_sub(r.status.label().len()));
        println!(
            "  {:id_w$}  {:10}  {:8}  {status}{status_pad}  {}",
            r.def.id,
            r.def.kind,
            r.def.state,
            paint.dim(&extra.join(" · ")),
        );
        let statement = if verbose {
            r.def.statement.clone()
        } else {
            truncate(&r.def.statement, 90)
        };
        println!("  {:id_w$}  {}", "", paint.dim(&statement));
        if verbose {
            if let Some(f) = &r.def.formal {
                println!("  {:id_w$}  {}", "", paint.dim(f));
            }
            for c in &r.checks {
                println!(
                    "  {:id_w$}    {} {:8} {}",
                    "",
                    match c.status.as_str() {
                        "passed" => paint.green("✓"),
                        "failed" => paint.red("✗"),
                        _ => paint.yellow("·"),
                    },
                    c.tier,
                    paint.dim(&c.path())
                );
            }
        }
    }

    let failures: Vec<_> = reports
        .iter()
        .flat_map(|r| r.checks.iter().filter(|c| c.status == "failed"))
        .collect();
    if !failures.is_empty() {
        println!("\n{}", paint.red("Failing checks"));
        for c in failures {
            println!("  {}  {}  ({}:{})", c.axiom, c.path(), c.file, c.line);
            if let Some(m) = &c.message {
                for line in m.lines().take(6) {
                    println!("      {}", paint.dim(line));
                }
            }
        }
    }

    println!();
    if verdict.violations.is_empty() {
        println!(
            "{} {}",
            paint.green("Lock ok"),
            paint.dim("(no unapproved changes to locked axioms)")
        );
    } else {
        println!(
            "{}",
            paint.red("Lock violations (need approval with `axiomata lock`)")
        );
        for v in &verdict.violations {
            println!("  {v}");
        }
    }
    for n in &verdict.notes {
        println!("  {}", paint.dim(&format!("note: {n}")));
    }
    for p in problems {
        if model::is_fatal(p) {
            println!("{} {p}", paint.red("error:"));
        } else {
            println!("{} {p}", paint.yellow("problem:"));
        }
    }
    if let Some(n) = kani_note {
        println!("{}", paint.dim(&n));
    }

    let count = |s: Status| reports.iter().filter(|r| r.status == s).count();
    let mut parts = Vec::new();
    for (s, word) in [
        (Status::Holds, "hold"),
        (Status::Failing, "failing"),
        (Status::Assumed, "assumed"),
        (Status::Unchecked, "unchecked"),
        (Status::Unverified, "unverified"),
        (Status::Retired, "retired"),
    ] {
        let n = count(s);
        if n > 0 {
            parts.push(format!("{n} {word}"));
        }
    }
    println!("\n{} axioms: {}", reports.len(), parts.join(" · "));
    println!("{}", paint.dim("Manifest: .axiomata/manifest.json"));
}

fn truncate(s: &str, max: usize) -> String {
    let first = s.lines().next().unwrap_or("");
    if first.chars().count() <= max && !s.contains('\n') {
        first.to_string()
    } else {
        let cut: String = first.chars().take(max - 1).collect();
        format!("{cut}…")
    }
}

struct Paint(bool);

impl Paint {
    fn wrap(&self, code: &str, s: &str) -> String {
        if self.0 {
            format!("\x1b[{code}m{s}\x1b[0m")
        } else {
            s.to_string()
        }
    }
    fn bold(&self, s: &str) -> String {
        self.wrap("1", s)
    }
    fn dim(&self, s: &str) -> String {
        self.wrap("2", s)
    }
    fn green(&self, s: &str) -> String {
        self.wrap("32", s)
    }
    fn red(&self, s: &str) -> String {
        self.wrap("31", s)
    }
    fn yellow(&self, s: &str) -> String {
        self.wrap("33", s)
    }
}

fn hook(event: Option<&str>) -> ExitCode {
    let mut input = String::new();
    let _ = std::io::stdin().read_to_string(&mut input);
    let input: serde_json::Value = serde_json::from_str(&input).unwrap_or_default();
    match event {
        Some("pre-tool-use") => {
            let tool = input["tool_name"].as_str().unwrap_or("");
            if let Decision::Deny(reason) = guard::pre_tool_use(tool, &input["tool_input"]) {
                let out = json!({
                    "hookSpecificOutput": {
                        "hookEventName": "PreToolUse",
                        "permissionDecision": "deny",
                        "permissionDecisionReason": reason,
                    }
                });
                println!("{out}");
            }
            ExitCode::SUCCESS
        }
        Some("stop") => {
            let cwd = input["cwd"]
                .as_str()
                .map(PathBuf::from)
                .or_else(|| std::env::current_dir().ok())
                .unwrap_or_default();
            let already_blocked = input["stop_hook_active"].as_bool().unwrap_or(false);
            let root = git(&cwd, &["rev-parse", "--show-toplevel"])
                .map(|r| PathBuf::from(r.trim()))
                .unwrap_or(cwd);
            let record = root.join(".axiomata").join("last-passing-tree");
            let tree = tree_fingerprint(&root);
            let changed = match (&tree, std::fs::read_to_string(&record)) {
                (Some(t), Ok(last)) => *t != last.trim(),
                _ => true,
            };
            let outcome = changed.then(|| run_check_for_hook(&root));
            if outcome == Some(CheckOutcome::Passed)
                && let Some(t) = &tree
            {
                let _ = std::fs::create_dir_all(root.join(".axiomata"));
                let _ = std::fs::write(&record, t);
            }
            match guard::stop(changed, outcome.as_ref(), already_blocked) {
                Decision::Deny(reason) => {
                    println!("{}", json!({ "decision": "block", "reason": reason }))
                }
                Decision::Warn(message) => println!("{}", json!({ "systemMessage": message })),
                Decision::Allow => {}
            }
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("axiomata: hook needs an event: `pre-tool-use` or `stop`");
            ExitCode::from(2)
        }
    }
}

fn git(dir: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).to_string())
}

/// Identifies the working tree's content: HEAD, tracked changes, and untracked files.
/// `None` outside git, where every stop counts as changed.
fn tree_fingerprint(root: &Path) -> Option<String> {
    let mut hasher = Sha256::new();
    hasher.update(git(root, &["rev-parse", "HEAD"]).unwrap_or_default());
    hasher.update(git(root, &["diff", "HEAD", "--binary"])?);
    let untracked = git(root, &["ls-files", "--others", "--exclude-standard"])?;
    for file in untracked.lines() {
        hasher.update(file);
        hasher.update(std::fs::read(root.join(file)).unwrap_or_default());
    }
    Some(
        hasher
            .finalize()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect(),
    )
}

fn run_check_for_hook(root: &Path) -> CheckOutcome {
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("axiomata"));
    let out = match Command::new(exe)
        .args(["check", "--workspace"])
        .current_dir(root)
        .output()
    {
        Ok(o) => o,
        Err(e) => return CheckOutcome::Broken(format!("could not run axiomata: {e}")),
    };
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let tail = |text: &str| -> String {
        let lines: Vec<&str> = text.lines().collect();
        lines[lines.len().saturating_sub(80)..].join("\n")
    };
    match out.status.code() {
        Some(0) => CheckOutcome::Passed,
        Some(1) => CheckOutcome::Failed(tail(&stdout)),
        _ => CheckOutcome::Broken(tail(&format!(
            "{stdout}{}",
            String::from_utf8_lossy(&out.stderr)
        ))),
    }
}

fn explain(id: Option<&str>) -> ExitCode {
    let Some(id) = id else {
        eprintln!("axiomata: explain needs an axiom ID, e.g. `axiomata explain LEDGER-1`");
        return ExitCode::from(2);
    };
    let mut dir = std::env::current_dir().unwrap_or_default();
    loop {
        let path = dir.join(".axiomata").join("manifest.json");
        if let Ok(text) = std::fs::read_to_string(&path)
            && let Ok(manifest) = serde_json::from_str::<serde_json::Value>(&text)
            && let Some(axiom) = manifest["axioms"]
                .as_array()
                .and_then(|list| list.iter().find(|a| a["id"] == id))
        {
            print_explanation(axiom, &path);
            return ExitCode::SUCCESS;
        }
        if !dir.pop() {
            eprintln!("axiomata: no axiom {id} in any manifest here; run `axiomata check` first");
            return ExitCode::FAILURE;
        }
    }
}

fn print_explanation(a: &serde_json::Value, manifest: &Path) {
    let text = |key: &str| a[key].as_str().unwrap_or("").to_string();
    let list = |key: &str| -> String {
        let items: Vec<String> = a[key]
            .as_array()
            .map(|v| {
                v.iter()
                    .filter_map(|x| x.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default();
        if items.is_empty() {
            "none".into()
        } else {
            items.join(", ")
        }
    };
    println!(
        "{}  ({} · {} · {})",
        text("id"),
        text("kind"),
        text("state"),
        text("package")
    );
    println!("\n{}\n", text("statement"));
    if let Some(f) = a["formal"].as_str() {
        println!("Formal:      {f}");
    }
    if let Some(w) = a["why"].as_str() {
        println!("Why:         {w}");
    }
    let tier = a["tier"]
        .as_str()
        .map(|t| format!(" by {t}"))
        .unwrap_or_default();
    println!("Status:      {}{tier}", text("status"));
    println!("Depends on:  {}", list("depends"));
    println!("Depended on: {}", list("dependents"));
    if a["at_risk_from"].as_array().is_some_and(|v| !v.is_empty()) {
        println!("At risk:     depends on failing {}", list("at_risk_from"));
    }
    if a["origin"] == "agent" {
        println!("Origin:      proposed by an agent; needs a person's review");
    }
    println!("Declared:    {}:{}", text("file"), a["line"]);
    println!("\nChecks:");
    let checks = a["checks"].as_array().cloned().unwrap_or_default();
    if checks.is_empty() {
        println!("  none");
    }
    for c in checks {
        let s = |key: &str| c[key].as_str().unwrap_or("").to_string();
        println!(
            "  {:8} {:8} {}::{}  ({}:{})",
            s("status"),
            s("tier"),
            s("module"),
            s("check"),
            s("file"),
            c["line"]
        );
        if let Some(m) = c["message"].as_str() {
            for line in m.lines().take(8) {
                println!("           {line}");
            }
        }
    }
    println!("\nAs of the last check ({}).", manifest.display());
}
