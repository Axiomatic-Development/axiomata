//! `axiomata`: run every axiom's checks, report their status, guard locked axioms.

mod diff;

use axiomata_core::guard::{self, CheckOutcome, Decision};
use axiomata_core::lock;
use axiomata_core::model::{self, AxiomReport, Status};
use axiomata_core::run::{self as run_rules, RunFacts};
use axiomata_core::state::{self, Command as StateCommand};
use axiomata_rust::collect::{self, Failure};
use axiomata_rust::state_edit;
use axiomata_rust::workspace::{self, Scope};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{IsTerminal, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const USAGE: &str = "\
axiomata: state what must be true, and prove it.

Usage:
  axiomata check [options]   Check every axiom (Verus specs and tests), report each one's
                             status, verify lockfiles.
  axiomata lock [options]    Run every check, then approve the current locked axioms by
                             writing each package's axiomata.lock. Commit them to make it count.
  axiomata lock <ID>... [options]
                             Mark these axioms locked, run every check, and approve only them:
                             other lockfile entries stay as they were.
  axiomata accept <ID>...    Mark proposed axioms accepted.
  axiomata retire <ID>...    Mark axioms retired. Retiring a locked one needs `axiomata lock`.

  axiomata explain <ID>      Show an axiom in full, as of the last check.
  axiomata diff <base>..<head> [options]
                             Check both revisions in temporary worktrees and show which
                             axioms were added, removed or changed, and which regressed.
                             `<base>` alone compares with the working tree; `<base>...<head>`
                             starts from their merge base. Exits 1 if an axiom regressed.
  axiomata diff --manifests <base.json> <head.json>
                             The same, for two manifests already written.
  axiomata hook <event>      For Claude Code hooks: `pre-tool-use` or `stop`. Reads the
                             hook's JSON on stdin.

  axiomata --version         Print the version.

Options:
  -v, --verbose          Also show formal statements and every check.
      --json             Print the manifest instead of the report.
  -p, --package <name>   Check only this workspace member (repeatable).
      --workspace        Check every workspace member, wherever it's run.
      --require-verifier Fail the check when a spec wasn't checked, such as when Verus
                         isn't installed. For CI.

Status: proven (Verus verified its specs), tested (only tests passed), FAILING, assumed,
unchecked (checks exist but none ran), unverified (no checks).

In a package's directory, the run covers that package. At a workspace root that isn't a
package, it covers every member. Writes .axiomata/manifest.json for other tools to read.";

struct Options {
    verbose: bool,
    json: bool,
    packages: Vec<String>,
    all: bool,
    /// Fail the run when a spec wasn't checked (CORE-16).
    require_verifier: bool,
    /// For `lock <ID>...`: the axioms to approve. Empty approves every locked axiom.
    ids: Vec<String>,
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
        Some("diff") => return diff::run(&args[1..]),
        Some(name @ ("accept" | "retire")) => {
            let command = StateCommand::parse(name).expect("accept and retire are commands");
            return match set_states(command, &args[1..]) {
                Ok(changed) => {
                    if command == StateCommand::Retire
                        && changed.iter().any(|(_, from)| from == "locked")
                    {
                        println!("Retiring a locked axiom needs approval: run `axiomata lock`.");
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("axiomata: {e}");
                    ExitCode::FAILURE
                }
            };
        }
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
        require_verifier: false,
        ids: Vec::new(),
    };
    let mut rest = args.iter().skip(1);
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "-v" | "--verbose" => options.verbose = true,
            "--json" => options.json = true,
            "--workspace" => options.all = true,
            "--require-verifier" if mode == Mode::Check => options.require_verifier = true,
            "-p" | "--package" => match rest.next() {
                Some(name) => options.packages.push(name.clone()),
                None => {
                    eprintln!("axiomata: {arg} needs a package name");
                    return ExitCode::from(2);
                }
            },
            id if mode == Mode::Lock && !id.starts_with('-') => options.ids.push(id.to_string()),
            other => {
                eprintln!("axiomata: unknown option `{other}`\n\n{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    if !options.ids.is_empty()
        && let Err(e) = set_states(StateCommand::Lock, &options.ids)
    {
        eprintln!("axiomata: {e}");
        return ExitCode::FAILURE;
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

    let quiet = options.json;
    let progress = |msg: &str| {
        if !quiet {
            eprintln!("{}", paint.dim(msg));
        }
    };
    let collected = match collect::collect(&scope, &out, &progress) {
        Ok(c) => c,
        Err(Failure::Compile(stderr)) => {
            eprintln!("{stderr}");
            eprintln!("axiomata: the code does not compile, so no checks ran.");
            return ExitCode::from(2);
        }
        Err(Failure::Other(e)) => {
            eprintln!("axiomata: {e}");
            return ExitCode::from(2);
        }
    };
    let run = collected.run;
    if run.axioms.is_empty() {
        eprintln!("axiomata: no axioms found. Declare some with `axiomata::axioms! {{ ... }}`.");
        return ExitCode::from(2);
    }

    let (reports, mut problems) = model::evaluate(&run);
    if collected.unattributed_test_failure {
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

    if mode == Mode::Lock && !options.ids.is_empty() {
        return lock_named(&lockable, &reports, &options.ids);
    }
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

    let not_checked = run_rules::specs_not_checked(&reports);
    let facts = RunFacts {
        failing: reports.iter().any(|r| r.status == Status::Failing),
        fatal: problems.iter().any(|p| model::is_fatal(p)),
        violations: !verdict.violations.is_empty(),
        specs_not_checked: !not_checked.is_empty(),
    };
    let passed = run_rules::run_passes(facts, options.require_verifier);
    let required = Required {
        verifier: options.require_verifier,
        not_checked: not_checked.iter().map(|c| c.path()).collect(),
        axioms: not_checked.iter().map(|c| c.axiom.clone()).collect(),
    };

    let manifest = write_manifest(&scope, &reports, &verdict, &problems, passed, &required);
    if options.json {
        println!("{}", serde_json::to_string_pretty(&manifest).unwrap());
    } else {
        print_report(
            &scope,
            &reports,
            &verdict,
            &problems,
            &collected.notes,
            &required,
            options.verbose,
            &paint,
        );
    }

    if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// What `--require-verifier` asked for, and the specs that weren't checked (CORE-16).
struct Required {
    verifier: bool,
    /// The specs not checked, by path. A spec can back several axioms; it's listed once.
    not_checked: BTreeSet<String>,
    /// The axioms with a spec not checked.
    axioms: BTreeSet<String>,
}

fn write_manifest(
    scope: &Scope,
    reports: &[AxiomReport],
    verdict: &lock::Verdict,
    problems: &[String],
    passed: bool,
    required: &Required,
) -> serde_json::Value {
    let count = |s: Status| reports.iter().filter(|r| r.status == s).count();
    let manifest = json!({
        "version": 2,
        "passed": passed,
        "require_verifier": required.verifier,
        "scope": scope.label(),
        "packages": scope.packages.iter().map(|p| &p.name).collect::<Vec<_>>(),
        "summary": {
            "axioms": reports.len(),
            "proven": count(Status::Proven),
            "tested": count(Status::Tested),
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
        "specs_not_checked": required.not_checked,
    });
    let path = scope.root.join(".axiomata").join("manifest.json");
    if let Err(e) = std::fs::write(&path, serde_json::to_string_pretty(&manifest).unwrap()) {
        eprintln!("axiomata: cannot write {}: {e}", path.display());
    }
    manifest
}

#[allow(clippy::too_many_arguments)]
fn print_report(
    scope: &Scope,
    reports: &[AxiomReport],
    verdict: &lock::Verdict,
    problems: &[String],
    notes: &[String],
    required: &Required,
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
            Status::Proven => paint.green(r.status.label()),
            Status::Tested => paint.cyan(r.status.label()),
            Status::Failing => paint.red(r.status.label()),
            Status::Unverified | Status::Unchecked => paint.yellow(r.status.label()),
            _ => paint.dim(r.status.label()),
        };
        let mut extra = Vec::new();
        let not_run = r.checks.iter().filter(|c| c.status == "not_run").count();
        if not_run > 0 {
            extra.push(format!("{not_run} spec(s) not checked"));
        }
        let trusted = r.checks.iter().filter(|c| c.kind == "trust").count();
        if trusted > 0 {
            extra.push(format!("trusts {trusted} item(s)"));
        }
        if r.def.needs_review() {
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
                        "trusted" => paint.yellow("!"),
                        _ => paint.yellow("·"),
                    },
                    c.kind,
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
    for n in notes {
        println!("{}", paint.dim(n));
    }
    if required.verifier && !required.not_checked.is_empty() {
        println!(
            "{} {} spec(s) were not checked, and --require-verifier needs every spec checked. Axioms affected: {}",
            paint.red("error:"),
            required.not_checked.len(),
            required
                .axioms
                .iter()
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        );
    }

    let count = |s: Status| reports.iter().filter(|r| r.status == s).count();
    let mut parts = Vec::new();
    for (s, word) in [
        (Status::Proven, "proven"),
        (Status::Tested, "tested"),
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

pub(crate) struct Paint(pub(crate) bool);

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
    fn cyan(&self, s: &str) -> String {
        self.wrap("36", s)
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

pub(crate) fn git(dir: &Path, args: &[&str]) -> Option<String> {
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
    match find_axiom(id) {
        Some((axiom, path)) => {
            print_explanation(&axiom, &path);
            ExitCode::SUCCESS
        }
        None => {
            eprintln!("axiomata: no axiom {id} in any manifest here; run `axiomata check` first");
            ExitCode::FAILURE
        }
    }
}

/// Axiom `id` as the nearest manifest records it, from here up, with the manifest's path.
fn find_axiom(id: &str) -> Option<(serde_json::Value, PathBuf)> {
    let mut dir = std::env::current_dir().unwrap_or_default();
    loop {
        let path = dir.join(".axiomata").join("manifest.json");
        if let Ok(text) = std::fs::read_to_string(&path)
            && let Ok(manifest) = serde_json::from_str::<serde_json::Value>(&text)
            && let Some(axiom) = manifest["axioms"]
                .as_array()
                .and_then(|list| list.iter().find(|a| a["id"] == id))
        {
            return Some((axiom.clone(), path));
        }
        if !dir.pop() {
            return None;
        }
    }
}

/// Moves each axiom in `ids` to the state `command` gives it (CORE-14), by editing its
/// `axioms!` block (EDIT-1). Finds each one in the file the last check recorded for it, and
/// checks every move before writing any. Returns the IDs it changed, with their previous state.
fn set_states(command: StateCommand, ids: &[String]) -> Result<Vec<(String, String)>, String> {
    if ids.is_empty() {
        return Err(format!(
            "{} needs axiom IDs, e.g. `axiomata {} LEDGER-1`",
            command.name(),
            command.name()
        ));
    }
    let root = workspace::resolve(&[], true)?.workspace_root;
    let mut by_file: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for id in ids {
        if !seen.insert(id.clone()) {
            continue;
        }
        let (axiom, _) = find_axiom(id).ok_or_else(|| {
            format!("no axiom {id} in any manifest here; run `axiomata check` first")
        })?;
        let file = root.join(axiom["file"].as_str().unwrap_or_default());
        by_file.entry(file).or_default().push(id.clone());
    }

    let mut edits = Vec::new();
    let mut changed = Vec::new();
    let mut report = Vec::new();
    for (file, axioms) in by_file {
        let mut src = std::fs::read_to_string(&file)
            .map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let original = src.clone();
        for id in axioms {
            let from = state_edit::state_of(&src, &id)?;
            let to = state::transition(command, &from)
                .map_err(|why| format!("cannot {} {id}: {why}", command.name()))?;
            let shown = file
                .strip_prefix(&root)
                .unwrap_or(&file)
                .display()
                .to_string();
            if from == to {
                report.push(format!("{id} is already {to}"));
                continue;
            }
            src = state_edit::set_state(&src, &id, to)?;
            report.push(format!("{id}: {from} → {to}  ({shown})"));
            changed.push((id, from));
        }
        if src != original {
            edits.push((file, src));
        }
    }
    for (file, src) in edits {
        std::fs::write(&file, src).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
    }
    for line in report {
        println!("{line}");
    }
    Ok(changed)
}

/// `axiomata lock <ID>...`: approves only the named axioms, in their packages' lockfiles,
/// keeping every other entry (CORE-15). Writes nothing unless every package's update succeeds.
fn lock_named(
    lockable: &[&workspace::Package],
    reports: &[AxiomReport],
    ids: &[String],
) -> ExitCode {
    let ids: BTreeSet<String> = ids.iter().cloned().collect();
    if let Some(missing) = ids
        .iter()
        .find(|id| !reports.iter().any(|r| &r.def.id == *id))
    {
        eprintln!("axiomata: not locking anything: {missing} is not among the axioms checked");
        return ExitCode::FAILURE;
    }
    let mut built = Vec::new();
    for p in lockable {
        let package_reports: Vec<AxiomReport> = reports
            .iter()
            .filter(|r| r.def.package == p.name)
            .cloned()
            .collect();
        let named: BTreeSet<String> = package_reports
            .iter()
            .map(|r| r.def.id.clone())
            .filter(|id| ids.contains(id))
            .collect();
        if named.is_empty() {
            continue;
        }
        let path = p.dir.join(lock::FILE);
        let existing = match std::fs::read_to_string(&path) {
            Ok(text) => match toml::from_str::<lock::Lockfile>(&text) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("axiomata: {} is unreadable: {e}", path.display());
                    return ExitCode::from(2);
                }
            },
            Err(_) => lock::Lockfile::default(),
        };
        match lock::update(&existing, &package_reports, &named) {
            Ok(l) => built.push((path, l)),
            Err(e) => {
                eprintln!("axiomata: not locking anything: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    for (path, l) in &built {
        if let Err(e) = std::fs::write(path, lock::to_toml(l)) {
            eprintln!("axiomata: cannot write {}: {e}", path.display());
            return ExitCode::from(2);
        }
    }
    println!(
        "Approved {} in {} lockfile(s); other entries are unchanged. Commit them to make the approval count.",
        ids.iter().cloned().collect::<Vec<_>>().join(", "),
        built.len()
    );
    ExitCode::SUCCESS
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
    println!("Status:      {}", text("status"));
    println!("Depends on:  {}", list("depends"));
    println!("Depended on: {}", list("dependents"));
    if a["at_risk_from"].as_array().is_some_and(|v| !v.is_empty()) {
        println!("At risk:     depends on failing {}", list("at_risk_from"));
    }
    if a["origin"] == "agent" {
        if a["state"] == "proposed" {
            println!("Origin:      proposed by an agent; needs a person's review");
        } else {
            println!(
                "Origin:      proposed by an agent; reviewed ({})",
                text("state")
            );
        }
    }
    if a["proven_by"].as_array().is_some_and(|v| !v.is_empty()) {
        println!("Proven by:   {}", list("proven_by"));
    }
    if a["trusts"].as_array().is_some_and(|v| !v.is_empty()) {
        println!("Trusts:      {}", list("trusts"));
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
            s("kind"),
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
