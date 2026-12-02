//! `axiomata`: run every axiom's checks, report their status, guard locked axioms.

use axiomata_cli::model::{self, AxiomReport, CheckRecord, Status, crate_of};
use axiomata_cli::workspace::{self, Scope};
use axiomata_cli::{kani, lock};
use serde_json::json;
use std::io::IsTerminal;
use std::process::{Command, ExitCode};

const USAGE: &str = "\
axiomata: state what must be true, and check it.

Usage:
  axiomata check [options]   Run every check, report each axiom's status, verify lockfiles.
  axiomata lock [options]    Run every check, then approve the current locked axioms by
                             writing each package's axiomata.lock. Commit them to make it count.

Options:
  -v, --verbose          Also show formal statements and every check.
  -p, --package <name>   Check only this workspace member (repeatable).
      --workspace        Check every workspace member, wherever it's run.

In a package's directory, the run covers that package. At a workspace root that isn't a
package, it covers every member. Writes .axiomata/manifest.json for other tools to read.";

struct Options {
    verbose: bool,
    packages: Vec<String>,
    all: bool,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mode = match args.first().map(String::as_str) {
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
        packages: Vec::new(),
        all: false,
    };
    let mut rest = args.iter().skip(1);
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "-v" | "--verbose" => options.verbose = true,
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

    eprintln!("{}", paint.dim("Running checks (cargo test)…"));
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

    let (reports, mut problems) = model::evaluate(&run);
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

    write_manifest(&scope, &reports, &verdict, &problems);
    print_report(
        &scope,
        &reports,
        &verdict,
        &problems,
        kani_note,
        options.verbose,
        &paint,
    );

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
) {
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
