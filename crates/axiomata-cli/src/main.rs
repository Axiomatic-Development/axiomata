//! `axiomata`: run every axiom's checks, report their status, guard locked axioms.

mod lock;
mod model;

use model::{AxiomReport, CheckRecord, Status};
use serde_json::json;
use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const USAGE: &str = "\
axiomata: state what must be true, and check it.

Usage:
  axiomata check [-v]   Run every check, report each axiom's status, verify the lockfile.
  axiomata lock         Run every check, then approve the current locked axioms
                        by writing axiomata.lock. Commit the file to make it count.

Run inside a Cargo package that declares axioms with `axiomata::axioms!`.
Writes .axiomata/manifest.json for other tools to read.";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let verbose = args.iter().any(|a| a == "-v" || a == "--verbose");
    match args.first().map(String::as_str) {
        Some("check") => run(Mode::Check, verbose),
        Some("lock") => run(Mode::Lock, verbose),
        Some("-h" | "--help" | "help") | None => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some(other) => {
            eprintln!("unknown command `{other}`\n\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

#[derive(PartialEq)]
enum Mode {
    Check,
    Lock,
}

fn run(mode: Mode, verbose: bool) -> ExitCode {
    let paint = Paint(std::io::stdout().is_terminal());
    let root = match package_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("axiomata: {e}");
            return ExitCode::from(2);
        }
    };
    let package = package_name(&root).unwrap_or_else(|| "workspace".into());
    let out = root.join(".axiomata").join("run");
    let _ = std::fs::remove_dir_all(&out);
    if let Err(e) = std::fs::create_dir_all(&out) {
        eprintln!("axiomata: cannot create {}: {e}", out.display());
        return ExitCode::from(2);
    }

    eprintln!("{}", paint.dim("Running checks (cargo test)…"));
    let test = Command::new("cargo")
        .args(["test", "--no-fail-fast"])
        .env("AXIOMATA_OUT", &out)
        .current_dir(&root)
        .output();
    let test = match test {
        Ok(o) => o,
        Err(e) => {
            eprintln!("axiomata: could not run cargo: {e}");
            return ExitCode::from(2);
        }
    };
    let stderr = String::from_utf8_lossy(&test.stderr);
    if stderr.contains("could not compile") {
        eprintln!("{stderr}");
        eprintln!("axiomata: the package does not compile, so no checks ran.");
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

    let kani_note = run_proofs(&root, &mut run.checks, &paint);

    let (reports, mut problems) = model::evaluate(&run);
    if !test.status.success() && !run.checks.iter().any(|c| c.status == "failed") {
        problems.push("cargo test reported failures in tests that support no axiom".into());
    }

    let lock_path = root.join(lock::FILE);
    if mode == Mode::Lock {
        return match lock::build(&reports) {
            Ok(l) => match std::fs::write(&lock_path, lock::to_toml(&l)) {
                Ok(()) => {
                    println!(
                        "Approved {} locked axiom(s) in {}. Commit it to make the approval count.",
                        l.axioms.len(),
                        lock::FILE
                    );
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("axiomata: cannot write {}: {e}", lock_path.display());
                    ExitCode::from(2)
                }
            },
            Err(e) => {
                eprintln!("axiomata: not locking: {e}");
                ExitCode::FAILURE
            }
        };
    }

    let lockfile = match std::fs::read_to_string(&lock_path) {
        Ok(text) => match toml::from_str::<lock::Lockfile>(&text) {
            Ok(l) => l,
            Err(e) => {
                eprintln!("axiomata: {} is unreadable: {e}", lock::FILE);
                return ExitCode::from(2);
            }
        },
        Err(_) => lock::Lockfile::default(),
    };
    let verdict = lock::verify(&lockfile, &reports);

    write_manifest(&root, &package, &reports, &verdict, &problems);
    print_report(
        &package, &reports, &verdict, &problems, kani_note, verbose, &paint,
    );

    let failing = reports.iter().any(|r| r.status == Status::Failing);
    if failing || !verdict.violations.is_empty() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// The directory of the nearest Cargo.toml (the package, or the workspace root if run there).
fn package_root() -> Result<PathBuf, String> {
    let out = Command::new("cargo")
        .args(["locate-project", "--message-format", "plain"])
        .output()
        .map_err(|e| format!("could not run cargo: {e}"))?;
    if !out.status.success() {
        return Err("not inside a Cargo project".into());
    }
    let manifest = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    Ok(manifest.parent().unwrap().to_path_buf())
}

fn package_name(root: &Path) -> Option<String> {
    let text = std::fs::read_to_string(root.join("Cargo.toml")).ok()?;
    let value: toml::Value = toml::from_str(&text).ok()?;
    Some(value.get("package")?.get("name")?.as_str()?.to_string())
}

/// Runs Kani proofs if Kani is installed, and fills in their results.
/// Returns a note for the report when proofs could not run.
fn run_proofs(root: &Path, checks: &mut [CheckRecord], paint: &Paint) -> Option<String> {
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
    eprintln!("{}", paint.dim("Running proofs (cargo kani)…"));
    let Ok(out) = Command::new("cargo").arg("kani").current_dir(root).output() else {
        return Some("cargo kani failed to start".into());
    };
    let text = String::from_utf8_lossy(&out.stdout);
    let mut results: Vec<(String, bool)> = Vec::new();
    let mut current: Option<String> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("Checking harness ") {
            current = Some(rest.trim_end_matches("...").trim().to_string());
        } else if line.contains("VERIFICATION:- SUCCESSFUL") {
            if let Some(h) = current.take() {
                results.push((h, true));
            }
        } else if line.contains("VERIFICATION:- FAILED")
            && let Some(h) = current.take()
        {
            results.push((h, false));
        }
    }
    for c in checks.iter_mut().filter(|c| c.tier == "proof") {
        // NOTE: Kani names harnesses without the crate, e.g. `proofs::two_entry_transactions_balance`.
        let without_crate = c.module.split_once("::").map(|(_, m)| m).unwrap_or("");
        let harness = if without_crate.is_empty() {
            c.check.clone()
        } else {
            format!("{without_crate}::{}", c.check)
        };
        if let Some((_, ok)) = results.iter().find(|(h, _)| *h == harness) {
            c.status = if *ok { "passed" } else { "failed" }.into();
            if !ok {
                c.message =
                    Some("Kani found a counterexample; run `cargo kani` for the trace".into());
            }
        }
    }
    None
}

fn write_manifest(
    root: &Path,
    package: &str,
    reports: &[AxiomReport],
    verdict: &lock::Verdict,
    problems: &[String],
) {
    let count = |s: Status| reports.iter().filter(|r| r.status == s).count();
    let manifest = json!({
        "version": 1,
        "package": package,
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
    let path = root.join(".axiomata").join("manifest.json");
    if let Err(e) = std::fs::write(&path, serde_json::to_string_pretty(&manifest).unwrap()) {
        eprintln!("axiomata: cannot write {}: {e}", path.display());
    }
}

fn print_report(
    package: &str,
    reports: &[AxiomReport],
    verdict: &lock::Verdict,
    problems: &[String],
    kani_note: Option<String>,
    verbose: bool,
    paint: &Paint,
) {
    let id_w = reports.iter().map(|r| r.def.id.len()).max().unwrap_or(0);
    println!("\n{}\n", paint.bold(&format!("axiomata · {package}")));

    for r in reports {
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
        println!("{} {p}", paint.yellow("problem:"));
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
