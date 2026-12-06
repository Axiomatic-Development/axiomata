//! Collects a Rust workspace's axioms and evidence: tests run with `cargo test`, specs checked
//! with `cargo verus`.

use crate::verus::{self, CrateSpecs};
use crate::workspace::Scope;
use axiomata_core::model::{self, AxiomDef, CheckRecord, Run};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// What a run found, ready for the core to judge.
pub struct Collected {
    pub run: Run,
    /// Worth showing, not failures (for example, Verus isn't installed).
    pub notes: Vec<String>,
    /// `cargo test` failed, but no check supporting an axiom did.
    pub unattributed_test_failure: bool,
}

/// Why nothing could be judged.
pub enum Failure {
    /// The code doesn't compile; carries the compiler's output.
    Compile(String),
    Other(String),
}

/// The crate a module path belongs to: its first segment.
pub fn crate_of(module: &str) -> &str {
    module.split("::").next().unwrap_or(module)
}

/// Runs every check in `scope`, writing test results into `out`.
pub fn collect(scope: &Scope, out: &Path, progress: &dyn Fn(&str)) -> Result<Collected, Failure> {
    progress("Running checks (cargo test)…");
    let mut cargo = Command::new("cargo");
    cargo.args(["test", "--no-fail-fast"]);
    for p in &scope.packages {
        cargo.args(["-p", &p.name]);
    }
    let test = cargo
        .env("AXIOMATA_OUT", out)
        .current_dir(&scope.root)
        .output()
        .map_err(|e| Failure::Other(format!("could not run cargo: {e}")))?;
    let stderr = String::from_utf8_lossy(&test.stderr);
    if stderr.contains("could not compile") {
        return Err(Failure::Compile(stderr.to_string()));
    }

    let mut run =
        model::load(out).map_err(|e| Failure::Other(format!("cannot read results: {e}")))?;
    for a in &mut run.axioms {
        a.package = scope
            .package_of_crate(crate_of(&a.module))
            .map(|p| p.name.clone())
            .unwrap_or_else(|| "?".into());
    }

    let problems = fill_dependency_hashes(&mut run.checks, &scope.workspace_root, |krate| {
        scope.roots_of(krate)
    });
    run.problems.extend(problems);
    let unattributed_test_failure =
        !test.status.success() && !run.checks.iter().any(|c| c.status == "failed");

    let mut notes = Vec::new();
    let verus_checks = verus_checks(scope, &run.axioms, progress, &mut notes, &mut run.problems);
    run.checks.extend(verus_checks);
    Ok(Collected {
        run,
        notes,
        unattributed_test_failure,
    })
}

/// Fills in each test check's dependency hashes from source, relative to `root`. `roots_of`
/// gives the root files of a crate by name. Returns problems for checks whose source couldn't
/// be read. Verus and trust checks are left alone: their hash covers what they reach.
pub fn fill_dependency_hashes(
    checks: &mut [CheckRecord],
    root: &Path,
    roots_of: impl Fn(&str) -> Vec<axiomata_hash::CrateRoot>,
) -> Vec<String> {
    let read = |path: &Path| std::fs::read_to_string(path).ok();
    let mut reach = axiomata_hash::Reach::new(&read);
    let mut sources: BTreeMap<String, Option<String>> = BTreeMap::new();
    let mut problems = Vec::new();
    for c in checks
        .iter_mut()
        .filter(|c| c.kind == "example" || c.kind == "property")
    {
        let file = root.join(&c.file);
        let src = sources
            .entry(c.file.clone())
            .or_insert_with(|| std::fs::read_to_string(&file).ok());
        let own = match src.as_deref() {
            Some(s) => axiomata_hash::dependency_hash(s, &c.check),
            None => Err(format!("cannot read {}", c.file)),
        };
        let other = own
            .as_ref()
            .map_err(String::clone)
            .and_then(|_| reach.other_files_hash(&roots_of(crate_of(&c.module)), &file, &c.check));
        match (own, other) {
            (Ok(own), Ok(other)) => c.deps = format!("{own}:{other}"),
            (Err(e), _) | (_, Err(e)) => problems.push(format!("check {}: {e}", c.path())),
        }
    }
    problems
}

/// Whether `cargo verus` can run.
fn verus_installed() -> bool {
    Command::new("cargo")
        .args(["verus", "--help"])
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

/// Why the installed Verus can't check this workspace, or `None` when it can (VERUS-6).
fn verus_mismatch(scope: &Scope) -> Option<String> {
    let installed = Command::new("verus")
        .arg("--version")
        .output()
        .ok()
        .and_then(|o| verus::installed_version(&String::from_utf8_lossy(&o.stdout)));
    let Some(installed) = installed else {
        return Some("could not read the installed Verus version from `verus --version`, so specs were not checked".into());
    };
    let lock = std::fs::read_to_string(scope.workspace_root.join("Cargo.lock")).unwrap_or_default();
    verus::mismatch(&installed, &verus::pinned_vstd(&lock))
}

/// Verus's output for one package: stdout (JSON documents) and stderr (diagnostics).
fn run_verus(scope: &Scope, package: &str) -> Result<(String, String), String> {
    let out = Command::new("cargo")
        .args(["verus", "verify", "-p", package, "--"])
        .args(["--output-json", "--triggers-mode", "silent"])
        .current_dir(&scope.workspace_root)
        .output()
        .map_err(|e| format!("could not run cargo verus: {e}"))?;
    Ok((
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    ))
}

const NOT_INSTALLED: &str = "Verus is not installed, so this spec was not checked. Install a release from https://github.com/verus-lang/verus/releases and put its directory on PATH.";

/// The Verus and trust checks for every crate whose axioms name Verus items.
fn verus_checks(
    scope: &Scope,
    axioms: &[AxiomDef],
    progress: &dyn Fn(&str),
    notes: &mut Vec<String>,
    problems: &mut Vec<String>,
) -> Vec<CheckRecord> {
    let mut by_crate: BTreeMap<String, Vec<&AxiomDef>> = BTreeMap::new();
    for a in axioms {
        if !a.proven_by.is_empty() || !a.trusts.is_empty() {
            by_crate
                .entry(crate_of(&a.module).to_string())
                .or_default()
                .push(a);
        }
    }
    if by_crate.is_empty() {
        return Vec::new();
    }
    let installed = verus_installed();
    let mismatch = if installed {
        verus_mismatch(scope)
    } else {
        None
    };
    if !installed {
        notes.push(NOT_INSTALLED.into());
    }
    if let Some(why) = &mismatch {
        notes.push(why.clone());
    }

    let mut checks = Vec::new();
    for (krate, axioms) in by_crate {
        let Some(root) = scope.roots_of(&krate).into_iter().find(|r| !r.test) else {
            problems.push(format!("cannot find the root file of crate {krate}"));
            continue;
        };
        let read = |path: &Path| std::fs::read_to_string(path).ok();
        let ws = scope.workspace_root.clone();
        let display = move |path: &Path| -> PathBuf {
            path.strip_prefix(&ws)
                .map(Path::to_path_buf)
                .unwrap_or_else(|_| path.to_path_buf())
        };
        let specs = verus::scan_crate(&root.file, &read, &display);
        problems.extend(specs.problems.iter().map(|p| format!("crate {krate}: {p}")));

        let package = axioms[0].package.clone();
        let (result, errors, not_run) = if let Some(why) = &mismatch {
            (None, String::new(), why.clone())
        } else if installed {
            progress(&format!("Checking specs in {package} (cargo verus)…"));
            match run_verus(scope, &package) {
                Ok((stdout, stderr)) => match verus::parse_output(&stdout, &krate) {
                    Some(r) => (Some(r), verus::error_summary(&stderr, 6), String::new()),
                    None => {
                        let summary = verus::error_summary(&stderr, 6);
                        let reason = if summary.is_empty() {
                            "Verus produced no result for this crate".to_string()
                        } else {
                            format!("Verus could not check this crate:\n{summary}")
                        };
                        (
                            Some(verus::CrateResult {
                                success: false,
                                verified: 0,
                                errors: 1,
                                functions: BTreeSet::new(),
                            }),
                            reason,
                            String::new(),
                        )
                    }
                },
                Err(e) => (None, String::new(), e),
            }
        } else {
            (None, String::new(), NOT_INSTALLED.to_string())
        };

        let approved: BTreeMap<String, bool> = axioms
            .iter()
            .filter(|a| a.kind == "assumption")
            .flat_map(|a| {
                a.trusts
                    .iter()
                    .map(move |t| (verus::relative(t).to_string(), a.state == "locked"))
            })
            .fold(BTreeMap::new(), |mut m, (t, locked)| {
                let e = m.entry(t).or_insert(false);
                *e |= locked;
                m
            });
        let unapproved = verus::unapproved(&specs.escapes, &approved);

        for a in &axioms {
            for path in &a.proven_by {
                checks.push(verus_check(
                    a,
                    &krate,
                    path,
                    &specs,
                    result.as_ref(),
                    &not_run,
                    &unapproved,
                    &errors,
                ));
            }
            for path in &a.trusts {
                checks.push(trust_check(a, &krate, path, &specs));
            }
        }
    }
    checks
}

#[allow(clippy::too_many_arguments)]
fn verus_check(
    axiom: &AxiomDef,
    krate: &str,
    path: &str,
    specs: &CrateSpecs,
    result: Option<&verus::CrateResult>,
    not_run: &str,
    unapproved: &[&verus::Escape],
    errors: &str,
) -> CheckRecord {
    let rel = verus::relative(path);
    let key = format!("{krate}::{rel}");
    let (mut status, mut message) = verus::verdict(result, not_run, &key, unapproved, errors);
    let hash = match specs.spec_hash(rel) {
        Ok(h) => h,
        Err(e) => {
            status = "failed";
            message = Some(e);
            "missing".into()
        }
    };
    let (file, line) = specs
        .find(rel)
        .first()
        .map(|i| (i.file.display().to_string(), i.line as u32))
        .unwrap_or_else(|| (axiom.file.clone(), axiom.line));
    CheckRecord {
        axiom: axiom.id.clone(),
        check: rel.to_string(),
        module: krate.to_string(),
        kind: "verus".into(),
        status: status.into(),
        message,
        file,
        line,
        hash,
        deps: String::new(),
    }
}

fn trust_check(axiom: &AxiomDef, krate: &str, path: &str, specs: &CrateSpecs) -> CheckRecord {
    let rel = verus::relative(path);
    let escaped = specs.escapes.iter().any(|e| e.item == rel);
    let (status, message) = if escaped {
        ("trusted", None)
    } else {
        (
            "failed",
            Some(format!(
                "`{rel}` has no trusted escape to approve; remove it from `trusts`"
            )),
        )
    };
    let (file, line) = specs
        .find(rel)
        .first()
        .map(|i| (i.file.display().to_string(), i.line as u32))
        .unwrap_or_else(|| (axiom.file.clone(), axiom.line));
    CheckRecord {
        axiom: axiom.id.clone(),
        check: rel.to_string(),
        module: krate.to_string(),
        kind: "trust".into(),
        status: status.into(),
        message,
        file,
        line,
        hash: specs.trusted_hash(rel).unwrap_or_else(|_| "missing".into()),
        deps: String::new(),
    }
}
