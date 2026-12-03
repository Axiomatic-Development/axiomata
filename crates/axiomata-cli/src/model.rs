//! Collects what a run recorded and works out each axiom's status.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// An axiom as recorded by the `axioms!` registry test.
#[derive(Debug, Clone, Deserialize, Serialize, PartialEq)]
pub struct AxiomDef {
    pub id: String,
    pub kind: String,
    pub state: String,
    pub origin: String,
    pub statement: String,
    pub formal: Option<String>,
    pub why: Option<String>,
    pub depends: Vec<String>,
    pub file: String,
    pub line: u32,
    /// Module path of the `axioms!` block, e.g. `ledger::axioms`.
    #[serde(default)]
    pub module: String,
    /// Cargo package the axiom belongs to. Filled in by the command, not by the run.
    #[serde(default)]
    pub package: String,
}

#[derive(Debug, Deserialize)]
struct Registry {
    module: String,
    axioms: Vec<AxiomDef>,
}

/// One check's result, for one axiom.
#[derive(Debug, Clone, Deserialize, Serialize, PartialEq)]
pub struct CheckRecord {
    pub axiom: String,
    pub check: String,
    pub module: String,
    pub tier: String,
    /// passed | failed | not_run
    pub status: String,
    pub message: Option<String>,
    pub file: String,
    pub line: u32,
    pub hash: String,
    /// What the check uses, as `own-file:other-files`: the hash of what it reaches in its own
    /// file (CORE-11, HASH-2), then of the test code it reaches in other files of its crate
    /// (CORE-12, HASH-3). Filled in by the command.
    #[serde(default)]
    pub deps: String,
}

impl CheckRecord {
    /// The check's full path, e.g. `ledger::checks::trial_balance_is_zero`.
    pub fn path(&self) -> String {
        format!("{}::{}", self.module, self.check)
    }
}

/// Fills in each check's dependency hashes from source, relative to `root`. `roots_of`
/// gives the root files of a crate by name. Returns problems for checks whose source
/// couldn't be read.
pub fn fill_dependency_hashes(
    checks: &mut [CheckRecord],
    root: &Path,
    roots_of: impl Fn(&str) -> Vec<axiomata_hash::CrateRoot>,
) -> Vec<String> {
    let read = |path: &Path| std::fs::read_to_string(path).ok();
    let mut reach = axiomata_hash::Reach::new(&read);
    let mut sources: BTreeMap<String, Option<String>> = BTreeMap::new();
    let mut problems = Vec::new();
    for c in checks.iter_mut() {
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

/// The crate a module path belongs to: its first segment.
pub fn crate_of(module: &str) -> &str {
    module.split("::").next().unwrap_or(module)
}

pub fn tier_rank(tier: &str) -> u8 {
    match tier {
        "example" => 1,
        "property" => 2,
        "proof" => 3,
        _ => 0,
    }
}

/// Computed status of an axiom. Never written by hand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    /// An invariant with at least one passing check and none failing.
    Holds,
    /// At least one check failed.
    Failing,
    /// An assumption with no failing checks.
    Assumed,
    /// An invariant whose checks exist but none ran (e.g. only a proof, and Kani is not installed).
    Unchecked,
    /// An invariant with no checks at all.
    Unverified,
    /// Retired: kept for history.
    Retired,
}

impl Status {
    pub fn label(self) -> &'static str {
        match self {
            Status::Holds => "holds",
            Status::Failing => "FAILING",
            Status::Assumed => "assumed",
            Status::Unchecked => "unchecked",
            Status::Unverified => "unverified",
            Status::Retired => "retired",
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct AxiomReport {
    #[serde(flatten)]
    pub def: AxiomDef,
    pub status: Status,
    /// Strongest tier among passing checks, if any.
    pub tier: Option<String>,
    pub checks: Vec<CheckRecord>,
    /// Failing axioms this one depends on, directly or indirectly.
    pub at_risk_from: Vec<String>,
    /// Axioms that depend on this one directly.
    pub dependents: Vec<String>,
    /// Hash of the parts of the definition that matter for locking.
    pub definition_hash: String,
}

#[derive(Debug, Default, Clone)]
pub struct Run {
    pub axioms: Vec<AxiomDef>,
    pub checks: Vec<CheckRecord>,
    pub problems: Vec<String>,
}

/// Reads every file a run wrote into `dir`.
pub fn load(dir: &Path) -> std::io::Result<Run> {
    let mut run = Run::default();
    let mut entries: Vec<_> = std::fs::read_dir(dir)?.filter_map(Result::ok).collect();
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let name = entry.file_name().to_string_lossy().to_string();
        let text = std::fs::read_to_string(entry.path())?;
        if name.starts_with("registry__") {
            match serde_json::from_str::<Registry>(&text) {
                Ok(r) => run.axioms.extend(r.axioms.into_iter().map(|mut a| {
                    a.module = r.module.clone();
                    a
                })),
                Err(e) => run
                    .problems
                    .push(format!("unreadable registry {name}: {e}")),
            }
        } else if name.starts_with("check__") {
            match serde_json::from_str::<CheckRecord>(&text) {
                Ok(c) => run.checks.push(c),
                Err(e) => run
                    .problems
                    .push(format!("unreadable check record {name}: {e}")),
            }
        }
    }
    Ok(run)
}

/// Hashes what a locked axiom must not silently change: kind, statement, formal form, dependencies.
pub fn definition_hash(def: &AxiomDef) -> String {
    let mut deps = def.depends.clone();
    deps.sort();
    let canonical = format!(
        "{}\n{}\n{}\n{}",
        def.kind,
        def.statement,
        def.formal.as_deref().unwrap_or(""),
        deps.join(",")
    );
    let digest = Sha256::digest(canonical.as_bytes());
    digest.iter().take(8).map(|b| format!("{b:02x}")).collect()
}

/// Problems that make a run fail, not just worth a mention.
pub fn is_fatal(problem: &str) -> bool {
    problem.starts_with("duplicate axiom ID")
}

/// Works out the status of every axiom.
pub fn evaluate(run: &Run) -> (Vec<AxiomReport>, Vec<String>) {
    let mut problems = run.problems.clone();

    let mut defs: BTreeMap<String, AxiomDef> = BTreeMap::new();
    for def in &run.axioms {
        if let Some(prev) = defs.get(&def.id) {
            problems.push(format!(
                "duplicate axiom ID {} ({}:{} and {}:{})",
                def.id, prev.file, prev.line, def.file, def.line
            ));
            continue;
        }
        defs.insert(def.id.clone(), def.clone());
    }

    let mut checks_by_axiom: BTreeMap<String, Vec<CheckRecord>> = BTreeMap::new();
    for c in &run.checks {
        if !defs.contains_key(&c.axiom) {
            problems.push(format!(
                "check {} supports {}, which is declared outside the packages checked",
                c.path(),
                c.axiom
            ));
            continue;
        }
        checks_by_axiom
            .entry(c.axiom.clone())
            .or_default()
            .push(c.clone());
    }

    let mut own: BTreeMap<String, (Status, Option<String>)> = BTreeMap::new();
    for (id, def) in &defs {
        let checks = checks_by_axiom.get(id).map(Vec::as_slice).unwrap_or(&[]);
        own.insert(id.clone(), own_status(def, checks));
    }

    let mut dependents: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for def in defs.values() {
        for d in &def.depends {
            dependents
                .entry(d.clone())
                .or_default()
                .push(def.id.clone());
        }
    }

    let mut reports: Vec<AxiomReport> = defs
        .values()
        .map(|def| {
            let (status, tier) = own[&def.id].clone();
            let mut at_risk = BTreeSet::new();
            let mut seen = BTreeSet::new();
            let mut stack: Vec<String> = def.depends.clone();
            while let Some(d) = stack.pop() {
                if !seen.insert(d.clone()) {
                    continue;
                }
                if let Some((s, _)) = own.get(&d)
                    && *s == Status::Failing
                {
                    at_risk.insert(d.clone());
                }
                if let Some(dd) = defs.get(&d) {
                    stack.extend(dd.depends.iter().cloned());
                }
            }
            let mut checks = checks_by_axiom.get(&def.id).cloned().unwrap_or_default();
            checks.sort_by(|a, b| {
                tier_rank(&b.tier)
                    .cmp(&tier_rank(&a.tier))
                    .then_with(|| a.check.cmp(&b.check))
            });
            AxiomReport {
                def: def.clone(),
                status,
                tier,
                checks,
                at_risk_from: at_risk.into_iter().collect(),
                dependents: dependents.get(&def.id).cloned().unwrap_or_default(),
                definition_hash: definition_hash(def),
            }
        })
        .collect();

    reports.sort_by_key(|r| sort_key(&r.def));
    (reports, problems)
}

/// Package, then assumptions first, then by ID with numbers compared numerically
/// (LEDGER-2 before LEDGER-10).
pub fn sort_key(def: &AxiomDef) -> (String, bool, String, u64, String) {
    let (prefix, number) = match def.id.rsplit_once('-') {
        Some((p, n)) if n.chars().all(|c| c.is_ascii_digit()) && !n.is_empty() => {
            (p.to_string(), n.parse().unwrap_or(u64::MAX))
        }
        _ => (def.id.clone(), 0),
    };
    (
        def.package.clone(),
        def.kind != "assumption",
        prefix,
        number,
        def.id.clone(),
    )
}

fn own_status(def: &AxiomDef, checks: &[CheckRecord]) -> (Status, Option<String>) {
    if def.state == "retired" {
        return (Status::Retired, None);
    }
    let tier = checks
        .iter()
        .filter(|c| c.status == "passed")
        .max_by_key(|c| tier_rank(&c.tier))
        .map(|c| c.tier.clone());
    if checks.iter().any(|c| c.status == "failed") {
        return (Status::Failing, tier);
    }
    if def.kind == "assumption" {
        return (Status::Assumed, tier);
    }
    if tier.is_some() {
        (Status::Holds, tier)
    } else if !checks.is_empty() {
        (Status::Unchecked, None)
    } else {
        (Status::Unverified, None)
    }
}
