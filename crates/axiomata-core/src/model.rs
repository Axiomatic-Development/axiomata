//! Collects what a run recorded and works out each axiom's status.

use crate::state::{Origin, State, review_pending};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::Path;
use vstd::prelude::*;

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
    /// Verus items whose specs state this invariant, as paths from the crate root.
    #[serde(default)]
    pub proven_by: Vec<String>,
    /// Verus items this assumption trusts without proof.
    #[serde(default)]
    pub trusts: Vec<String>,
    pub file: String,
    pub line: u32,
    /// Module path of the `axioms!` block, e.g. `ledger::axioms`.
    #[serde(default)]
    pub module: String,
    /// Cargo package the axiom belongs to. Filled in by the command, not by the run.
    #[serde(default)]
    pub package: String,
}

impl AxiomDef {
    /// Whether the axiom waits on a person's review: an agent proposed it and nobody has
    /// accepted, locked or retired it yet, by [`review_pending`] (CORE-13).
    pub fn needs_review(&self) -> bool {
        State::parse(&self.state)
            .is_some_and(|state| review_pending(Origin::parse(&self.origin), state))
    }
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
    /// example | property (tests), verus (a spec Verus checks), or trust (a trusted item an
    /// assumption names).
    pub kind: String,
    /// passed | failed | not_run | trusted
    pub status: String,
    pub message: Option<String>,
    pub file: String,
    pub line: u32,
    pub hash: String,
    /// What a test check uses, as `own-file:other-files`: the hash of what it reaches in its
    /// own file (CORE-11, HASH-2), then of the test code it reaches in other files of its crate
    /// (CORE-12, HASH-3). Filled in by the command. Empty for Verus and trust checks, whose
    /// hash already covers what they reach (VERUS-2).
    #[serde(default)]
    pub deps: String,
}

impl CheckRecord {
    /// The check's full path, e.g. `ledger::checks::trial_balance_is_zero`.
    pub fn path(&self) -> String {
        format!("{}::{}", self.module, self.check)
    }
}

verus! {

/// How strong the evidence for an axiom is. Ordered from weakest to strongest.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tier {
    /// Tests passed: examples or generated properties. Some inputs were tried.
    Tested,
    /// Verus verified the axiom's specs, for every input.
    Proven,
}

/// Computed status of an axiom. Never written by hand.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// An invariant whose Verus checks passed, with no failing check.
    Proven,
    /// An invariant with passing tests but no passing Verus check, and no failing check.
    Tested,
    /// At least one check failed.
    Failing,
    /// An assumption with no failing checks.
    Assumed,
    /// An invariant whose checks exist but none ran (e.g. only Verus checks, and Verus is not installed).
    Unchecked,
    /// An invariant with no checks at all.
    Unverified,
    /// Retired: kept for history.
    Retired,
}

/// A check's kind, as far as status is concerned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckKind {
    Example,
    Property,
    Verus,
    Trust,
    /// A kind this version doesn't know. It gives no tier.
    Other,
}

/// A check's outcome, as far as status is concerned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Passed,
    Failed,
    /// Not run, trusted, or an outcome this version doesn't know: neither passed nor failed.
    Neither,
}

/// One check, reduced to what its axiom's status depends on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Evidence {
    pub kind: CheckKind,
    pub outcome: Outcome,
}

/// The tier a kind of check gives when it passes (CORE-1). Trust checks give none: trusting
/// is not evidence.
pub open spec fn gives(kind: CheckKind) -> Option<Tier> {
    match kind {
        CheckKind::Example | CheckKind::Property => Some(Tier::Tested),
        CheckKind::Verus => Some(Tier::Proven),
        _ => None,
    }
}

/// Whether some check of `checks` passed and gives `tier`.
pub open spec fn passed_at(checks: Seq<Evidence>, tier: Tier) -> bool {
    exists|i: int|
        0 <= i < checks.len() && (#[trigger] checks[i]).outcome == Outcome::Passed && gives(
            checks[i].kind,
        ) == Some(tier)
}

/// The strongest tier among passing checks, with `tested < proven` (CORE-1).
pub open spec fn strongest(checks: Seq<Evidence>) -> Option<Tier> {
    if passed_at(checks, Tier::Proven) {
        Some(Tier::Proven)
    } else if passed_at(checks, Tier::Tested) {
        Some(Tier::Tested)
    } else {
        None
    }
}

/// Whether some check of `checks` failed (CORE-2).
pub open spec fn any_failed(checks: Seq<Evidence>) -> bool {
    exists|i: int| 0 <= i < checks.len() && (#[trigger] checks[i]).outcome == Outcome::Failed
}

/// Whether some check of `checks` is of a kind that gives a tier (CORE-3).
pub open spec fn any_tiered(checks: Seq<Evidence>) -> bool {
    exists|i: int| 0 <= i < checks.len() && gives((#[trigger] checks[i]).kind) is Some
}

/// An axiom's status (CORE-3): retired if retired; otherwise failing if a check failed
/// (CORE-2); otherwise assumed for an assumption; otherwise proven or tested by its tier,
/// unchecked if it has checks but none ran, and unverified if it has none.
pub open spec fn status(retired: bool, assumption: bool, checks: Seq<Evidence>) -> Status {
    if retired {
        Status::Retired
    } else if any_failed(checks) {
        Status::Failing
    } else if assumption {
        Status::Assumed
    } else {
        match strongest(checks) {
            Some(Tier::Proven) => Status::Proven,
            Some(Tier::Tested) => Status::Tested,
            None => if any_tiered(checks) {
                Status::Unchecked
            } else {
                Status::Unverified
            },
        }
    }
}

/// Adding one check to a list adds exactly that check's contribution to each fact about the
/// list.
proof fn lemma_push(checks: Seq<Evidence>, c: Evidence)
    ensures
        passed_at(checks.push(c), Tier::Proven) == (passed_at(checks, Tier::Proven) || (c.outcome
            == Outcome::Passed && gives(c.kind) == Some(Tier::Proven))),
        passed_at(checks.push(c), Tier::Tested) == (passed_at(checks, Tier::Tested) || (c.outcome
            == Outcome::Passed && gives(c.kind) == Some(Tier::Tested))),
        any_failed(checks.push(c)) == (any_failed(checks) || c.outcome == Outcome::Failed),
        any_tiered(checks.push(c)) == (any_tiered(checks) || gives(c.kind) is Some),
{
    let after = checks.push(c);
    assert(after[checks.len() as int] == c);
    assert forall|j: int| 0 <= j < checks.len() implies after[j] == checks[j] by {}
    if passed_at(after, Tier::Proven) {
        let j = choose|j: int|
            0 <= j < after.len() && (#[trigger] after[j]).outcome == Outcome::Passed && gives(
                after[j].kind,
            ) == Some(Tier::Proven);
        if j < checks.len() {
            assert(checks[j] == after[j]);
        }
    }
    if passed_at(after, Tier::Tested) {
        let j = choose|j: int|
            0 <= j < after.len() && (#[trigger] after[j]).outcome == Outcome::Passed && gives(
                after[j].kind,
            ) == Some(Tier::Tested);
        if j < checks.len() {
            assert(checks[j] == after[j]);
        }
    }
    if any_failed(after) {
        let j = choose|j: int| 0 <= j < after.len() && (#[trigger] after[j]).outcome == Outcome::Failed;
        if j < checks.len() {
            assert(checks[j] == after[j]);
        }
    }
    if any_tiered(after) {
        let j = choose|j: int| 0 <= j < after.len() && gives((#[trigger] after[j]).kind) is Some;
        if j < checks.len() {
            assert(checks[j] == after[j]);
        }
    }
}

/// For each ID, the first earlier position with the same ID, if any (CORE-10). `r[i]` is
/// `None` exactly for the first occurrence of each ID; otherwise it names that first one.
pub fn first_seen(ids: &[String]) -> (r: Vec<Option<usize>>)
    ensures
        r.len() == ids.len(),
        forall|i: int|
            0 <= i < ids.len() ==> match #[trigger] r[i] {
                None => forall|k: int| 0 <= k < i ==> ids[k]@ != ids[i]@,
                Some(j) => j < i && ids[j as int]@ == ids[i]@ && forall|k: int|
                    0 <= k < j ==> ids[k]@ != ids[i]@,
            },
{
    let mut r: Vec<Option<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            i <= ids.len(),
            r.len() == i,
            forall|x: int|
                0 <= x < i ==> match #[trigger] r[x] {
                    None => forall|k: int| 0 <= k < x ==> ids[k]@ != ids[x]@,
                    Some(j) => j < x && ids[j as int]@ == ids[x]@ && forall|k: int|
                        0 <= k < j ==> ids[k]@ != ids[x]@,
                },
        decreases ids.len() - i,
    {
        let mut j: usize = 0;
        let mut found: Option<usize> = None;
        while j < i
            invariant
                i < ids.len(),
                j <= i,
                found is None ==> forall|k: int| 0 <= k < j ==> ids[k]@ != ids[i as int]@,
                found matches Some(f) ==> f < j && ids[f as int]@ == ids[i as int]@ && forall|
                    k: int,
                | 0 <= k < f ==> ids[k]@ != ids[i as int]@,
            decreases i - j,
        {
            if found.is_none() && ids[j] == ids[i] {
                found = Some(j);
            }
            j += 1;
        }
        let ghost before = r@;
        r.push(found);
        proof {
            assert forall|x: int| 0 <= x < i implies r@[x] == before[x] by {}
        }
        i += 1;
    }
    r
}

/// The tier a kind of check gives when it passes. Trust checks give none: trusting is not
/// evidence.
pub fn tier_of_kind(kind: CheckKind) -> (r: Option<Tier>)
    ensures
        r == gives(kind),
{
    match kind {
        CheckKind::Example | CheckKind::Property => Some(Tier::Tested),
        CheckKind::Verus => Some(Tier::Proven),
        _ => None,
    }
}

/// An axiom's status and tier from its checks' evidence.
pub fn judge(retired: bool, assumption: bool, checks: &[Evidence]) -> (r: (Status, Option<Tier>))
    ensures
        r.1 == strongest(checks@),
        !retired ==> (r.0 == Status::Failing <==> any_failed(checks@)),
        r.0 == status(retired, assumption, checks@),
{
    let mut proven = false;
    let mut tested = false;
    let mut failed = false;
    let mut tiered = false;
    let mut i: usize = 0;
    while i < checks.len()
        invariant
            i <= checks.len(),
            proven == passed_at(checks@.take(i as int), Tier::Proven),
            tested == passed_at(checks@.take(i as int), Tier::Tested),
            failed == any_failed(checks@.take(i as int)),
            tiered == any_tiered(checks@.take(i as int)),
        decreases checks.len() - i,
    {
        let c = checks[i];
        proof {
            assert(checks@.take(i as int + 1) == checks@.take(i as int).push(c));
            lemma_push(checks@.take(i as int), c);
        }
        let t = tier_of_kind(c.kind);
        match (c.outcome, t) {
            (Outcome::Passed, Some(Tier::Proven)) => proven = true,
            (Outcome::Passed, Some(Tier::Tested)) => tested = true,
            (Outcome::Failed, _) => failed = true,
            _ => {},
        }
        if t.is_some() {
            tiered = true;
        }
        i += 1;
    }
    assert(checks@.take(checks.len() as int) == checks@);
    let tier = if proven {
        Some(Tier::Proven)
    } else if tested {
        Some(Tier::Tested)
    } else {
        None
    };
    let status = if retired {
        Status::Retired
    } else if failed {
        Status::Failing
    } else if assumption {
        Status::Assumed
    } else {
        match tier {
            Some(Tier::Proven) => Status::Proven,
            Some(Tier::Tested) => Status::Tested,
            None => if tiered {
                Status::Unchecked
            } else {
                Status::Unverified
            },
        }
    };
    (status, tier)
}

}

impl Tier {
    pub fn label(self) -> &'static str {
        match self {
            Tier::Tested => "tested",
            Tier::Proven => "proven",
        }
    }
}

/// Serde's derives don't pass Verus, so these are written out: each value is its snake_case
/// name, as the manifest has always had it.
impl Serialize for Tier {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self.label())
    }
}

impl<'de> Deserialize<'de> for Tier {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Tier, D::Error> {
        let name = String::deserialize(d)?;
        match name.as_str() {
            "tested" => Ok(Tier::Tested),
            "proven" => Ok(Tier::Proven),
            other => Err(serde::de::Error::unknown_variant(
                other,
                &["tested", "proven"],
            )),
        }
    }
}

impl Serialize for Status {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(match self {
            Status::Proven => "proven",
            Status::Tested => "tested",
            Status::Failing => "failing",
            Status::Assumed => "assumed",
            Status::Unchecked => "unchecked",
            Status::Unverified => "unverified",
            Status::Retired => "retired",
        })
    }
}

impl CheckKind {
    /// The kind a check record names.
    pub fn parse(kind: &str) -> CheckKind {
        match kind {
            "example" => CheckKind::Example,
            "property" => CheckKind::Property,
            "verus" => CheckKind::Verus,
            "trust" => CheckKind::Trust,
            _ => CheckKind::Other,
        }
    }
}

impl Outcome {
    /// The outcome a check record's status names.
    pub fn parse(status: &str) -> Outcome {
        match status {
            "passed" => Outcome::Passed,
            "failed" => Outcome::Failed,
            _ => Outcome::Neither,
        }
    }
}

impl From<&CheckRecord> for Evidence {
    fn from(c: &CheckRecord) -> Evidence {
        Evidence {
            kind: CheckKind::parse(&c.kind),
            outcome: Outcome::parse(&c.status),
        }
    }
}

/// The tier a kind of check gives when it passes. Trust checks give none: trusting is not
/// evidence.
pub fn tier_of(kind: &str) -> Option<Tier> {
    tier_of_kind(CheckKind::parse(kind))
}

impl Status {
    /// The status a manifest names, as [`Status`]'s `Serialize` writes it.
    pub fn parse(name: &str) -> Option<Status> {
        Some(match name {
            "proven" => Status::Proven,
            "tested" => Status::Tested,
            "failing" => Status::Failing,
            "assumed" => Status::Assumed,
            "unchecked" => Status::Unchecked,
            "unverified" => Status::Unverified,
            "retired" => Status::Retired,
            _ => return None,
        })
    }

    pub fn label(self) -> &'static str {
        match self {
            Status::Proven => "proven",
            Status::Tested => "tested",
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
    pub tier: Option<Tier>,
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

    let declared: Vec<String> = run.axioms.iter().map(|a| a.id.clone()).collect();
    let mut defs: BTreeMap<String, AxiomDef> = BTreeMap::new();
    for (def, first) in run.axioms.iter().zip(first_seen(&declared)) {
        match first {
            Some(j) => {
                let prev = &run.axioms[j];
                problems.push(format!(
                    "duplicate axiom ID {} ({}:{} and {}:{})",
                    def.id, prev.file, prev.line, def.file, def.line
                ));
            }
            None => {
                defs.insert(def.id.clone(), def.clone());
            }
        }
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

    let mut own: BTreeMap<String, (Status, Option<Tier>)> = BTreeMap::new();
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

    let ids: Vec<&String> = defs.keys().collect();
    let index: BTreeMap<&String, usize> = ids.iter().enumerate().map(|(i, id)| (*id, i)).collect();
    let graph: Vec<Vec<usize>> = defs
        .values()
        .map(|def| {
            def.depends
                .iter()
                .filter_map(|d| index.get(d).copied())
                .collect()
        })
        .collect();
    let failing: Vec<bool> = defs.keys().map(|id| own[id].0 == Status::Failing).collect();

    let mut reports: Vec<AxiomReport> = defs
        .values()
        .map(|def| {
            let (status, tier) = own[&def.id];
            let risk = crate::risk::at_risk(&graph, &failing, index[&def.id]);
            let at_risk: Vec<String> = ids
                .iter()
                .zip(risk)
                .filter(|(_, r)| *r)
                .map(|(id, _)| (*id).clone())
                .collect();
            let mut checks = checks_by_axiom.get(&def.id).cloned().unwrap_or_default();
            checks.sort_by(|a, b| {
                tier_of(&b.kind)
                    .cmp(&tier_of(&a.kind))
                    .then_with(|| a.check.cmp(&b.check))
            });
            AxiomReport {
                def: def.clone(),
                status,
                tier,
                checks,
                at_risk_from: at_risk,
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

/// An axiom's status and tier, by [`judge`] (CORE-1, CORE-2, CORE-3).
fn own_status(def: &AxiomDef, checks: &[CheckRecord]) -> (Status, Option<Tier>) {
    let evidence: Vec<Evidence> = checks.iter().map(Evidence::from).collect();
    judge(def.state == "retired", def.kind == "assumption", &evidence)
}
