//! The lockfile: approval for locked axioms.
//!
//! `axiomata lock` records a hash of every locked axiom's definition and of each of its
//! checks, as `check:own-file:other-files`: the check itself, what it uses in its own file
//! (CORE-11), and the test code it reaches in other files (CORE-12). `axiomata check` fails
//! if any of them changed, disappeared, or was unlocked since. Approving a change means re-running `axiomata lock` and
//! committing `axiomata.lock`, which is a step for a person, not an agent.

use crate::model::{AxiomReport, CheckRecord, Status};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::*;

pub const FILE: &str = "axiomata.lock";

#[derive(Debug, Default, Serialize, Deserialize, PartialEq)]
pub struct Lockfile {
    #[serde(default)]
    pub axioms: BTreeMap<String, LockedAxiom>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct LockedAxiom {
    pub definition: String,
    /// Check path -> `check-hash:own-file-hash:other-files-hash`. Entries written by 0.0.1
    /// hold the check hash alone, and entries written by 0.1 have no other-files hash.
    #[serde(default)]
    pub checks: BTreeMap<String, String>,
}

verus! {

/// A check as its lockfile entry approved it: `hash:own:other`. Entries written by 0.0.1 have
/// no `own` part, and entries written by 0.1 have no `other` part.
pub struct LockedCheck {
    pub path: String,
    pub hash: String,
    pub own: Option<String>,
    pub other: Option<String>,
}

/// A check as it is now.
pub struct CurrentCheck {
    pub path: String,
    pub hash: String,
    pub own: String,
    pub other: Option<String>,
}

/// A locked axiom as it is now.
pub struct Current {
    pub locked: bool,
    pub definition: String,
    pub checks: Vec<CurrentCheck>,
}

/// What comparing a lock entry with the current state finds. Checks are named by their index
/// in the entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Finding {
    /// The axiom is gone.
    Removed,
    /// The axiom is no longer locked.
    Unlocked,
    DefinitionChanged,
    CheckRemoved(usize),
    /// The check itself changed.
    CheckChanged(usize),
    /// Something the check uses in its own file changed (CORE-11).
    OwnChanged(usize),
    /// Test code the check reaches in other files changed (CORE-12).
    OtherChanged(usize),
    /// Not a violation: the entry predates own-file hashes (CORE-11).
    OlderEntry(usize),
    /// Not a violation: the entry predates other-files hashes (CORE-12).
    WithoutOtherFiles(usize),
}

/// Whether a finding needs a person's approval.
pub open spec fn is_violation(f: Finding) -> bool {
    !(f is OlderEntry || f is WithoutOtherFiles)
}

/// No two current checks share a path.
pub open spec fn unique_paths(cs: Seq<CurrentCheck>) -> bool {
    forall|i: int, j: int|
        0 <= i < cs.len() && 0 <= j < cs.len() && i != j ==> (#[trigger] cs[i]).path@ != (
        #[trigger] cs[j]).path@
}

/// Whether check `c` is still what entry `l` approved: the check itself, what it uses in its
/// own file if the entry recorded that, and the test code it reaches in other files if the
/// entry recorded that.
pub open spec fn same_check(l: LockedCheck, c: CurrentCheck) -> bool {
    &&& l.hash@ == c.hash@
    &&& l.own matches Some(o) ==> o@ == c.own@
    &&& l.own is Some ==> (l.other matches Some(lo) ==> (c.other matches Some(co) && co@ == lo@))
}

/// Whether locked check `l` is still there and unchanged.
pub open spec fn kept(l: LockedCheck, cs: Seq<CurrentCheck>) -> bool {
    exists|j: int| 0 <= j < cs.len() && (#[trigger] cs[j]).path@ == l.path@ && same_check(l, cs[j])
}

/// Whether a locked axiom is exactly as approved (CORE-6): still there, still locked, the
/// same definition, and every approved check kept. Checks added since don't matter.
pub open spec fn unchanged(definition: String, locked: Seq<LockedCheck>, current: Option<&Current>) -> bool {
    match current {
        None => false,
        Some(c) => {
            &&& c.locked
            &&& c.definition@ == definition@
            &&& forall|i: int| 0 <= i < locked.len() ==> kept(#[trigger] locked[i], c.checks@)
        },
    }
}

/// Whether a list of findings holds a violation.
pub open spec fn any_violation(r: Seq<Finding>) -> bool {
    exists|k: int| 0 <= k < r.len() && is_violation(#[trigger] r[k])
}

/// What a finding about check `i` says, when it says something about one.
pub open spec fn finding_true(
    f: Finding,
    locked: Seq<LockedCheck>,
    cs: Seq<CurrentCheck>,
) -> bool {
    match f {
        Finding::CheckRemoved(i) => i < locked.len() && forall|j: int|
            0 <= j < cs.len() ==> (#[trigger] cs[j]).path@ != locked[i as int].path@,
        Finding::CheckChanged(i) => i < locked.len() && exists|j: int|
            0 <= j < cs.len() && (#[trigger] cs[j]).path@ == locked[i as int].path@
                && cs[j].hash@ != locked[i as int].hash@,
        Finding::OwnChanged(i) => i < locked.len() && exists|j: int|
            0 <= j < cs.len() && (#[trigger] cs[j]).path@ == locked[i as int].path@
                && cs[j].hash@ == locked[i as int].hash@ && (locked[i as int].own matches Some(o)
                && o@ != cs[j].own@),
        Finding::OtherChanged(i) => i < locked.len() && exists|j: int|
            0 <= j < cs.len() && (#[trigger] cs[j]).path@ == locked[i as int].path@
                && cs[j].hash@ == locked[i as int].hash@ && (locked[i as int].own matches Some(o)
                && o@ == cs[j].own@) && !same_check(locked[i as int], cs[j]),
        Finding::OlderEntry(i) => i < locked.len() && locked[i as int].own is None,
        Finding::WithoutOtherFiles(i) => i < locked.len() && locked[i as int].other is None,
        _ => true,
    }
}

/// The current check with `path`, if there is one.
fn find(cs: &[CurrentCheck], path: &String) -> (r: Option<usize>)
    ensures
        r matches Some(j) ==> j < cs.len() && cs[j as int].path@ == path@,
        r is None ==> forall|j: int| 0 <= j < cs.len() ==> (#[trigger] cs[j]).path@ != path@,
{
    let mut j: usize = 0;
    while j < cs.len()
        invariant
            j <= cs.len(),
            forall|k: int| 0 <= k < j ==> (#[trigger] cs[k]).path@ != path@,
        decreases cs.len() - j,
    {
        if cs[j].path == *path {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// Compares a lock entry with the current state of its axiom (CORE-6, CORE-11, CORE-12). It
/// finds a violation exactly when the axiom changed from what was approved, and each finding
/// says truly what changed: the check itself, what it uses in its own file, or the test code
/// it reaches in other files, each apart from the others.
pub fn compare(definition: &String, locked: &[LockedCheck], current: Option<&Current>) -> (r: Vec<Finding>)
    requires
        current matches Some(c) ==> unique_paths(c.checks@),
    ensures
        any_violation(r@) <==> !unchanged(*definition, locked@, current),
        current matches Some(c) ==> forall|k: int|
            0 <= k < r.len() ==> finding_true(#[trigger] r[k], locked@, c.checks@),
{
    let mut r: Vec<Finding> = Vec::new();
    let c = match current {
        None => {
            r.push(Finding::Removed);
            assert(is_violation(r@[0]));
            return r;
        },
        Some(c) => c,
    };
    if !c.locked {
        r.push(Finding::Unlocked);
        assert(is_violation(r@[0]));
        return r;
    }
    let same_definition = c.definition == *definition;
    if !same_definition {
        r.push(Finding::DefinitionChanged);
        assert(is_violation(r@[0]));
    }
    let mut i: usize = 0;
    while i < locked.len()
        invariant
            current == Some(c),
            c.locked,
            same_definition == (c.definition@ == definition@),
            unique_paths(c.checks@),
            i <= locked.len(),
            any_violation(r@) <==> !(same_definition && forall|k: int|
                0 <= k < i ==> kept(#[trigger] locked@[k], c.checks@)),
            forall|k: int| 0 <= k < r.len() ==> finding_true(#[trigger] r[k], locked@, c.checks@),
            forall|k: int| 0 <= k < r.len() ==> match #[trigger] r[k] {
                Finding::CheckRemoved(x) | Finding::CheckChanged(x) | Finding::OwnChanged(x)
                | Finding::OtherChanged(x) | Finding::OlderEntry(x)
                | Finding::WithoutOtherFiles(x) => x < i,
                _ => true,
            },
        decreases locked.len() - i,
    {
        let l = &locked[i];
        let ghost before = r@;
        let ghost was_kept = kept(locked@[i as int], c.checks@);
        let ghost mut violation = false;
        match find(&c.checks, &l.path) {
            None => {
                r.push(Finding::CheckRemoved(i));
                proof {
                    violation = true;
                }
            },
            Some(j) => {
                let cc = &c.checks[j];
                proof {
                    assert(c.checks@[j as int] == *cc);
                    assert forall|m: int|
                        0 <= m < c.checks@.len() && (#[trigger] c.checks@[m]).path@ == l.path@
                        implies m == j by {}
                }
                if cc.hash != l.hash {
                    r.push(Finding::CheckChanged(i));
                    proof {
                        violation = true;
                    }
                } else {
                    match &l.own {
                        None => r.push(Finding::OlderEntry(i)),
                        Some(o) => {
                            if *o != cc.own {
                                r.push(Finding::OwnChanged(i));
                                proof {
                                    violation = true;
                                }
                            } else {
                                match (&l.other, &cc.other) {
                                    (Some(lo), Some(co)) => {
                                        if lo != co {
                                            r.push(Finding::OtherChanged(i));
                                            proof {
                                                violation = true;
                                            }
                                        }
                                    },
                                    (Some(_), None) => {
                                        r.push(Finding::OtherChanged(i));
                                        proof {
                                            violation = true;
                                        }
                                    },
                                    (None, Some(_)) => r.push(Finding::WithoutOtherFiles(i)),
                                    (None, None) => {},
                                }
                            }
                        },
                    }
                }
            },
        }
        proof {
            assert(violation == !was_kept);
            assert forall|k: int| 0 <= k < before.len() implies r@[k] == before[k] by {}
            if r.len() > before.len() {
                assert(r.len() == before.len() + 1);
                assert(is_violation(r@[before.len() as int]) == violation);
            } else {
                assert(r@ == before);
                assert(!violation);
            }
            if any_violation(r@) && !violation {
                let k = choose|k: int| 0 <= k < r.len() && is_violation(#[trigger] r@[k]);
                if k < before.len() {
                    assert(r@[k] == before[k]);
                }
            }
            if any_violation(before) {
                let k = choose|k: int| 0 <= k < before.len() && is_violation(#[trigger] before[k]);
                assert(r@[k] == before[k]);
            }
            if violation {
                assert(is_violation(r@[before.len() as int]));
            }
            if was_kept && forall|k: int| 0 <= k < i ==> kept(#[trigger] locked@[k], c.checks@) {
                assert forall|k: int| 0 <= k < i + 1 implies kept(
                    #[trigger] locked@[k],
                    c.checks@,
                ) by {}
            }
        }
        i += 1;
    }
    r
}

/// Where a named axiom stands for `axiomata lock <ID>...`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Standing {
    Missing,
    NotLocked,
    Failing,
    Ready,
}

/// Where an entry of the new lockfile comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// The existing entry at this index, kept as it was.
    Kept(usize),
    /// A fresh entry for the named axiom at this index.
    Written(usize),
}

/// Why `axiomata lock <ID>...` refused: the named axiom at `index` and where it stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Refused {
    pub index: usize,
    pub standing: Standing,
}

/// Whether `id` is among `ids`.
pub open spec fn named(ids: Seq<String>, id: String) -> bool {
    exists|i: int| 0 <= i < ids.len() && (#[trigger] ids[i])@ == id@
}

/// Whether `out` writes a fresh entry for the named axiom at index `i`.
pub open spec fn writes(out: Seq<Source>, i: int) -> bool {
    out.contains(Source::Written(i as usize))
}

/// Plans `axiomata lock <ID>...` (CORE-15): given the IDs of the existing entries and the
/// named axioms with where each stands, the new lockfile writes a fresh entry for every named
/// axiom and keeps every other existing entry as it was, and nothing else. It refuses,
/// planning nothing, exactly when a named axiom is missing, not locked or failing.
pub fn plan_update(existing: &[String], ids: &[String], standing: &[Standing]) -> (r: Result<
    Vec<Source>,
    Refused,
>)
    requires
        ids.len() == standing.len(),
    ensures
        r is Err <==> exists|i: int| 0 <= i < standing.len() && !(#[trigger] standing[i] is Ready),
        r matches Err(x) ==> x.index < ids.len(),
        r matches Err(x) ==> standing[x.index as int] == x.standing,
        r matches Err(x) ==> !(x.standing is Ready),
        r matches Ok(out) ==> {
            &&& forall|i: int| 0 <= i < ids.len() ==> #[trigger] writes(out@, i)
            &&& forall|e: int|
                0 <= e < existing.len() ==> (out@.contains(Source::Kept(e as usize)) <==> !named(
                    ids@,
                    #[trigger] existing[e],
                ))
            &&& forall|k: int|
                0 <= k < out.len() ==> match #[trigger] out[k] {
                    Source::Kept(e) => e < existing.len(),
                    Source::Written(i) => i < ids.len(),
                }
        },
{
    let mut i: usize = 0;
    while i < standing.len()
        invariant
            i <= standing.len(),
            ids.len() == standing.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] standing[j] is Ready,
        decreases standing.len() - i,
    {
        match standing[i] {
            Standing::Ready => {},
            other => return Err(Refused { index: i, standing: other }),
        }
        i += 1;
    }
    let mut out: Vec<Source> = Vec::new();
    let mut e: usize = 0;
    while e < existing.len()
        invariant
            e <= existing.len(),
            forall|k: int|
                0 <= k < out.len() ==> match #[trigger] out[k] {
                    Source::Kept(x) => x < e,
                    Source::Written(_) => false,
                },
            forall|x: int|
                0 <= x < e ==> (out@.contains(Source::Kept(x as usize)) <==> !named(
                    ids@,
                    #[trigger] existing[x],
                )),
        decreases existing.len() - e,
    {
        let mut j: usize = 0;
        let mut found = false;
        while j < ids.len()
            invariant
                j <= ids.len(),
                e < existing.len(),
                found == exists|m: int| 0 <= m < j && (#[trigger] ids[m])@ == existing[e as int]@,
            decreases ids.len() - j,
        {
            if ids[j] == existing[e] {
                found = true;
            }
            j += 1;
        }
        let ghost before = out@;
        if !found {
            out.push(Source::Kept(e));
        }
        proof {
            assert forall|x: int| 0 <= x <= e implies (out@.contains(Source::Kept(x as usize))
                <==> !named(ids@, #[trigger] existing[x])) by {
                if x < e {
                    if out@.contains(Source::Kept(x as usize)) && !before.contains(
                        Source::Kept(x as usize),
                    ) {
                        let k = choose|k: int| 0 <= k < out.len() && out@[k] == Source::Kept(x as usize);
                        assert(k == before.len());
                    }
                    if before.contains(Source::Kept(x as usize)) {
                        let k = choose|k: int|
                            0 <= k < before.len() && before[k] == Source::Kept(x as usize);
                        assert(out@[k] == before[k]);
                    }
                } else {
                    if found {
                        if out@.contains(Source::Kept(x as usize)) {
                            let k = choose|k: int| 0 <= k < out.len() && out@[k] == Source::Kept(x as usize);
                            assert(before[k] == out@[k]);
                        }
                    } else {
                        assert(out@[before.len() as int] == Source::Kept(e));
                    }
                }
            }
        }
        e += 1;
    }
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            i <= ids.len(),
            forall|k: int|
                0 <= k < out.len() ==> match #[trigger] out[k] {
                    Source::Kept(x) => x < existing.len(),
                    Source::Written(x) => x < i,
                },
            forall|x: int|
                0 <= x < existing.len() ==> (out@.contains(Source::Kept(x as usize)) <==> !named(
                    ids@,
                    #[trigger] existing[x],
                )),
            forall|x: int| 0 <= x < i ==> #[trigger] writes(out@, x),
        decreases ids.len() - i,
    {
        let ghost before = out@;
        out.push(Source::Written(i));
        proof {
            assert(out@[before.len() as int] == Source::Written(i));
            assert forall|x: int| 0 <= x < existing.len() implies (out@.contains(
                Source::Kept(x as usize),
            ) <==> !named(ids@, #[trigger] existing[x])) by {
                if out@.contains(Source::Kept(x as usize)) {
                    let k = choose|k: int| 0 <= k < out.len() && out@[k] == Source::Kept(x as usize);
                    assert(k < before.len());
                    assert(before[k] == out@[k]);
                }
                if before.contains(Source::Kept(x as usize)) {
                    let k = choose|k: int|
                        0 <= k < before.len() && before[k] == Source::Kept(x as usize);
                    assert(out@[k] == before[k]);
                }
            }
            assert forall|x: int| 0 <= x < i + 1 implies #[trigger] writes(out@, x) by {
                if x < i {
                    assert(writes(before, x));
                    let k = choose|k: int|
                        0 <= k < before.len() && before[k] == Source::Written(x as usize);
                    assert(out@[k] == before[k]);
                } else {
                    assert(out@[before.len() as int] == Source::Written(x as usize));
                }
            }
        }
        i += 1;
    }
    Ok(out)
}

}

/// Builds the lockfile for the current state. Refuses if a locked axiom is failing.
pub fn build(reports: &[AxiomReport]) -> Result<Lockfile, String> {
    let mut lock = Lockfile::default();
    for r in reports.iter().filter(|r| r.def.state == "locked") {
        lock.axioms.insert(r.def.id.clone(), entry(r)?);
    }
    Ok(lock)
}

/// Approves only the axioms in `ids`, as [`plan_update`] plans it: their entries are written
/// for the current state, and every other entry of `existing` is kept as it was, so changes to
/// other locked axioms still need their own approval (CORE-15). Refuses if a named axiom is
/// missing, not locked or failing.
pub fn update(
    existing: &Lockfile,
    reports: &[AxiomReport],
    ids: &BTreeSet<String>,
) -> Result<Lockfile, String> {
    let existing_ids: Vec<String> = existing.axioms.keys().cloned().collect();
    let ids: Vec<String> = ids.iter().cloned().collect();
    let named: Vec<Option<&AxiomReport>> = ids
        .iter()
        .map(|id| reports.iter().find(|r| &r.def.id == id))
        .collect();
    let standing: Vec<Standing> = named
        .iter()
        .map(|r| match r {
            None => Standing::Missing,
            Some(r) if r.def.state != "locked" => Standing::NotLocked,
            Some(r) if r.status == Status::Failing => Standing::Failing,
            Some(_) => Standing::Ready,
        })
        .collect();
    let plan = plan_update(&existing_ids, &ids, &standing).map_err(|refused| {
        let id = &ids[refused.index];
        match (refused.standing, named[refused.index]) {
            (Standing::NotLocked, Some(r)) => format!("{id} is {}, not locked", r.def.state),
            (Standing::Failing, _) => format!("{id} is failing; fix it before locking it"),
            _ => format!("{id} is not among the axioms checked"),
        }
    })?;
    let mut axioms = BTreeMap::new();
    for source in plan {
        match source {
            Source::Kept(e) => {
                let id = &existing_ids[e];
                axioms.insert(id.clone(), existing.axioms[id].clone());
            }
            Source::Written(i) => {
                let r = named[i].expect("a planned axiom was found");
                axioms.insert(ids[i].clone(), entry(r)?);
            }
        }
    }
    Ok(Lockfile { axioms })
}

/// The lockfile entry for a locked axiom as it is now.
fn entry(r: &AxiomReport) -> Result<LockedAxiom, String> {
    if r.status == Status::Failing {
        return Err(format!("{} is failing; fix it before locking it", r.def.id));
    }
    Ok(LockedAxiom {
        definition: r.definition_hash.clone(),
        checks: r
            .checks
            .iter()
            .map(|c| (c.path(), format!("{}:{}", c.hash, c.deps)))
            .collect(),
    })
}

pub fn to_toml(lock: &Lockfile) -> String {
    let body = toml::to_string_pretty(lock).expect("lockfile serialises");
    format!(
        "# Generated by `axiomata lock`. Do not edit by hand.\n\
         # Committing a change to this file approves a change to a locked axiom.\n\n{body}"
    )
}

#[derive(Debug, Default)]
pub struct Verdict {
    /// Changes that need approval. Any of these fails the check.
    pub violations: Vec<String>,
    /// Worth knowing, not failures.
    pub notes: Vec<String>,
}

/// A report's checks as `compare` takes them: one per path, the last if a path repeats, with
/// `deps` split into what the check uses in its own file and in other files.
fn current_checks(r: &AxiomReport) -> Vec<CurrentCheck> {
    let by_path: BTreeMap<String, &CheckRecord> = r.checks.iter().map(|c| (c.path(), c)).collect();
    by_path
        .into_iter()
        .map(|(path, c)| {
            let (own, other) = match c.deps.split_once(':') {
                Some((own, other)) => (own, Some(other.to_string())),
                None => (c.deps.as_str(), None),
            };
            CurrentCheck {
                path,
                hash: c.hash.clone(),
                own: own.to_string(),
                other,
            }
        })
        .collect()
}

/// Compares the lockfile with the current state, by [`compare`] for each locked axiom
/// (CORE-6, CORE-11, CORE-12).
pub fn verify(lock: &Lockfile, reports: &[AxiomReport]) -> Verdict {
    let mut v = Verdict::default();
    let mut older_entries = 0;
    let mut without_other_files = 0;
    let by_id: BTreeMap<&str, &AxiomReport> =
        reports.iter().map(|r| (r.def.id.as_str(), r)).collect();

    for (id, locked) in &lock.axioms {
        let report = by_id.get(id.as_str());
        let locked_checks: Vec<LockedCheck> = locked
            .checks
            .iter()
            .map(|(path, value)| {
                let mut parts = value.splitn(3, ':');
                LockedCheck {
                    path: path.clone(),
                    hash: parts.next().unwrap_or_default().to_string(),
                    own: parts.next().map(str::to_string),
                    other: parts.next().map(str::to_string),
                }
            })
            .collect();
        let current = report.map(|r| Current {
            locked: r.def.state == "locked",
            definition: r.definition_hash.clone(),
            checks: current_checks(r),
        });
        for finding in compare(&locked.definition, &locked_checks, current.as_ref()) {
            let path = |i: usize| &locked_checks[i].path;
            match finding {
                Finding::Removed => v.violations.push(format!("{id} is locked but was removed")),
                Finding::Unlocked => v.violations.push(format!(
                    "{id} was changed from locked to {} without approval",
                    report.map(|r| r.def.state.as_str()).unwrap_or_default()
                )),
                Finding::DefinitionChanged => v
                    .violations
                    .push(format!("{id}'s definition changed without approval")),
                Finding::CheckRemoved(i) => v
                    .violations
                    .push(format!("{id}: check {} was removed", path(i))),
                Finding::CheckChanged(i) => v
                    .violations
                    .push(format!("{id}: check {} changed", path(i))),
                Finding::OwnChanged(i) => v.violations.push(format!(
                    "{id}: something check {} uses in its file changed (a helper, generator or constant)",
                    path(i)
                )),
                Finding::OtherChanged(i) => v.violations.push(format!(
                    "{id}: test code check {} reaches in another file changed (a helper, generator or constant)",
                    path(i)
                )),
                Finding::OlderEntry(_) => older_entries += 1,
                Finding::WithoutOtherFiles(_) => without_other_files += 1,
            }
        }
        if let Some(r) = report
            && r.def.state == "locked"
        {
            for c in r
                .checks
                .iter()
                .filter(|c| !locked.checks.contains_key(&c.path()))
            {
                v.notes
                    .push(format!("{id}: new check {} is not locked yet", c.path()));
            }
        }
    }

    if older_entries > 0 {
        v.notes.push(format!(
            "{older_entries} locked check(s) were approved before 0.0.2, so their lock doesn't cover the helpers they use yet; run `axiomata lock` to cover them"
        ));
    }

    if without_other_files > 0 {
        v.notes.push(format!(
            "{without_other_files} locked check(s) were approved before locks covered test code in other files; run `axiomata lock` to cover it"
        ));
    }

    for r in reports.iter().filter(|r| r.def.state == "locked") {
        if !lock.axioms.contains_key(&r.def.id) {
            v.violations.push(format!(
                "{} is marked locked but hasn't been approved; run `axiomata lock`",
                r.def.id
            ));
        }
        if matches!(r.status, Status::Unverified | Status::Unchecked) {
            v.notes.push(format!(
                "{} is locked but has no passing evidence",
                r.def.id
            ));
        }
    }
    v
}
