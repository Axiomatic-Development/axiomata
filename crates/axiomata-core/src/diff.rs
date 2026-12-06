//! How axioms changed between two runs: which were added, removed or changed, and which
//! regressed (DIFF-1, DIFF-2, DIFF-3). Works on two manifests, wherever they came from.

use crate::model::{AxiomDef, CheckRecord, Status};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

/// Whether some ID in `ids` is `id`.
pub open spec fn has_id(ids: Seq<String>, id: String) -> bool {
    exists|i: int| 0 <= i < ids.len() && (#[trigger] ids[i])@ == id@
}

/// The first position in `ids` holding `id`, if any.
pub fn position(ids: &[String], id: &String) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < ids.len() && ids[i as int]@ == id@,
            None => !has_id(ids@, *id),
        },
{
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            i <= ids.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] ids@[k])@ != id@,
        decreases ids.len() - i,
    {
        if ids[i] == *id {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Pairs the axioms of two runs by ID (DIFF-1). The first `base.len()` entries are the base
/// axioms in order, each with the head axiom of the same ID or none (removed). The entries
/// after them are the head axioms with no base axiom of their ID (added), in order, each once.
/// Every head axiom is in one or the other.
pub fn pair_by_id(base: &[String], head: &[String]) -> (r: Vec<(Option<usize>, Option<usize>)>)
    ensures
        r.len() >= base.len(),
        forall|k: int|
            0 <= k < base.len() ==> (#[trigger] r[k]).0 == Some(k as usize) && match r[k].1 {
                Some(j) => j < head.len() && head[j as int]@ == base[k]@,
                None => !has_id(head@, base[k]),
            },
        forall|k: int|
            base.len() <= k < r.len() ==> (#[trigger] r[k]).0 is None && match r[k].1 {
                Some(j) => j < head.len() && !has_id(base@, head[j as int]),
                None => false,
            },
        forall|k1: int, k2: int|
            base.len() <= k1 < k2 < r.len() ==> (#[trigger] r[k1]).1.unwrap() < (
            #[trigger] r[k2]).1.unwrap(),
        forall|j: int|
            0 <= j < head.len() ==> has_id(base@, #[trigger] head[j]) || exists|k: int|
                base.len() <= k < r.len() && (#[trigger] r[k]).1 == Some(j as usize),
{
    let mut r: Vec<(Option<usize>, Option<usize>)> = Vec::new();
    let mut i: usize = 0;
    while i < base.len()
        invariant
            i <= base.len(),
            r.len() == i,
            forall|k: int|
                0 <= k < i ==> (#[trigger] r[k]).0 == Some(k as usize) && match r[k].1 {
                    Some(j) => j < head.len() && head[j as int]@ == base[k]@,
                    None => !has_id(head@, base[k]),
                },
        decreases base.len() - i,
    {
        let found = position(head, &base[i]);
        let ghost before = r@;
        r.push((Some(i), found));
        proof {
            assert forall|k: int| 0 <= k < i implies r@[k] == before[k] by {}
        }
        i += 1;
    }
    let mut j: usize = 0;
    while j < head.len()
        invariant
            j <= head.len(),
            r.len() >= base.len(),
            forall|k: int|
                0 <= k < base.len() ==> (#[trigger] r[k]).0 == Some(k as usize) && match r[k].1 {
                    Some(m) => m < head.len() && head[m as int]@ == base[k]@,
                    None => !has_id(head@, base[k]),
                },
            forall|k: int|
                base.len() <= k < r.len() ==> (#[trigger] r[k]).0 is None && match r[k].1 {
                    Some(m) => m < j && !has_id(base@, head[m as int]),
                    None => false,
                },
            forall|k1: int, k2: int|
                base.len() <= k1 < k2 < r.len() ==> (#[trigger] r[k1]).1.unwrap() < (
                #[trigger] r[k2]).1.unwrap(),
            forall|m: int|
                0 <= m < j ==> has_id(base@, #[trigger] head[m]) || exists|k: int|
                    base.len() <= k < r.len() && (#[trigger] r[k]).1 == Some(m as usize),
        decreases head.len() - j,
    {
        let found = position(base, &head[j]);
        if found.is_none() {
            let ghost before = r@;
            r.push((None, Some(j)));
            proof {
                assert forall|k: int| 0 <= k < before.len() implies r@[k] == before[k] by {}
                assert(r@[before.len() as int] == (None::<usize>, Some(j)));
                assert forall|m: int|
                    0 <= m < j + 1 implies has_id(base@, #[trigger] head[m]) || exists|k: int|
                        base.len() <= k < r.len() && (#[trigger] r[k]).1 == Some(m as usize) by {
                    if m == j {
                        assert(r[before.len() as int].1 == Some(m as usize));
                    } else if !has_id(base@, head[m]) {
                        let k = choose|k: int|
                            base.len() <= k < before.len() && (#[trigger] before[k]).1 == Some(
                                m as usize,
                            );
                        assert(r[k] == before[k]);
                    }
                }
            }
        }
        j += 1;
    }
    r
}

/// How good a status is, for comparing two runs of one axiom (DIFF-3): failing is worst, then
/// unverified, unchecked, tested or assumed, and proven is best. A retired axiom has no rank.
pub open spec fn rank(status: Status) -> Option<u8> {
    match status {
        Status::Failing => Some(0u8),
        Status::Unverified => Some(1u8),
        Status::Unchecked => Some(2u8),
        Status::Tested | Status::Assumed => Some(3u8),
        Status::Proven => Some(4u8),
        Status::Retired => None,
    }
}

/// Whether going from `base` to `head` is a regression (DIFF-3): both have a rank and
/// `head`'s is lower.
pub open spec fn regressed(base: Status, head: Status) -> bool {
    match (rank(base), rank(head)) {
        (Some(b), Some(h)) => h < b,
        _ => false,
    }
}

/// The rank of a status, by [`rank`].
pub fn status_rank(status: Status) -> (r: Option<u8>)
    ensures
        r == rank(status),
{
    match status {
        Status::Failing => Some(0),
        Status::Unverified => Some(1),
        Status::Unchecked => Some(2),
        Status::Tested | Status::Assumed => Some(3),
        Status::Proven => Some(4),
        Status::Retired => None,
    }
}

/// Whether going from `base` to `head` is a regression, by [`regressed`] (DIFF-3). Starting to
/// fail always is, unless the axiom was retired or already failing; retiring never is.
pub fn is_regression(base: Status, head: Status) -> (r: bool)
    ensures
        r == regressed(base, head),
        head == Status::Failing && base != Status::Failing && base != Status::Retired ==> r,
        head == Status::Retired ==> !r,
        base == head ==> !r,
{
    match (status_rank(base), status_rank(head)) {
        (Some(b), Some(h)) => h < b,
        _ => false,
    }
}

}

/// A manifest, as far as a diff reads it.
#[derive(Debug, Clone, Deserialize)]
pub struct Manifest {
    pub version: u32,
    pub passed: bool,
    pub axioms: Vec<ManifestAxiom>,
}

/// The manifest format version this diff reads.
pub const MANIFEST_VERSION: u32 = 2;

/// One axiom as a manifest records it.
#[derive(Debug, Clone, Deserialize, Serialize, PartialEq)]
pub struct ManifestAxiom {
    #[serde(flatten)]
    pub def: AxiomDef,
    pub status: String,
    pub tier: Option<String>,
    pub checks: Vec<CheckRecord>,
    pub definition_hash: String,
}

/// Reads a manifest, refusing one whose format version this diff doesn't read.
pub fn parse_manifest(text: &str) -> Result<Manifest, String> {
    let manifest: Manifest = serde_json::from_str(text).map_err(|e| e.to_string())?;
    if manifest.version != MANIFEST_VERSION {
        return Err(format!(
            "manifest version {} is not the version {MANIFEST_VERSION} this axiomata reads",
            manifest.version
        ));
    }
    Ok(manifest)
}

/// What happened to an axiom between two runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Change {
    Added,
    Removed,
    Changed,
}

/// What happened to one check of an axiom present in both runs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CheckChange {
    /// `module::check`.
    pub path: String,
    pub kind: String,
    /// `added`, `removed`, or `changed` when its kind, hash, dependency hashes or outcome
    /// differ.
    pub change: String,
    pub base_status: Option<String>,
    pub head_status: Option<String>,
    /// Whether what it checks changed: its kind, hash or dependency hashes.
    pub code_changed: bool,
}

/// One axiom that was added, removed or changed.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct AxiomChange {
    pub id: String,
    pub package: String,
    pub change: Change,
    /// Whether its status got worse (DIFF-3).
    pub regressed: bool,
    pub base_status: Option<String>,
    pub head_status: Option<String>,
    pub base_state: Option<String>,
    pub head_state: Option<String>,
    pub base_tier: Option<String>,
    pub head_tier: Option<String>,
    /// Whether its definition hash differs: kind, statement, formal form or dependencies.
    pub definition_changed: bool,
    /// Its checks that were added, removed or changed. Empty for an added or removed axiom.
    pub checks: Vec<CheckChange>,
    /// The statement, as of head if it's there, else base.
    pub statement: String,
}

/// The axioms that differ between two runs, base axioms first in their order, then added ones
/// in theirs (DIFF-1, DIFF-2, DIFF-3).
pub fn diff(base: &[ManifestAxiom], head: &[ManifestAxiom]) -> Vec<AxiomChange> {
    let base_ids: Vec<String> = base.iter().map(|a| a.def.id.clone()).collect();
    let head_ids: Vec<String> = head.iter().map(|a| a.def.id.clone()).collect();
    pair_by_id(&base_ids, &head_ids)
        .into_iter()
        .filter_map(|pair| match pair {
            (Some(b), Some(h)) => compare(&base[b], &head[h]),
            (Some(b), None) => Some(one_side(&base[b], Change::Removed)),
            (None, Some(h)) => Some(one_side(&head[h], Change::Added)),
            (None, None) => None,
        })
        .collect()
}

fn one_side(a: &ManifestAxiom, change: Change) -> AxiomChange {
    let (base, head) = match change {
        Change::Removed => (Some(a), None),
        _ => (None, Some(a)),
    };
    AxiomChange {
        id: a.def.id.clone(),
        package: a.def.package.clone(),
        change,
        regressed: false,
        base_status: base.map(|a| a.status.clone()),
        head_status: head.map(|a| a.status.clone()),
        base_state: base.map(|a| a.def.state.clone()),
        head_state: head.map(|a| a.def.state.clone()),
        base_tier: base.and_then(|a| a.tier.clone()),
        head_tier: head.and_then(|a| a.tier.clone()),
        definition_changed: false,
        checks: Vec::new(),
        statement: a.def.statement.clone(),
    }
}

/// The change to an axiom present in both runs, or `None` if nothing DIFF-2 names differs.
fn compare(base: &ManifestAxiom, head: &ManifestAxiom) -> Option<AxiomChange> {
    let checks = compare_checks(&base.checks, &head.checks);
    let definition_changed = base.definition_hash != head.definition_hash;
    let changed = definition_changed
        || base.def.state != head.def.state
        || base.status != head.status
        || base.tier != head.tier
        || !checks.is_empty();
    if !changed {
        return None;
    }
    let regressed = match (Status::parse(&base.status), Status::parse(&head.status)) {
        (Some(b), Some(h)) => is_regression(b, h),
        _ => false,
    };
    Some(AxiomChange {
        id: head.def.id.clone(),
        package: head.def.package.clone(),
        change: Change::Changed,
        regressed,
        base_status: Some(base.status.clone()),
        head_status: Some(head.status.clone()),
        base_state: Some(base.def.state.clone()),
        head_state: Some(head.def.state.clone()),
        base_tier: base.tier.clone(),
        head_tier: head.tier.clone(),
        definition_changed,
        checks,
        statement: head.def.statement.clone(),
    })
}

/// The checks added, removed or changed, paired by path, in path order.
fn compare_checks(base: &[CheckRecord], head: &[CheckRecord]) -> Vec<CheckChange> {
    let by_path = |checks: &[CheckRecord]| -> BTreeMap<String, CheckRecord> {
        checks.iter().map(|c| (c.path(), c.clone())).collect()
    };
    let base = by_path(base);
    let head = by_path(head);
    let mut paths: Vec<&String> = base.keys().chain(head.keys()).collect();
    paths.sort();
    paths.dedup();
    paths
        .into_iter()
        .filter_map(|path| {
            let (b, h) = (base.get(path), head.get(path));
            let (change, code_changed) = match (b, h) {
                (Some(b), Some(h)) => {
                    let code = b.kind != h.kind || b.hash != h.hash || b.deps != h.deps;
                    if !code && b.status == h.status {
                        return None;
                    }
                    ("changed", code)
                }
                (None, Some(_)) => ("added", true),
                (Some(_), None) => ("removed", true),
                (None, None) => return None,
            };
            let either = h.or(b).expect("a path comes from one side");
            Some(CheckChange {
                path: path.clone(),
                kind: either.kind.clone(),
                change: change.into(),
                base_status: b.map(|c| c.status.clone()),
                head_status: h.map(|c| c.status.clone()),
                code_changed,
            })
        })
        .collect()
}
