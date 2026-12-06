use crate::diff::{Change, ManifestAxiom, diff, parse_manifest};
use crate::model::{AxiomDef, CheckRecord, Status};
use crate::{DIFF_1, DIFF_2, DIFF_3};
use axiomata::proptest::prelude::*;
use std::collections::BTreeSet;

fn axiom(id: &str, status: &str, checks: Vec<CheckRecord>) -> ManifestAxiom {
    ManifestAxiom {
        def: AxiomDef {
            id: id.into(),
            kind: "invariant".into(),
            state: "accepted".into(),
            origin: "human".into(),
            statement: format!("{id} statement"),
            formal: None,
            why: Some("because".into()),
            depends: vec![],
            proven_by: vec![],
            trusts: vec![],
            file: "src/lib.rs".into(),
            line: 1,
            module: "p".into(),
            package: "p".into(),
        },
        status: status.into(),
        tier: (status == "tested").then(|| "tested".into()),
        checks,
        definition_hash: format!("def-{id}"),
    }
}

fn check(name: &str, status: &str) -> CheckRecord {
    CheckRecord {
        axiom: "A-1".into(),
        check: name.into(),
        module: "p::checks".into(),
        kind: "example".into(),
        status: status.into(),
        message: None,
        file: "src/checks.rs".into(),
        line: 1,
        hash: format!("h-{name}"),
        deps: "d:e".into(),
    }
}

/// Distinct IDs `A-0` to `A-7`, some of them, in a random order.
#[derive(Debug, Clone)]
struct Ids(Vec<String>);

impl Arbitrary for Ids {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        prop::sample::subsequence((0..8).collect::<Vec<_>>(), 0..=8)
            .prop_shuffle()
            .prop_map(|v| Ids(v.into_iter().map(|i| format!("A-{i}")).collect()))
            .boxed()
    }
}

#[axiomata::property(DIFF_1)]
fn every_axiom_is_accounted_for_once(base_ids: Ids, head_ids: Ids) {
    let (base_ids, head_ids) = (base_ids.0, head_ids.0);
    let base: Vec<_> = base_ids
        .iter()
        .map(|i| axiom(i, "tested", vec![]))
        .collect();
    let mut head: Vec<_> = head_ids
        .iter()
        .map(|i| axiom(i, "tested", vec![]))
        .collect();
    for a in &mut head {
        a.definition_hash.push('*');
    }
    let changes = diff(&base, &head);

    let listed: Vec<&str> = changes.iter().map(|c| c.id.as_str()).collect();
    let unique: BTreeSet<&str> = listed.iter().copied().collect();
    prop_assert_eq!(unique.len(), listed.len(), "listed twice: {:?}", listed);

    let in_base: BTreeSet<&String> = base_ids.iter().collect();
    let in_head: BTreeSet<&String> = head_ids.iter().collect();
    let all: BTreeSet<&String> = in_base.union(&in_head).copied().collect();
    prop_assert_eq!(unique.len(), all.len());
    for c in &changes {
        let expected = match (in_base.contains(&c.id), in_head.contains(&c.id)) {
            (true, true) => Change::Changed,
            (true, false) => Change::Removed,
            (false, true) => Change::Added,
            (false, false) => unreachable!("{} came from neither run", c.id),
        };
        prop_assert_eq!(c.change, expected, "{}", c.id);
    }
}

#[axiomata::example(DIFF_1)]
fn axioms_are_compared_by_id_not_position() {
    let base = vec![
        axiom("A-1", "tested", vec![]),
        axiom("A-2", "failing", vec![]),
    ];
    let head = vec![
        axiom("A-2", "failing", vec![]),
        axiom("A-1", "tested", vec![]),
    ];
    assert!(diff(&base, &head).is_empty());
}

/// One thing that can differ between two runs of an axiom, and whether DIFF-2 counts it.
#[derive(Debug, Clone, Copy)]
enum Edit {
    DefinitionHash,
    State,
    Status,
    Tier,
    CheckAdded,
    CheckRemoved,
    CheckKind,
    CheckHash,
    CheckDeps,
    CheckStatus,
    File,
    Line,
    Why,
    CheckMessage,
    CheckFile,
    CheckLine,
    CheckOrder,
}

impl Edit {
    const ALL: [Edit; 17] = [
        Edit::DefinitionHash,
        Edit::State,
        Edit::Status,
        Edit::Tier,
        Edit::CheckAdded,
        Edit::CheckRemoved,
        Edit::CheckKind,
        Edit::CheckHash,
        Edit::CheckDeps,
        Edit::CheckStatus,
        Edit::File,
        Edit::Line,
        Edit::Why,
        Edit::CheckMessage,
        Edit::CheckFile,
        Edit::CheckLine,
        Edit::CheckOrder,
    ];

    /// Whether DIFF-2 names this difference, stated here apart from the diff.
    fn counts(self) -> bool {
        !matches!(
            self,
            Edit::File
                | Edit::Line
                | Edit::Why
                | Edit::CheckMessage
                | Edit::CheckFile
                | Edit::CheckLine
                | Edit::CheckOrder
        )
    }

    fn apply(self, a: &mut ManifestAxiom) {
        let first = &mut a.checks[0];
        match self {
            Edit::DefinitionHash => a.definition_hash.push('*'),
            Edit::State => a.def.state = "locked".into(),
            Edit::Status => a.status = "unchecked".into(),
            Edit::Tier => a.tier = Some("proven".into()),
            Edit::CheckAdded => a.checks.push(check("new", "passed")),
            Edit::CheckRemoved => {
                a.checks.remove(0);
            }
            Edit::CheckKind => first.kind = "property".into(),
            Edit::CheckHash => first.hash.push('*'),
            Edit::CheckDeps => first.deps.push('*'),
            Edit::CheckStatus => first.status = "failed".into(),
            Edit::File => a.def.file = "src/moved.rs".into(),
            Edit::Line => a.def.line += 10,
            Edit::Why => a.def.why = Some("reworded".into()),
            Edit::CheckMessage => first.message = Some("a different message".into()),
            Edit::CheckFile => first.file = "src/moved_checks.rs".into(),
            Edit::CheckLine => first.line += 10,
            Edit::CheckOrder => a.checks.reverse(),
        }
    }
}

/// Some of the edits, in a random order.
#[derive(Debug, Clone)]
struct Edits(Vec<Edit>);

impl Arbitrary for Edits {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        prop::sample::subsequence(Edit::ALL.to_vec(), 0..=Edit::ALL.len())
            .prop_shuffle()
            .prop_map(Edits)
            .boxed()
    }
}

#[axiomata::property(DIFF_2)]
fn changed_exactly_when_something_named_differs(edits: Edits) {
    let edits = edits.0;
    let base = axiom(
        "A-1",
        "tested",
        vec![check("one", "passed"), check("two", "passed")],
    );
    let mut head = base.clone();
    for e in &edits {
        if !head.checks.is_empty() {
            e.apply(&mut head);
        }
    }
    let applied = edits.iter().any(|e| e.counts());
    let changes = diff(std::slice::from_ref(&base), &[head]);
    prop_assert_eq!(!changes.is_empty(), applied, "edits {:?}", edits);
}

#[axiomata::example(DIFF_2)]
fn check_changes_say_what_happened() {
    let base = axiom(
        "A-1",
        "tested",
        vec![
            check("kept", "passed"),
            check("edited", "passed"),
            check("dropped", "passed"),
        ],
    );
    let mut head = base.clone();
    head.checks.retain(|c| c.check != "dropped");
    head.checks[1].hash.push('*');
    head.checks.push(check("fresh", "failed"));
    head.status = "failing".into();
    head.tier = None;

    let changes = diff(&[base], &[head]);
    let [c] = changes.as_slice() else {
        panic!("one change, got {changes:?}");
    };
    let checks: Vec<(&str, &str, bool)> = c
        .checks
        .iter()
        .map(|k| (k.path.as_str(), k.change.as_str(), k.code_changed))
        .collect();
    assert_eq!(
        checks,
        [
            ("p::checks::dropped", "removed", true),
            ("p::checks::edited", "changed", true),
            ("p::checks::fresh", "added", true),
        ]
    );
    assert!(c.regressed);
    assert!(!c.definition_changed);
}

const STATUSES: [Status; 7] = [
    Status::Failing,
    Status::Unverified,
    Status::Unchecked,
    Status::Tested,
    Status::Assumed,
    Status::Proven,
    Status::Retired,
];

fn name(s: Status) -> &'static str {
    match s {
        Status::Proven => "proven",
        Status::Tested => "tested",
        Status::Failing => "failing",
        Status::Assumed => "assumed",
        Status::Unchecked => "unchecked",
        Status::Unverified => "unverified",
        Status::Retired => "retired",
    }
}

#[axiomata::example(DIFF_3)]
fn regressions_follow_the_ranking() {
    /// DIFF-3's ranking, written out here apart from the diff.
    fn rank(s: Status) -> Option<u8> {
        match s {
            Status::Failing => Some(0),
            Status::Unverified => Some(1),
            Status::Unchecked => Some(2),
            Status::Tested | Status::Assumed => Some(3),
            Status::Proven => Some(4),
            Status::Retired => None,
        }
    }
    for b in STATUSES {
        for h in STATUSES {
            let changes = diff(
                &[axiom("A-1", name(b), vec![])],
                &[axiom("A-1", name(h), vec![])],
            );
            let regressed = changes.first().is_some_and(|c| c.regressed);
            let expected = matches!((rank(b), rank(h)), (Some(x), Some(y)) if y < x);
            assert_eq!(regressed, expected, "{} -> {}", name(b), name(h));
            if h == Status::Failing && b != Status::Failing && b != Status::Retired {
                assert!(regressed, "{} -> failing", name(b));
            }
        }
    }
}

#[axiomata::example(DIFF_3)]
fn added_and_removed_axioms_never_regress() {
    let changes = diff(
        &[axiom("A-1", "proven", vec![])],
        &[axiom("A-2", "failing", vec![])],
    );
    assert_eq!(changes.len(), 2);
    assert!(changes.iter().all(|c| !c.regressed));
}

#[axiomata::example(DIFF_2)]
fn a_manifest_of_another_version_is_refused() {
    let err = parse_manifest(r#"{"version": 1, "passed": true, "axioms": []}"#).unwrap_err();
    assert!(err.contains("version 1"), "{err}");
    assert!(parse_manifest(r#"{"version": 2, "passed": true, "axioms": []}"#).is_ok());
}
