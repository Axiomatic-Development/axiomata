use crate::kani;
use crate::lock::{self, Lockfile};
use crate::model::{
    AxiomDef, AxiomReport, CheckRecord, Run, Status, definition_hash, evaluate, is_fatal,
};
use crate::workspace::{MetaPackage, MetaTarget, Metadata, scope_from};
use crate::{
    CORE_1, CORE_2, CORE_3, CORE_4, CORE_5, CORE_6, CORE_7, CORE_8, CORE_9, CORE_10, CORE_11,
};
use axiomata::proptest::prelude::*;
use axiomata::proptest::sample::Index;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const TIERS: [&str; 3] = ["example", "property", "proof"];
const STATUSES: [&str; 3] = ["passed", "failed", "not_run"];

fn def(id: &str, kind: &str, depends: &[String]) -> AxiomDef {
    AxiomDef {
        id: id.into(),
        kind: kind.into(),
        state: "accepted".into(),
        origin: "human".into(),
        statement: format!("{id} statement"),
        formal: None,
        why: None,
        depends: depends.to_vec(),
        file: "f.rs".into(),
        line: 1,
        module: "m".into(),
        package: "p".into(),
    }
}

fn check(axiom: &str, name: &str, tier: &str, status: &str) -> CheckRecord {
    CheckRecord {
        axiom: axiom.into(),
        check: name.into(),
        module: "m::checks".into(),
        tier: tier.into(),
        status: status.into(),
        message: None,
        file: "f.rs".into(),
        line: 1,
        hash: format!("h-{name}"),
        deps: String::new(),
    }
}

fn find<'a>(reports: &'a [AxiomReport], id: &str) -> &'a AxiomReport {
    reports.iter().find(|r| r.def.id == id).unwrap()
}

/// Checks with any mix of tiers and outcomes, for axiom `A-1`.
#[derive(Debug, Clone)]
struct Checks(Vec<CheckRecord>);

impl Arbitrary for Checks {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        prop::collection::vec((0..3usize, 0..3usize), 0..6)
            .prop_map(|v| {
                Checks(
                    v.into_iter()
                        .enumerate()
                        .map(|(i, (t, s))| check("A-1", &format!("c{i}"), TIERS[t], STATUSES[s]))
                        .collect(),
                )
            })
            .boxed()
    }
}

fn single(kind: &str, checks: &Checks) -> AxiomReport {
    let run = Run {
        axioms: vec![def("A-1", kind, &[])],
        checks: checks.0.clone(),
        problems: vec![],
    };
    evaluate(&run).0.remove(0)
}

#[axiomata::property(CORE_1)]
fn tier_is_strongest_passing_check(checks: Checks, assumption: bool) {
    let report = single(
        if assumption {
            "assumption"
        } else {
            "invariant"
        },
        &checks,
    );
    let expected = checks
        .0
        .iter()
        .filter(|c| c.status == "passed")
        .map(|c| TIERS.iter().position(|t| *t == c.tier).unwrap())
        .max()
        .map(|i| TIERS[i].to_string());
    prop_assert_eq!(report.tier, expected);
}

#[axiomata::property(CORE_2)]
fn failing_exactly_when_a_check_failed(checks: Checks, assumption: bool) {
    let report = single(
        if assumption {
            "assumption"
        } else {
            "invariant"
        },
        &checks,
    );
    let any_failed = checks.0.iter().any(|c| c.status == "failed");
    prop_assert_eq!(report.status == Status::Failing, any_failed);
}

#[axiomata::example(CORE_3)]
fn every_axiom_gets_the_right_status() {
    let cases = [
        ("assumption", vec![], Status::Assumed),
        ("assumption", vec![("example", "passed")], Status::Assumed),
        ("invariant", vec![], Status::Unverified),
        ("invariant", vec![("proof", "not_run")], Status::Unchecked),
        (
            "invariant",
            vec![("proof", "not_run"), ("example", "passed")],
            Status::Holds,
        ),
    ];
    for (kind, checks, expected) in cases {
        let checks = Checks(
            checks
                .iter()
                .enumerate()
                .map(|(i, (t, s))| check("A-1", &format!("c{i}"), t, s))
                .collect(),
        );
        assert_eq!(single(kind, &checks).status, expected, "{kind} {checks:?}");
    }

    let mut retired = def("A-1", "invariant", &[]);
    retired.state = "retired".into();
    let run = Run {
        axioms: vec![retired],
        checks: vec![check("A-1", "c", "example", "failed")],
        problems: vec![],
    };
    assert_eq!(evaluate(&run).0[0].status, Status::Retired);
}

/// A random acyclic dependency graph: axiom `i` may depend only on axioms before it.
#[derive(Debug, Clone)]
struct Graph {
    depends: Vec<Vec<usize>>,
    failing: Vec<bool>,
}

impl Arbitrary for Graph {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        (1..9usize)
            .prop_flat_map(|n| {
                (
                    prop::collection::vec(prop::collection::vec(any::<Index>(), 0..3), n),
                    prop::collection::vec(any::<bool>(), n),
                )
            })
            .prop_map(|(raw, failing)| Graph {
                depends: raw
                    .iter()
                    .enumerate()
                    .map(|(i, picks)| {
                        let set: BTreeSet<usize> = if i == 0 {
                            BTreeSet::new()
                        } else {
                            picks.iter().map(|p| p.index(i)).collect()
                        };
                        set.into_iter().collect()
                    })
                    .collect(),
                failing,
            })
            .boxed()
    }
}

fn id(i: usize) -> String {
    format!("N-{i}")
}

#[axiomata::property(CORE_4)]
fn at_risk_is_exactly_failing_reachable_dependencies(graph: Graph) {
    let n = graph.depends.len();
    let run = Run {
        axioms: (0..n)
            .map(|i| {
                let deps: Vec<String> = graph.depends[i].iter().map(|&d| id(d)).collect();
                def(&id(i), "invariant", &deps)
            })
            .collect(),
        checks: (0..n)
            .map(|i| {
                let status = if graph.failing[i] { "failed" } else { "passed" };
                check(&id(i), "c", "example", status)
            })
            .collect(),
        problems: vec![],
    };
    let (reports, _) = evaluate(&run);

    let mut reach = vec![vec![false; n]; n];
    for (i, deps) in graph.depends.iter().enumerate() {
        for &d in deps {
            reach[i][d] = true;
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if reach[i][k] && reach[k][j] {
                    reach[i][j] = true;
                }
            }
        }
    }
    for (i, row) in reach.iter().enumerate() {
        let expected: BTreeSet<String> = (0..n)
            .filter(|&j| row[j] && graph.failing[j])
            .map(id)
            .collect();
        let actual: BTreeSet<String> = find(&reports, &id(i))
            .at_risk_from
            .iter()
            .cloned()
            .collect();
        prop_assert_eq!(actual, expected, "axiom {}", id(i));
    }
}

/// Up to five axioms, each locked or not, with random checks.
#[derive(Debug, Clone)]
struct Scenario(Run);

impl Arbitrary for Scenario {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        prop::collection::vec((any::<bool>(), any::<Checks>()), 1..6)
            .prop_map(|axioms| {
                let mut run = Run::default();
                for (i, (locked, checks)) in axioms.into_iter().enumerate() {
                    let id = format!("A-{i}");
                    let mut d = def(&id, "invariant", &[]);
                    if locked {
                        d.state = "locked".into();
                    }
                    run.axioms.push(d);
                    run.checks.extend(checks.0.into_iter().map(|mut c| {
                        c.axiom = id.clone();
                        c
                    }));
                }
                Scenario(run)
            })
            .boxed()
    }
}

fn written_and_read(lock: &Lockfile) -> Lockfile {
    toml::from_str(&lock::to_toml(lock)).expect("lockfile parses")
}

#[axiomata::property(CORE_5)]
fn a_fresh_lock_verifies(scenario: Scenario) {
    let (reports, _) = evaluate(&scenario.0);
    let built = lock::build(&reports);
    prop_assume!(built.is_ok());
    let lock = written_and_read(&built.unwrap());
    prop_assert!(lock::verify(&lock, &reports).violations.is_empty());
}

#[axiomata::property(CORE_6)]
fn any_change_to_a_locked_axiom_is_a_violation(scenario: Scenario, target: Index, change: Index) {
    let mut run = scenario.0;
    for c in run.checks.iter_mut().filter(|c| c.status == "failed") {
        c.status = "passed".into();
    }
    let locked: Vec<String> = run
        .axioms
        .iter()
        .filter(|a| a.state == "locked")
        .map(|a| a.id.clone())
        .collect();
    prop_assume!(!locked.is_empty());
    let lock = written_and_read(&lock::build(&evaluate(&run).0).unwrap());

    let id = target.get(&locked).clone();
    let has_checks = run.checks.iter().any(|c| c.axiom == id);
    let axiom = run.axioms.iter_mut().position(|a| a.id == id).unwrap();
    match change.index(if has_checks { 5 } else { 3 }) {
        0 => run.axioms[axiom].statement.push_str(" (weakened)"),
        1 => run.axioms[axiom].state = "accepted".into(),
        2 => {
            run.axioms.remove(axiom);
            run.checks.retain(|c| c.axiom != id);
        }
        3 => {
            let c = run.checks.iter_mut().find(|c| c.axiom == id).unwrap();
            c.hash.push_str("-edited");
        }
        _ => {
            let at = run.checks.iter().position(|c| c.axiom == id).unwrap();
            run.checks.remove(at);
        }
    }
    prop_assert!(!lock::verify(&lock, &evaluate(&run).0).violations.is_empty());
}

#[axiomata::example(CORE_6)]
fn adding_a_check_to_a_locked_axiom_is_not_a_violation() {
    let mut a = def("A-1", "invariant", &[]);
    a.state = "locked".into();
    let mut run = Run {
        axioms: vec![a],
        checks: vec![check("A-1", "c", "example", "passed")],
        problems: vec![],
    };
    let lock = lock::build(&evaluate(&run).0).unwrap();
    run.checks.push(check("A-1", "d", "property", "passed"));
    let verdict = lock::verify(&lock, &evaluate(&run).0);
    assert!(verdict.violations.is_empty());
    assert_eq!(verdict.notes.len(), 1);
}

#[axiomata::property(CORE_7)]
fn definition_hash_tracks_exactly_the_claim(why: String, text: String, reorder: bool) {
    let deps = vec!["X-1".to_string(), "X-2".to_string()];
    let base = def("A-1", "invariant", &deps);
    let hash = definition_hash(&base);

    let mut same = base.clone();
    same.why = Some(why);
    same.file = "elsewhere.rs".into();
    same.line = 99;
    same.origin = "agent".into();
    if reorder {
        same.depends.reverse();
    }
    prop_assert_eq!(definition_hash(&same), hash.clone());

    let changes: [fn(&mut AxiomDef, &str); 4] = [
        |d, t| d.statement = format!("{} {t}", d.statement),
        |d, t| d.formal = Some(format!("∀ {t}")),
        |d, _| d.kind = "assumption".into(),
        |d, t| d.depends.push(format!("Y-{t}")),
    ];
    for change in changes {
        let mut different = base.clone();
        change(&mut different, &text);
        prop_assert_ne!(definition_hash(&different), hash.clone());
    }
}

#[axiomata::example(CORE_8)]
fn kani_results_go_to_the_matching_proof_only() {
    let output = "\
Checking harness proofs::balances...
VERIFICATION:- SUCCESSFUL
Checking harness proofs::overflows...
some trace
VERIFICATION:- FAILED
Complete - 1 successfully verified harnesses, 1 failures, 2 total.";
    let results = kani::parse(output);
    assert_eq!(
        results,
        [
            ("proofs::balances".to_string(), true),
            ("proofs::overflows".to_string(), false)
        ]
    );

    let proof = |name: &str| CheckRecord {
        module: "ledger::proofs".into(),
        ..check("A-1", name, "proof", "not_run")
    };
    let mut checks = vec![
        proof("balances"),
        proof("overflows"),
        proof("unreported"),
        CheckRecord {
            module: "ledger::proofs".into(),
            ..check("A-1", "balances", "property", "not_run")
        },
        CheckRecord {
            module: "other::proofs".into(),
            ..check("A-1", "balances", "proof", "not_run")
        },
    ];
    kani::apply(&results, &mut checks);
    let statuses: Vec<&str> = checks.iter().map(|c| c.status.as_str()).collect();
    assert_eq!(
        statuses,
        ["passed", "failed", "not_run", "not_run", "passed"]
    );
}

fn metadata(root: &Path) -> Metadata {
    let package = |name: &str, dir: &str| MetaPackage {
        id: format!("{name}-id"),
        name: name.into(),
        manifest_path: root.join(dir).join("Cargo.toml"),
        targets: vec![MetaTarget {
            name: name.into(),
            kind: vec!["lib".into()],
        }],
    };
    Metadata {
        packages: vec![
            package("alpha", "crates/alpha"),
            package("beta", "crates/beta"),
        ],
        workspace_members: vec!["alpha-id".into(), "beta-id".into()],
        workspace_root: root.to_path_buf(),
    }
}

#[axiomata::example(CORE_9)]
fn scope_follows_where_it_is_run() {
    let root = PathBuf::from("/w");
    let names = |s: &crate::workspace::Scope| -> Vec<String> {
        s.packages.iter().map(|p| p.name.clone()).collect()
    };

    let s = scope_from(metadata(&root), &root.join("crates/beta/src"), &[], false).unwrap();
    assert!(!s.workspace);
    assert_eq!(names(&s), ["beta"]);
    assert_eq!(s.root, root.join("crates/beta"));

    let s = scope_from(metadata(&root), &root, &[], false).unwrap();
    assert!(s.workspace);
    assert_eq!(names(&s), ["alpha", "beta"]);
    assert_eq!(s.root, root);

    let s = scope_from(metadata(&root), &root, &["beta".into()], false).unwrap();
    assert_eq!(names(&s), ["beta"]);

    let s = scope_from(metadata(&root), &root.join("crates/alpha"), &[], true).unwrap();
    assert!(s.workspace);
    assert_eq!(names(&s), ["alpha", "beta"]);

    assert!(scope_from(metadata(&root), &root, &["gamma".into()], false).is_err());
}

#[axiomata::example(CORE_10)]
fn duplicate_ids_are_fatal_and_name_both_places() {
    let first = def("A-1", "invariant", &[]);
    let second = AxiomDef {
        file: "other.rs".into(),
        line: 7,
        ..def("A-1", "assumption", &[])
    };
    let run = Run {
        axioms: vec![first, second],
        checks: vec![],
        problems: vec![],
    };
    let (reports, problems) = evaluate(&run);
    assert_eq!(reports.len(), 1);
    let duplicate: Vec<&String> = problems.iter().filter(|p| is_fatal(p)).collect();
    assert_eq!(duplicate.len(), 1);
    assert!(duplicate[0].contains("f.rs:1") && duplicate[0].contains("other.rs:7"));
}

#[axiomata::property(CORE_11)]
fn changing_what_a_locked_check_uses_is_a_violation(scenario: Scenario, target: Index) {
    let mut run = scenario.0;
    for c in run.checks.iter_mut().filter(|c| c.status == "failed") {
        c.status = "passed".into();
    }
    let locked: Vec<String> = run
        .axioms
        .iter()
        .filter(|a| a.state == "locked")
        .map(|a| a.id.clone())
        .collect();
    let locked_checks: Vec<usize> = (0..run.checks.len())
        .filter(|&i| locked.contains(&run.checks[i].axiom))
        .collect();
    prop_assume!(!locked_checks.is_empty());
    let lock = written_and_read(&lock::build(&evaluate(&run).0).unwrap());

    let i = *target.get(&locked_checks);
    run.checks[i].deps.push_str("changed");
    let violations = lock::verify(&lock, &evaluate(&run).0).violations;
    prop_assert!(
        violations
            .iter()
            .any(|v| v.contains("uses in its file changed")),
        "{:?}",
        violations
    );
}

#[axiomata::example(CORE_11)]
fn locks_from_before_0_0_2_still_verify() {
    let mut a = def("A-1", "invariant", &[]);
    a.state = "locked".into();
    let run = Run {
        axioms: vec![a],
        checks: vec![CheckRecord {
            deps: "abc".into(),
            ..check("A-1", "c", "example", "passed")
        }],
        problems: vec![],
    };
    let reports = evaluate(&run).0;
    let mut lock = lock::build(&reports).unwrap();
    for locked in lock.axioms.values_mut() {
        for value in locked.checks.values_mut() {
            *value = value.split(':').next().unwrap().to_string();
        }
    }
    let verdict = lock::verify(&lock, &reports);
    assert!(verdict.violations.is_empty(), "{:?}", verdict.violations);
    assert!(verdict.notes.iter().any(|n| n.contains("before 0.0.2")));

    let changed = Run {
        checks: vec![CheckRecord {
            hash: "other".into(),
            ..run.checks[0].clone()
        }],
        ..run.clone()
    };
    assert!(
        !lock::verify(&lock, &evaluate(&changed).0)
            .violations
            .is_empty()
    );
}
