use crate::lock::{self, LockedAxiom, Lockfile};
use crate::model::{AxiomDef, CheckRecord, Run, evaluate};
use crate::state::{Command, transition};
use crate::{CORE_14, CORE_15};
use std::collections::BTreeSet;

#[axiomata::example(CORE_14)]
fn each_command_moves_exactly_the_states_it_should() {
    let states = ["proposed", "accepted", "locked", "retired"];
    let expected = |command: Command, from: &str| -> Option<&str> {
        match command {
            Command::Accept => ["proposed", "accepted"]
                .contains(&from)
                .then_some("accepted"),
            Command::Lock => (from != "retired").then_some("locked"),
            Command::Retire => Some("retired"),
        }
    };
    for command in [Command::Accept, Command::Lock, Command::Retire] {
        for from in states {
            assert_eq!(
                transition(command, from).ok(),
                expected(command, from),
                "{} from {from}",
                command.name()
            );
        }
        assert!(transition(command, "unknown").is_err());
    }
}

fn axiom(id: &str, state: &str) -> AxiomDef {
    AxiomDef {
        id: id.into(),
        kind: "invariant".into(),
        state: state.into(),
        origin: "human".into(),
        statement: format!("{id} statement"),
        formal: None,
        why: None,
        depends: vec![],
        proven_by: vec![],
        trusts: vec![],
        file: "src/lib.rs".into(),
        line: 1,
        module: "a".into(),
        package: "a".into(),
    }
}

fn check(axiom: &str, hash: &str, status: &str) -> CheckRecord {
    CheckRecord {
        axiom: axiom.into(),
        check: "c".into(),
        module: format!("a::{}", axiom.to_lowercase().replace('-', "_")),
        kind: "example".into(),
        status: status.into(),
        message: None,
        file: "src/checks.rs".into(),
        line: 1,
        hash: hash.into(),
        deps: "00:00".into(),
    }
}

fn run(axioms: &[(&str, &str)], checks: &[(&str, &str, &str)]) -> Run {
    Run {
        axioms: axioms.iter().map(|(id, s)| axiom(id, s)).collect(),
        checks: checks.iter().map(|(a, h, s)| check(a, h, s)).collect(),
        problems: vec![],
    }
}

fn ids(list: &[&str]) -> BTreeSet<String> {
    list.iter().map(|s| s.to_string()).collect()
}

#[axiomata::example(CORE_15)]
fn locking_named_axioms_leaves_the_others_entries_alone() {
    let before = run(
        &[("A-1", "locked"), ("B-1", "locked")],
        &[("A-1", "aa", "passed"), ("B-1", "bb", "passed")],
    );
    let mut existing = lock::build(&evaluate(&before).0).unwrap();
    let gone = LockedAxiom {
        definition: "removed".into(),
        checks: Default::default(),
    };
    existing.axioms.insert("C-1".into(), gone.clone());

    let after = run(
        &[("A-1", "locked"), ("B-1", "locked"), ("D-1", "proposed")],
        &[("A-1", "a2", "passed"), ("B-1", "b2", "passed")],
    );
    let reports = evaluate(&after).0;
    let updated = lock::update(&existing, &reports, &ids(&["A-1"])).unwrap();

    assert_eq!(updated.axioms["B-1"], existing.axioms["B-1"]);
    assert_eq!(updated.axioms["C-1"], gone);
    assert!(!updated.axioms.contains_key("D-1"));
    let fresh: Lockfile = lock::build(&reports).unwrap();
    assert_eq!(updated.axioms["A-1"], fresh.axioms["A-1"]);

    let violations = lock::verify(&updated, &reports).violations;
    assert!(violations.iter().all(|v| !v.starts_with("A-1")));
    assert!(violations.iter().any(|v| v.starts_with("B-1")));
}

#[axiomata::example(CORE_15)]
fn locking_refuses_missing_unlocked_or_failing_axioms() {
    let r = run(
        &[("A-1", "locked"), ("B-1", "accepted")],
        &[("A-1", "aa", "failed")],
    );
    let reports = evaluate(&r).0;
    let existing = Lockfile::default();
    for named in [["A-1"], ["B-1"], ["Z-9"]] {
        assert!(lock::update(&existing, &reports, &ids(&named)).is_err());
    }
}
