use crate::CORE_12;
use crate::lock::{self, Lockfile, Verdict};
use crate::model::{AxiomDef, CheckRecord, Run, evaluate};
use axiomata::proptest::prelude::*;

/// A run with one locked axiom and one passing check whose dependency hashes are `deps`.
fn locked_run(deps: &str) -> Run {
    Run {
        axioms: vec![AxiomDef {
            id: "A-1".into(),
            kind: "invariant".into(),
            state: "locked".into(),
            origin: "human".into(),
            statement: "A-1 statement".into(),
            formal: None,
            why: None,
            depends: vec![],
            proven_by: vec![],
            trusts: vec![],
            file: "src/lib.rs".into(),
            line: 1,
            module: "a".into(),
            package: "a".into(),
        }],
        checks: vec![CheckRecord {
            axiom: "A-1".into(),
            check: "c".into(),
            module: "a::checks".into(),
            kind: "example".into(),
            status: "passed".into(),
            message: None,
            file: "src/checks.rs".into(),
            line: 1,
            hash: "0123456789abcdef".into(),
            deps: deps.into(),
        }],
        problems: vec![],
    }
}

/// The lock a person approves for `run`, written and read back.
fn approved(run: &Run) -> Lockfile {
    let built = lock::build(&evaluate(run).0).expect("locks");
    toml::from_str(&lock::to_toml(&built)).expect("reads back")
}

fn verdict(lock: &Lockfile, run: &Run) -> Verdict {
    lock::verify(lock, &evaluate(run).0)
}

#[axiomata::property(CORE_12)]
fn changing_test_code_in_another_file_is_its_own_violation(own: u64, other: u64, changed: u64) {
    prop_assume!(other != changed);
    let lock = approved(&locked_run(&format!("{own:016x}:{other:016x}")));

    let same = verdict(&lock, &locked_run(&format!("{own:016x}:{other:016x}")));
    prop_assert!(same.violations.is_empty(), "{:?}", same.violations);

    let v = verdict(&lock, &locked_run(&format!("{own:016x}:{changed:016x}")));
    prop_assert!(
        v.violations
            .iter()
            .any(|m| m.contains("reaches in another file changed")),
        "{:?}",
        v.violations
    );
    prop_assert!(
        !v.violations
            .iter()
            .any(|m| m.contains("in its file changed")),
        "{:?}",
        v.violations
    );
}

#[axiomata::example(CORE_12)]
fn locks_from_before_other_files_were_covered_verify_with_a_note() {
    let mut lock = approved(&locked_run("aaaa:bbbb"));
    for locked in lock.axioms.values_mut() {
        for value in locked.checks.values_mut() {
            *value = value.rsplit_once(':').expect("three parts").0.to_string();
        }
    }
    let v = verdict(&lock, &locked_run("aaaa:bbbb"));
    assert!(v.violations.is_empty(), "{:?}", v.violations);
    assert!(
        v.notes
            .iter()
            .any(|n| n.contains("test code in other files")),
        "{:?}",
        v.notes
    );

    let own_changed = verdict(&lock, &locked_run("cccc:bbbb"));
    assert!(
        own_changed
            .violations
            .iter()
            .any(|m| m.contains("in its file changed")),
        "{:?}",
        own_changed.violations
    );
}
