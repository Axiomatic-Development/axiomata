use crate::CORE_16;
use crate::model::{AxiomDef, CheckRecord, Run, evaluate};
use crate::run::specs_not_checked;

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

fn check(axiom: &str, name: &str, kind: &str, status: &str) -> CheckRecord {
    CheckRecord {
        axiom: axiom.into(),
        check: name.into(),
        module: "a".into(),
        kind: kind.into(),
        status: status.into(),
        message: None,
        file: "src/lib.rs".into(),
        line: 1,
        hash: "h".into(),
        deps: String::new(),
    }
}

#[axiomata::example(CORE_16)]
fn only_unchecked_specs_of_live_axioms_count() {
    let run = Run {
        axioms: vec![
            axiom("A-1", "locked"),
            axiom("A-2", "accepted"),
            axiom("A-3", "retired"),
            axiom("A-4", "locked"),
        ],
        checks: vec![
            check("A-1", "spec_unchecked", "verus", "not_run"),
            check("A-1", "test_passed", "example", "passed"),
            check("A-2", "spec_passed", "verus", "passed"),
            check("A-2", "spec_failed", "verus", "failed"),
            check("A-3", "retired_spec", "verus", "not_run"),
            check("A-4", "trusted", "trust", "trusted"),
        ],
        problems: vec![],
    };
    let (reports, _) = evaluate(&run);
    let found: Vec<String> = specs_not_checked(&reports)
        .iter()
        .map(|c| format!("{}:{}", c.axiom, c.check))
        .collect();
    assert_eq!(found, ["A-1:spec_unchecked"]);

    let all_checked = Run {
        checks: vec![check("A-1", "spec_passed", "verus", "passed")],
        ..run
    };
    let (reports, _) = evaluate(&all_checked);
    assert!(specs_not_checked(&reports).is_empty());
}
