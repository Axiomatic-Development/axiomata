use crate::EDIT_1;
use crate::state_edit::{set_state, state_of};

/// Two axioms, one with a `state` field and one without, with a `why` string that looks like a
/// state field, non-ASCII text, and an `id` that overrides the name.
const SRC: &str = r#"//! Axioms – with “non-ASCII” text.

axiomata::axioms! {
    /// One.
    pub A_1: invariant {
        why: "state: proposed, in a string",
        formal: "∀ x : x ≤ x",
    }

    /// Two.
    pub B_1: assumption {
        id: "OTHER-2",
        state: accepted,
        origin: agent,
    }
}
"#;

#[axiomata::example(EDIT_1)]
fn only_the_state_changes() {
    let added = set_state(SRC, "A-1", "accepted").unwrap();
    assert_eq!(
        added,
        SRC.replace(
            "    pub A_1: invariant {\n        why:",
            "    pub A_1: invariant {\n        state: accepted,\n        why:"
        )
    );
    assert_eq!(state_of(&added, "A-1").unwrap(), "accepted");

    let replaced = set_state(SRC, "OTHER-2", "locked").unwrap();
    assert_eq!(replaced, SRC.replace("state: accepted,", "state: locked,"));
    assert_eq!(state_of(SRC, "A-1").unwrap(), "proposed");
    assert_eq!(state_of(SRC, "OTHER-2").unwrap(), "accepted");
}

#[axiomata::example(EDIT_1)]
fn an_id_declared_other_than_once_changes_nothing() {
    for id in ["B-1", "Z-9"] {
        assert!(set_state(SRC, id, "locked").is_err(), "{id}");
    }
    let twice = format!("{SRC}\naxiomata::axioms! {{ pub A_1: invariant {{}} }}\n");
    assert!(set_state(&twice, "A-1", "locked").is_err());
}
