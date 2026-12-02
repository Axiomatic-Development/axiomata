//! Axiomata: axiom-driven development.
//!
//! A project states what must be true as **axioms**, written in code:
//!
//! - **assumptions**: what we take as given about the world or the stack;
//! - **invariants**: what the system must guarantee.
//!
//! Checks are tagged with the axioms they support. The tag is a real path to
//! the axiom's constant, so a check that names a missing axiom does not compile.
//! The *tier* of an axiom (example, property, proof) is never declared: it is
//! derived from the strongest kind of check that passes.
//!
//! ```ignore
//! axiomata::axioms! {
//!     /// Every transaction balances: total debits equal total credits.
//!     LEDGER_1: invariant {
//!         state: locked,
//!         formal: "∀ t : Σ debits(t) = Σ credits(t)",
//!     }
//! }
//!
//! #[axiomata::property(LEDGER_1)]
//! fn transactions_balance(entries: Vec<Entry>) {
//!     if let Ok(t) = Transaction::new(entries) {
//!         prop_assert_eq!(t.debits(), t.credits());
//!     }
//! }
//! ```
//!
//! Run `axiomata check` to execute every check and see the status of every axiom.

pub use axiomata_macros::{axioms, example, proof, property};
pub use proptest;

/// What kind of statement an axiom is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Taken as given (about the world, the stack, the environment). Checks are optional.
    Assumption,
    /// Must be guaranteed by the system. Needs checks to count as holding.
    Invariant,
}

/// Where an axiom is in its lifecycle. Set by people, unlike status, which is computed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum State {
    /// Suggested, not yet agreed.
    Proposed,
    /// Agreed, may still change.
    Accepted,
    /// Agreed and frozen: changes need approval through `axiomata lock`.
    Locked,
    /// No longer applies. Kept so its ID is never reused.
    Retired,
}

/// Who wrote an axiom.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    Human,
    /// Proposed by an agent; a person should review it.
    Agent,
}

/// The kind of evidence a check provides. Ordered from weakest to strongest.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tier {
    /// A concrete case.
    Example,
    /// A property checked over many generated inputs.
    Property,
    /// A machine-checked proof (Kani) over all inputs within its bounds.
    Proof,
}

/// An axiom, as declared with [`axioms!`].
#[derive(Debug)]
pub struct Axiom {
    pub id: &'static str,
    pub kind: Kind,
    pub state: State,
    pub origin: Origin,
    /// The prose statement, taken from the doc comment.
    pub statement: &'static str,
    /// An optional formal statement, for display and precision. Not executed.
    pub formal: Option<&'static str>,
    /// Why the axiom exists.
    pub why: Option<&'static str>,
    pub depends: &'static [&'static Axiom],
    pub file: &'static str,
    pub line: u32,
}

#[doc(hidden)]
pub mod __rt {
    //! Runtime support for the macros. Not a stable API.

    use super::{Axiom, Kind, Origin, State, Tier};
    use serde_json::{Value, json};
    use std::panic::{self, AssertUnwindSafe};
    use std::path::PathBuf;

    pub use proptest;

    /// Metadata about one check, filled in by the check macros.
    pub struct CheckMeta {
        pub name: &'static str,
        pub module: &'static str,
        pub tier: Tier,
        pub file: &'static str,
        pub line: u32,
        /// Hash of the check's source tokens, so locked checks can't change silently.
        pub hash: &'static str,
    }

    /// Results are written only when the `axiomata` command runs the tests.
    fn out_dir() -> Option<PathBuf> {
        std::env::var_os("AXIOMATA_OUT").map(PathBuf::from)
    }

    fn file_safe(s: &str) -> String {
        s.chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '-' {
                    c
                } else {
                    '_'
                }
            })
            .collect()
    }

    fn write(name: String, value: Value) {
        let Some(dir) = out_dir() else { return };
        let _ = std::fs::create_dir_all(&dir);
        let path = dir.join(format!("{}.json", file_safe(&name)));
        if let Err(e) = std::fs::write(&path, value.to_string()) {
            eprintln!("axiomata: could not write {}: {e}", path.display());
        }
    }

    fn kind(k: Kind) -> &'static str {
        match k {
            Kind::Assumption => "assumption",
            Kind::Invariant => "invariant",
        }
    }

    fn state(s: State) -> &'static str {
        match s {
            State::Proposed => "proposed",
            State::Accepted => "accepted",
            State::Locked => "locked",
            State::Retired => "retired",
        }
    }

    fn origin(o: Origin) -> &'static str {
        match o {
            Origin::Human => "human",
            Origin::Agent => "agent",
        }
    }

    fn tier(t: Tier) -> &'static str {
        match t {
            Tier::Example => "example",
            Tier::Property => "property",
            Tier::Proof => "proof",
        }
    }

    /// Called by the test that each `axioms!` block generates: records the block's axioms.
    pub fn register(axioms: &[&Axiom], module: &str) {
        let list: Vec<Value> = axioms
            .iter()
            .map(|a| {
                json!({
                    "id": a.id,
                    "kind": kind(a.kind),
                    "state": state(a.state),
                    "origin": origin(a.origin),
                    "statement": a.statement,
                    "formal": a.formal,
                    "why": a.why,
                    "depends": a.depends.iter().map(|d| d.id).collect::<Vec<_>>(),
                    "file": a.file,
                    "line": a.line,
                })
            })
            .collect();
        let first = axioms.first().map(|a| a.id).unwrap_or("empty");
        write(
            format!("registry__{module}__{first}"),
            json!({ "module": module, "axioms": list }),
        );
    }

    fn record(axioms: &[&Axiom], meta: &CheckMeta, status: &str, message: Option<String>) {
        for a in axioms {
            write(
                format!("check__{}__{}__{}", a.id, meta.module, meta.name),
                json!({
                    "axiom": a.id,
                    "check": meta.name,
                    "module": meta.module,
                    "tier": tier(meta.tier),
                    "status": status,
                    "message": message,
                    "file": meta.file,
                    "line": meta.line,
                    "hash": meta.hash,
                }),
            );
        }
    }

    /// Runs a check, records whether it passed, and re-raises any failure so the
    /// test still fails under plain `cargo test`.
    pub fn run_check(axioms: &[&Axiom], meta: CheckMeta, f: impl FnOnce()) {
        match panic::catch_unwind(AssertUnwindSafe(f)) {
            Ok(()) => record(axioms, &meta, "passed", None),
            Err(payload) => {
                let message = payload
                    .downcast_ref::<&str>()
                    .map(|s| s.to_string())
                    .or_else(|| payload.downcast_ref::<String>().cloned())
                    .unwrap_or_else(|| "check panicked".to_string());
                record(axioms, &meta, "failed", Some(message));
                panic::resume_unwind(payload);
            }
        }
    }

    /// Records that a proof exists. Proofs run under Kani, not `cargo test`, so the
    /// `axiomata` command fills in their result.
    pub fn declare_proof(axioms: &[&Axiom], meta: CheckMeta) {
        record(axioms, &meta, "not_run", None);
    }
}
