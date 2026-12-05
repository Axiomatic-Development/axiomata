//! Worked example for axiomata: a double-entry ledger defined by its axioms.
//!
//! - `axioms.rs`: what must be true, each invariant naming the Verus specs that state it
//! - `ledger.rs`: the implementation, with those specs and the proofs Verus checks

pub mod axioms;
pub mod ledger;
