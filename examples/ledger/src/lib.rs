//! Worked example for axiomata: a double-entry ledger defined by its axioms.
//!
//! - `axioms.rs`: what must be true
//! - `ledger.rs`: the implementation
//! - `checks.rs`: example and property checks
//! - `proofs.rs`: Kani proofs

pub mod axioms;
pub mod ledger;

#[cfg(test)]
mod checks;

#[cfg(any(kani, test))]
mod proofs;
