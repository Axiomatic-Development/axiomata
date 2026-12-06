//! Whether a run of `axiomata check` passes (CORE-16).

use crate::model::{AxiomReport, CheckRecord, Status};
use vstd::prelude::*;

verus! {

/// What a run's outcome depends on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunFacts {
    /// Some axiom is failing.
    pub failing: bool,
    /// Some problem is fatal, such as a duplicate axiom ID.
    pub fatal: bool,
    /// Some locked axiom changed without approval.
    pub violations: bool,
    /// Some spec of an axiom that isn't retired was not checked by its verifier.
    pub specs_not_checked: bool,
}

/// Whether a run passes (CORE-16): no axiom is failing, no problem is fatal and no locked axiom
/// changed without approval; and, when the verifier is required, every spec was checked.
pub open spec fn passes(facts: RunFacts, require_verifier: bool) -> bool {
    !facts.failing && !facts.fatal && !facts.violations && !(require_verifier
        && facts.specs_not_checked)
}

/// Whether a run passes, by [`passes`] (CORE-16). Without `require_verifier`, specs that
/// weren't checked never decide it.
pub fn run_passes(facts: RunFacts, require_verifier: bool) -> (r: bool)
    ensures
        r == passes(facts, require_verifier),
        !require_verifier ==> r == (!facts.failing && !facts.fatal && !facts.violations),
        require_verifier && facts.specs_not_checked ==> !r,
{
    !(facts.failing || facts.fatal || facts.violations || (require_verifier
        && facts.specs_not_checked))
}

}

/// The Verus checks the verifier didn't run, of axioms that aren't retired (CORE-16).
pub fn specs_not_checked(reports: &[AxiomReport]) -> Vec<&CheckRecord> {
    reports
        .iter()
        .filter(|r| r.status != Status::Retired)
        .flat_map(|r| r.checks.iter())
        .filter(|c| c.kind == "verus" && c.status == "not_run")
        .collect()
}
