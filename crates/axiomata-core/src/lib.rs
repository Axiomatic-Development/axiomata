//! The language-neutral core of Axiomata: the axiom model, how status and tier follow from
//! evidence, the lockfile that records a person's approval, and the guard's decisions about
//! what an agent may do. Nothing here knows about Cargo, Rust syntax or any verifier; language
//! adapters (such as `axiomata-rust`) turn a project into the records this crate judges.
//!
//! Its rules are stated as axioms below and checked with Axiomata itself.

pub mod diff;
pub mod guard;
pub mod lock;
pub mod model;
pub mod risk;
pub mod run;
pub mod state;

#[cfg(test)]
mod checks;
#[cfg(test)]
mod diff_checks;
#[cfg(test)]
mod guard_checks;
#[cfg(test)]
mod lock_checks;
#[cfg(test)]
mod run_checks;
#[cfg(test)]
mod state_checks;

axiomata::axioms! {
    /// Kani prints `Checking harness <path>...` before each harness, then
    /// `VERIFICATION:- SUCCESSFUL` or `VERIFICATION:- FAILED` for it, where `<path>` is the
    /// harness's module path without the crate name.
    pub KANI_1: assumption {
        state: retired,
        why: "Proof results were read from Kani's text output. Retired with Kani: Verus is the proof backend (VERUS-4).",
    }

    /// An axiom's tier is the strongest tier among its passing checks. Example and property
    /// checks give `tested`, Verus checks give `proven`, and `tested < proven`. Trust checks
    /// give none. With no passing check it has no tier.
    pub CORE_1: invariant {
        state: locked,
        proven_by: [crate::model::judge, crate::model::tier_of_kind],
        formal: "tier(a) = max { tier(kind(c)) | c ∈ checks(a), passed(c), kind(c) ≠ trust }",
        why: "Tiers are derived from evidence, never declared, so they can't overstate it. Only a verifier gives `proven`: tests try some inputs, Verus covers all of them.",
    }

    /// An axiom that isn't retired is failing exactly when at least one of its checks failed,
    /// whatever its other checks or its kind.
    pub CORE_2: invariant {
        state: locked,
        proven_by: [crate::model::judge],
        formal: "¬retired(a) ⇒ (status(a) = failing ⇔ ∃ c ∈ checks(a) : failed(c))",
        why: "One failing check is enough to doubt an axiom; passing checks can't outvote it.",
    }

    /// Without failing checks, an assumption is assumed, and an invariant is proven if its tier
    /// is `proven`, tested if its tier is `tested`, unchecked if it has checks but none ran, and
    /// unverified if it has none. A retired axiom is retired.
    pub CORE_3: invariant {
        state: locked,
        proven_by: [crate::model::judge],
        depends: [CORE_2],
        why: "Every axiom gets exactly one status, and the absence of evidence is visible.",
    }

    /// An axiom is at risk from exactly the failing axioms reachable through its dependencies.
    pub CORE_4: invariant {
        state: locked,
        proven_by: [crate::risk::at_risk],
        depends: [CORE_2],
        formal: "at_risk(a) = { b ∈ deps⁺(a) | status(b) = failing }",
        why: "A broken foundation should be visible on everything built on it.",
    }

    /// A fresh lock verifies: writing a lockfile for the current state, reading it back and
    /// verifying the same state finds no violations.
    pub CORE_5: invariant {
        state: locked,
        formal: "¬∃ locked failing ⇒ violations(verify(parse(write(build(R))), R)) = ∅",
        why: "Approving the current state must never itself look like an unapproved change.",
    }

    /// Any change to a locked axiom is a violation: changing its definition, changing or
    /// removing one of its checks, unlocking it, or removing it. Adding a check is not.
    pub CORE_6: invariant {
        state: locked,
        proven_by: [crate::lock::compare],
        depends: [CORE_7],
        why: "Locked axioms are the goalposts; nobody, agent or person, moves them without approval.",
    }

    /// A definition hash depends on the axiom's kind, statement, formal statement and set of
    /// dependencies, and on nothing else.
    pub CORE_7: invariant {
        state: locked,
        why: "Rewording the rationale is harmless; changing what is claimed is not.",
    }

    /// Kani's result for a harness is given to the proof check with that harness's path, and
    /// to no other check. Proofs Kani didn't report stay as they were.
    pub CORE_8: invariant {
        state: retired,
        why: "A proof result credited to the wrong check would be false evidence. Retired with Kani; VERUS-1 states how Verus results are credited.",
    }

    /// Axiom IDs are unique across the packages checked: a second axiom with the same ID is
    /// reported with both locations, and the run fails.
    pub CORE_10: invariant {
        state: locked,
        proven_by: [crate::model::first_seen],
        why: "An ID names one claim. Found by workspace mode's first run, when two packages both declared STACK-1.",
    }

    /// Changing anything in a locked check's own file that the check uses (a generator,
    /// constant, helper function or `impl`, directly or through other such items) is a lock
    /// violation, reported apart from a change to the check itself. Checks locked before 0.0.2
    /// still verify, with a note that their lock doesn't cover what they use yet.
    pub CORE_11: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::lock::compare],
        depends: [CORE_6],
        why: "Found while preparing 0.0.1: GUARD-5's list of install commands could shrink without tripping its lock, because only the check function was hashed.",
    }

    /// Changing test code in another file of its crate that a locked check reaches (as HASH-3
    /// defines it) is a lock violation, reported apart from changes in the check's own file.
    /// Checks locked before this coverage still verify, with a note that their lock doesn't
    /// cover other files yet.
    pub CORE_12: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::lock::compare],
        depends: [CORE_11],
        why: "Helpers and generators shared between check files could be weakened without tripping the lock, because CORE-11 only reads a check's own file.",
    }

    /// An axiom needs review exactly when an agent proposed it and it is still `proposed`.
    /// Once a person accepts, locks or retires it, it no longer does, though its origin stays
    /// `agent`.
    pub CORE_13: invariant {
        state: accepted,
        origin: agent,
        proven_by: [
            crate::state::review_pending,
            crate::state::lemma_reviewed_after_any_command,
        ],
        why: "`axiomata check` and `explain` flagged every agent-written axiom as needing review, including ones a person had already accepted or locked, so the flag no longer told anyone what was waiting on them.",
    }

    /// `axiomata accept` takes a proposed axiom to accepted, `axiomata lock <ID>` takes any
    /// axiom that isn't retired to locked, and `axiomata retire` takes any axiom to retired. An
    /// axiom already in the target state stays there. Nothing leaves `retired`, and accepting
    /// never unlocks a locked axiom.
    pub CORE_14: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::state::step],
        why: "States were changed by editing source by hand. Commands make the common moves one step, and leave the moves that loosen a commitment (unlocking, un-retiring) to a deliberate edit.",
    }

    /// `axiomata lock <ID>...` approves only the named axioms: their lockfile entries are
    /// written for their current state, and every other entry is kept as it was. It refuses,
    /// writing nothing, if a named axiom is missing, not locked or failing.
    pub CORE_15: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::lock::plan_update],
        depends: [CORE_5, CORE_6],
        why: "Locking one axiom must not quietly approve pending changes to others; each approval should cover what the person named.",
    }

    /// A run passes exactly when no axiom is failing, no problem is fatal and no locked axiom
    /// changed without approval. With `--require-verifier`, it also needs every spec of an
    /// axiom that isn't retired to have been checked: a spec the verifier didn't check fails
    /// the run, though its axiom stays `unchecked`, not `failing`.
    pub CORE_16: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::run::run_passes],
        depends: [CORE_2, CORE_6],
        formal: "passes(run) ⇔ ¬∃ failing ∧ ¬fatal ∧ violations = ∅ ∧ (require_verifier ⇒ ¬∃ spec not checked)",
        why: "Without Verus, every spec shows as `unchecked` and the run still passes, so a CI job whose Verus install broke, or a release built without Verus, stays green while nothing is proven. CI needs a way to say that proofs are required. The axiom's status stays `unchecked` because nothing shows its claim is false.",
    }

    /// A diff of two runs pairs their axioms by ID: an axiom only in the base is removed, one
    /// only in the head is added and listed once, and one in both is compared with itself.
    /// Every axiom of either run is accounted for.
    pub DIFF_1: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::diff::pair_by_id],
        depends: [CORE_10],
        why: "A review by axiom is only as good as its accounting: an axiom that silently drops out of the diff, or is compared with the wrong one, hides exactly the change a reviewer needs to see.",
    }

    /// An axiom in both runs is listed as changed exactly when its definition hash, state,
    /// status or tier differs, or one of its checks (paired by `module::check`) was added,
    /// removed, or differs in kind, hash, dependency hashes or outcome. Where it's declared,
    /// its rationale and failure messages don't count.
    pub DIFF_2: invariant {
        state: accepted,
        origin: agent,
        depends: [DIFF_1, CORE_7],
        why: "The diff says which axioms a change affects. It reports what the lock compares (CORE-6) and what the run judged, and leaves out moves and rewording, which would bury real changes in noise.",
    }

    /// An axiom in both runs regressed exactly when its status got worse, ranking failing
    /// below unverified, unchecked, tested or assumed, and proven, in that order. Starting to
    /// fail is always a regression, unless the axiom was retired; retiring is never one.
    pub DIFF_3: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::diff::is_regression],
        depends: [CORE_3],
        why: "A pull request that turns a proven axiom into a merely tested one, or a tested one into an unchecked one, weakens the evidence without failing any check. Calling that out is what review by axiom is for.",
    }

    /// An agent's shell command that runs `axiomata lock` is denied, however it's invoked: by
    /// path, through `cargo run`, behind environment assignments or wrappers such as `sudo`,
    /// chained with other commands, or inside `sh -c`, `eval`, `$(...)` or backticks.
    pub GUARD_1: invariant {
        state: locked,
        why: "Locking is a person's approval. An agent that could lock could move the goalposts and approve its own move.",
    }

    /// An agent may not write to an `axiomata.lock` file. Edit tools are denied, and so are
    /// shell commands that redirect into one or name one as an argument, unless the command
    /// only reads it or stages or commits it with git.
    pub GUARD_2: invariant {
        state: locked,
        why: "Writing the lockfile by hand is locking by another route.",
    }

    /// Commands and edits that neither run `axiomata lock` nor write a lockfile are allowed,
    /// including ones that only mention them in text, such as a commit message.
    pub GUARD_3: invariant {
        state: locked,
        why: "A guard that blocks ordinary work gets switched off.",
    }

    /// An agent may not finish while `axiomata check` fails on changes since the last check.
    /// The first attempt is blocked with the report; a second attempt may finish, and the user
    /// is warned. An unchanged tree or a passing check never blocks.
    pub GUARD_4: invariant {
        state: locked,
        proven_by: [crate::guard::stop_verdict],
        why: "Work isn't done while an axiom fails. The second attempt is let through because some failures, such as an unapproved lock change, need a person and would otherwise loop forever.",
    }

    /// An agent's `cargo install` of Axiomata is denied, by package name or by path, however
    /// it's invoked. Installing other crates is allowed.
    pub GUARD_5: invariant {
        state: locked,
        why: "The hooks run the installed binary. An agent that installs its own build could weaken the guard that judges it.",
    }
}
