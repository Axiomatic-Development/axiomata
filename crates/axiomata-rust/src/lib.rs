//! The Rust adapter: turns a Cargo workspace into the records `axiomata-core` judges. It finds
//! which packages a run covers, runs test checks with `cargo test`, and checks Verus specs with
//! `cargo verus`, locking each by what it means.
//!
//! Its rules are stated as axioms below and checked with Axiomata itself.

pub mod collect;
pub mod state_edit;
pub mod verus;
pub mod workspace;

#[cfg(test)]
mod checks;
#[cfg(test)]
mod state_edit_checks;

axiomata::axioms! {
    /// Run in a package's directory, a check covers only that package. Run at a workspace root
    /// that isn't a package, it covers every member, or only those chosen with `-p`.
    pub CORE_9: invariant {
        state: locked,
        proven_by: [crate::workspace::covers],
        why: "What a run covers must be predictable from where it's run.",
    }

    /// With `--output-json`, `cargo verus verify` prints one JSON document per crate it
    /// verified. Each holds `verification-results.success` and, under `func-details`, every
    /// function Verus processed, keyed by its path from the crate name
    /// (`ledger::ledger::Transaction::new`).
    pub VERUS_4: assumption {
        state: accepted,
        origin: agent,
        why: "Verus results are read from this output. If the format changes, specs show as failing or not checked, never as proven.",
    }

    /// A Verus release is versioned `0.YYYY.MM.DD.<commit>`, and `verus --version` prints it
    /// after `Version:`. The `vstd` published with it is versioned `0.0.0-YYYY-MM-DD-<time>`,
    /// with the same date, and a release checks code only against the `vstd` of its own date.
    pub VERUS_5: assumption {
        state: proposed,
        origin: agent,
        why: "Matching the installed Verus with the pinned vstd (VERUS-6) rests on this naming. If it changes, versions stop matching and specs show as not checked, never as proven.",
    }

    /// Verus is run on a workspace's crates only when the installed release's date can be read
    /// and every `vstd` version the workspace's `Cargo.lock` pins, of which there is at least
    /// one, has that date. Otherwise their specs are not checked, and the reason names the
    /// installed release and the pinned versions.
    pub VERUS_6: invariant {
        state: proposed,
        origin: agent,
        depends: [VERUS_5],
        why: "A Verus release built for another vstd fails in ways that look like proof errors, or silently checks against a different library. Saying which versions disagree turns that into one clear fix.",
    }

    /// A Verus check passes exactly when Verus verified its crate without errors, the named
    /// item is among the functions Verus processed, and the crate has no trusted escape that a
    /// locked assumption doesn't name. When Verus didn't run, the check didn't run either.
    pub VERUS_1: invariant {
        state: accepted,
        origin: agent,
        proven_by: [crate::verus::judge],
        depends: [VERUS_3, VERUS_4],
        formal: "passed(c) ⇔ success(crate(c)) ∧ item(c) ∈ processed(crate(c)) ∧ unapproved(crate(c)) = ∅",
        why: "Verus checks a crate as a whole: a proof can rest on the contract of any function in it, so one error, or one piece of unapproved trust, leaves every spec in the crate unproven.",
    }

    /// A Verus check's hash covers exactly what its claim means: the named function's
    /// signature and contract, and, transitively, every item reached by name from what is
    /// covered (spec functions whole, other functions by their signature and contract, types,
    /// constants and traits whole) and the spec functions in `impl` blocks of types reached by
    /// name. A method reaches its own type. The bodies of exec and proof functions, doc
    /// comments, comments and formatting don't change it.
    pub VERUS_2: invariant {
        state: accepted,
        origin: agent,
        why: "The lock must freeze what an axiom claims while leaving its implementation and proof free to change. That freedom is the point of proving it.",
    }

    /// Every trusted escape in a crate's `verus!` code is found and attributed to the item
    /// it's in: `#[verifier::external…]` attributes, `assume(...)`, calls to `admit()`,
    /// `axiom fn`s and `assume_specification`s.
    pub VERUS_3: invariant {
        state: locked,
        origin: agent,
        why: "One escape can make Verus accept anything. Each must be a decision a person made, recorded as a locked assumption that trusts it.",
    }

    /// Setting an axiom's state changes only that axiom's `state` value, or adds a `state`
    /// field as the first field of its block when it has none. Every other byte of the file is
    /// kept. The axiom is found by its ID in the file the last check recorded for it, and
    /// unless exactly one axiom there has that ID, nothing is changed.
    pub EDIT_1: invariant {
        state: accepted,
        origin: agent,
        why: "`axiomata accept`, `lock` and `retire` rewrite source a person wrote. They must not touch anything but the state, must not edit the wrong axiom, and should keep working after edits that move an axiom within its file.",
    }
}
