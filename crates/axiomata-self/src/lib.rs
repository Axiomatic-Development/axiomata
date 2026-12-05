//! Axioms about the Axiomata repository itself, checked with Axiomata.
//!
//! Run `axiomata check` in this crate's directory.

pub mod comments;

#[cfg(test)]
mod checks;
#[cfg(test)]
mod reach_checks;

use std::path::PathBuf;

axiomata::axioms! {
    /// Every non-doc comment in the workspace's Rust code begins with an approved keyword
    /// (`TODO:`, `NOTE:`, `CRITICAL:`, `SAFETY:`). A line comment directly below an approved
    /// one continues it. Doc comments are always allowed.
    pub STYLE_1: invariant {
        state: locked,
        formal: "∀ c ∈ comments(workspace) : doc(c) ∨ approved(c) ∨ continues(c)",
        why: "Comments that restate the code go stale. Only what the code can't say is kept, and the keyword says why it's there.",
    }

    /// All Rust code in the workspace is formatted with rustfmt, using the repository's `rustfmt.toml`.
    pub STYLE_2: invariant {
        state: locked,
        why: "One format means diffs show only real changes, for people and agents alike.",
    }

    /// A check's hash ignores whitespace, comments, doc comments and trailing commas, and
    /// changes whenever anything else in the check changes.
    pub HASH_1: invariant {
        state: locked,
        formal: "hash(c₁) = hash(c₂) ⇔ canonical(c₁) = canonical(c₂)",
        why: "The lock must catch weakened checks without tripping on reformatting. Found by self-hosting, when rustfmt's trailing commas tripped the ledger's lock.",
    }

    /// A check's dependency hash covers exactly the items in its own file that it reaches
    /// through names, transitively, including `impl` blocks for types it names. Changing an
    /// item it doesn't reach, a doc comment, a comment or formatting leaves the hash
    /// unchanged. Code in other files is never read.
    pub HASH_2: invariant {
        state: accepted,
        origin: agent,
        why: "The lock must cover a check's generators, constants and helpers (CORE-11) without tripping on unrelated edits to the same file.",
    }

    /// A check's other-files hash covers exactly the test code outside its own file that it
    /// reaches, transitively: paths are resolved where they're written (through `use`
    /// declarations and globs, `crate`, `self`, `super` and child modules, including
    /// `#[path]`), and `impl` blocks of reached types and traits are included. Test code is
    /// code under `#[cfg(test)]` or `#[cfg(kani)]`, on the item or a module around it, or in a
    /// test or bench target. The walk stops at code that isn't test code and never enters
    /// other crates. Changing code it doesn't reach, a doc comment, a comment or formatting
    /// leaves the hash unchanged.
    pub HASH_3: invariant {
        state: proposed,
        origin: agent,
        depends: [HASH_2],
        formal: "other(c) = { i ∈ reach⁺(c) \\ own(c) | test(i) }, where reach⁺ stops at ¬test(i)",
        why: "The lock must cover check helpers wherever they live in the crate (CORE-12). Code that isn't test code is what the checks judge: covering it would make every change to it need a person's approval.",
    }
}

/// The workspace root: the nearest ancestor whose Cargo.toml declares `[workspace]`.
pub fn workspace_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    loop {
        let manifest = dir.join("Cargo.toml");
        if std::fs::read_to_string(&manifest).is_ok_and(|s| s.contains("[workspace]")) {
            return dir;
        }
        if !dir.pop() {
            panic!("no workspace root above {}", env!("CARGO_MANIFEST_DIR"));
        }
    }
}
