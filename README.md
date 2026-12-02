# Axiomata

Axiom-driven development. You state what must be true of a project as **axioms**, in code. Agents (and people) build towards them, and `axiomata` tells you which ones hold, by what evidence, and whether any locked axiom changed without approval.

## Concepts

- **Assumptions** are what you take as given about the world or the stack ("amounts are integer cents").
- **Invariants** are what the system must guarantee ("every transaction balances").
- **Checks** support axioms. Each one is tagged with a real path to an axiom's constant, so a tag naming a missing axiom fails to compile.
- **Tier** is *derived* from the strongest passing check: `example` < `property` (proptest) < `proof` (Kani). It is never declared.
- **Status** is *computed*: `holds`, `FAILING`, `assumed`, `unchecked` (checks exist, none ran), `unverified` (no checks). An axiom that depends on a failing one is flagged *at risk*.
- **State** is set by people: `proposed` → `accepted` → `locked` → `retired`. Locked axioms and their checks are hashed into `axiomata.lock`. Any change, removal or unlocking fails `axiomata check` until someone runs `axiomata lock` and commits the result.

## Writing axioms

```rust
axiomata::axioms! {
    /// Every transaction balances: its total debits equal its total credits.
    pub LEDGER_1: invariant {
        state: locked,
        depends: [STACK_2],
        formal: "∀ t ∈ Transactions : Σ debits(t) = Σ credits(t)",
        why: "An unbalanced transaction creates or destroys money.",
    }
}

#[axiomata::property(LEDGER_1)]          // arguments come from their Arbitrary impls
fn constructed_transactions_balance(entries: Vec<Entry>) {
    if let Ok(t) = Transaction::new(entries) {
        prop_assert_eq!(t.debits(), t.credits());
    }
}

#[axiomata::example(LEDGER_1)]           // a plain test case
fn unbalanced_transaction_is_rejected() { /* ... */ }

#[axiomata::proof(LEDGER_1)]             // a Kani harness
#[kani::unwind(4)]
fn two_entry_transactions_balance() { /* ... */ }
```

The doc comment is the statement and is required. The ID is the constant's name with `-` in place of `_` (`LEDGER-1`); pass `id: "..."` to keep an ID when renaming the constant. A crate that uses `#[proof]` needs this in its Cargo.toml:

```toml
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(kani)"] }
```

## Running

```sh
cargo install --path crates/axiomata-cli    # installs the `axiomata` command
axiomata check                 # at the workspace root: every member
axiomata check -p ledger       # only the named member(s)
cd examples/ledger && axiomata check   # in a package: just that package
axiomata check -v              # also show formal statements and each check
axiomata lock                  # approve the current locked axioms (writes axiomata.lock)
```

`check` exits 1 if an axiom is failing, a locked axiom changed without approval, or two axioms share an ID. Axiom IDs must be unique across the workspace. Each package keeps its own `axiomata.lock`. `--workspace` covers every member wherever it's run.

`axiomata check` writes `.axiomata/manifest.json`: every axiom with its package, status, tier, checks, dependencies and dependents. Other tools (the future IDE) read this file.

Proofs run only when [Kani](https://github.com/model-checking/kani) is installed (`cargo install --locked kani-verifier && cargo kani setup`). Otherwise they show as not run.

## Conventions

These are axioms themselves (STYLE-1 and STYLE-2 in `crates/axiomata-self`), so `axiomata check` enforces them.

- **Formatting**: rustfmt with the repository's `rustfmt.toml`. Run `cargo fmt --all`.
- **Comments**: doc comments (`///`, `//!`) are always fine. Any other comment must start with `TODO:`, `NOTE:`, `CRITICAL:` or `SAFETY:`. A comment line directly below an approved one continues it.
- **Lints**: `cargo clippy --workspace --all-targets` stays clean, and `unsafe` is forbidden.

## Layout

| Path | What |
|---|---|
| `crates/axiomata` | The library: axiom types, runtime for recording results |
| `crates/axiomata-macros` | `axioms!`, `#[example]`, `#[property]`, `#[proof]` |
| `crates/axiomata-hash` | Hashes checks by meaning, for the lockfile |
| `crates/axiomata-cli` | The `axiomata` command, and the library behind it (with its own axioms, CORE-1 to CORE-10) |
| `crates/axiomata-self` | Axioms about this repository: style rules and check hashing |
| `examples/ledger` | Worked example: a double-entry ledger |
