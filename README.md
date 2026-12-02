# Axiomata

[![CI](https://github.com/Axiomatic-Development/axiomata/actions/workflows/ci.yml/badge.svg?branch=develop)](https://github.com/Axiomatic-Development/axiomata/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/Axiomatic-Development/axiomata?include_prereleases&sort=semver)](https://github.com/Axiomatic-Development/axiomata/releases)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](#license)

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

Install a released version (each release is tagged, and its binaries are attached to the [GitHub release](https://github.com/Axiomatic-Development/axiomata/releases)):

```sh
cargo install --locked --git https://github.com/Axiomatic-Development/axiomata --tag v0.0.1 axiomata-cli
axiomata --version
```

Then:

```sh
axiomata check                 # at the workspace root: every member
axiomata check -p ledger       # only the named member(s)
cd examples/ledger && axiomata check   # in a package: just that package
axiomata check -v              # also show formal statements and each check
axiomata lock                  # approve the current locked axioms (writes axiomata.lock)
```

`check` exits 1 if an axiom is failing, a locked axiom changed without approval, or two axioms share an ID. Axiom IDs must be unique across the workspace. Each package keeps its own `axiomata.lock`. `--workspace` covers every member wherever it's run.

`axiomata check` writes `.axiomata/manifest.json`: every axiom with its package, status, tier, checks, dependencies and dependents. Other tools (the future IDE) read this file.

Proofs run only when [Kani](https://github.com/model-checking/kani) is installed (`cargo install --locked kani-verifier && cargo kani setup`). Otherwise they show as not run.

## Working with agents

The repository's `.claude/settings.json` wires Axiomata into Claude Code, and `CLAUDE.md` gives agents the workflow.

- **Before a tool runs** (`axiomata hook pre-tool-use`): agents can't run `axiomata lock`, write an `axiomata.lock`, or `cargo install` Axiomata (GUARD-1, 2, 5).
- **Before an agent finishes** (`axiomata hook stop`): if the working tree changed since the last passing check, `axiomata check` runs. If it fails, the agent is sent back with the report. A second attempt is let through with a warning to you, since some failures need a person (GUARD-4).
- `axiomata explain <ID>` shows one axiom in full; `axiomata check --json` prints the manifest ([format](docs/manifest.md)).

The hooks run the **installed** `axiomata`, not the workspace build, so an agent can't weaken the guard by editing it. Install or update it yourself, from a release you've reviewed (see [Running](#running)).

The guard is a guard rail, not a sandbox: it reads commands as a shell splits them, but a script written to a file and then run is out of its sight. Changes to lockfiles still show in `git diff`.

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
| `crates/axiomata-cli` | The `axiomata` command and the library behind it, with its own axioms (CORE, GUARD, KANI) |
| `crates/axiomata-self` | Axioms about this repository: style rules and check hashing |
| `examples/ledger` | Worked example: a double-entry ledger |

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the branch model, changelog trailers and how releases are cut, and [SECURITY.md](SECURITY.md) to report a vulnerability. Changes are listed in [CHANGELOG.md](CHANGELOG.md).

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
