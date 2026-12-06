# Axiomata

[![CI](https://github.com/Axiomatic-Development/axiomata/actions/workflows/ci.yml/badge.svg?branch=develop)](https://github.com/Axiomatic-Development/axiomata/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/Axiomatic-Development/axiomata?include_prereleases&sort=semver)](https://github.com/Axiomatic-Development/axiomata/releases)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](#license)

Axiom-driven development. You state what must be true of a project as **axioms**, in code, and the formal spec that says it precisely. Agents (and people) implement towards them, Verus proves the implementation meets each spec for every input, and `axiomata` tells you which axioms are proven, which are only tested, and whether any locked axiom or spec changed without approval.

## How it fits together

| Part | Crate | What it does |
|---|---|---|
| **Core** (language-neutral) | `axiomata-core` | The axiom model, how status follows from evidence, the lockfile recording a person's approval, and the guard deciding what an agent may do. |
| **Rust adapter** | `axiomata`, `axiomata-macros`, `axiomata-hash`, `axiomata-rust` | How axioms and checks are written in Rust, found in a Cargo workspace, and hashed by meaning. |
| **Verifier** | [Verus](https://github.com/verus-lang/verus) | Proves Rust code meets its specs, for all inputs, with the Z3 SMT solver. |
| **CLI** | `axiomata-cli` | `axiomata check`, `lock`, `explain`, `diff`, and the agent hooks. |

## Concepts

- **Assumptions** are what you take as given about the world or the stack ("amounts are integer cents").
- **Invariants** are what the system must guarantee ("every transaction balances").
- **Specs** state an invariant formally, as Verus `requires`/`ensures` clauses and `spec fn`s. An invariant names them in `proven_by`. Specs can be written before the implementation: until it exists and verifies, the axiom fails.
- **Tier** is *derived* from the strongest passing evidence: `tested` (example and property checks, which try some inputs) < `proven` (Verus, which covers all of them). It is never declared.
- **Status** is *computed*: `proven`, `tested`, `FAILING`, `assumed`, `unchecked` (checks exist, none ran), `unverified` (no checks). An axiom that depends on a failing one is flagged *at risk*.
- **State** is set by people: `proposed` → `accepted` → `locked` → `retired`, with `axiomata accept`, `lock <ID>` and `retire`, or by editing the `state` field. Locked axioms, their specs and their checks are hashed into `axiomata.lock`. Any change, removal or unlocking fails `axiomata check` until someone runs `axiomata lock` and commits the result.
- **Trusted escapes** (`#[verifier::external_body]`, `assume`, `admit`, `axiom fn`, `assume_specification`) make Verus accept code without proof. Each one must be named in the `trusts` list of a **locked** assumption, or every Verus check in its crate fails.

## Writing axioms

```rust
axiomata::axioms! {
    /// Every transaction balances: its total debits equal its total credits.
    pub LEDGER_1: invariant {
        state: locked,
        depends: [STACK_2],
        proven_by: [
            crate::ledger::lemma_transaction_balances,
            crate::ledger::Transaction::new,
        ],
        formal: "∀ t ∈ Transactions : Σ debits(t) = Σ credits(t)",
        why: "An unbalanced transaction creates or destroys money.",
    }
}
```

The specs live with the code, inside `verus!`:

```rust
verus! {
    pub open spec fn valid(es: Seq<Entry>) -> bool {
        &&& es.len() > 0
        &&& forall|i: int| 0 <= i < es.len() ==> #[trigger] es[i].amount > 0
        &&& total(es, Side::Debit) == total(es, Side::Credit)
    }

    impl Transaction {
        pub fn new(entries: Vec<Entry>) -> (r: Result<Transaction, TransactionError>)
            ensures
                r is Ok <==> valid(entries@) && entries@.len() <= MAX_ENTRIES,
                r matches Ok(t) ==> t@ == entries@,
        { /* the implementation: free to change, checked by Verus */ }
    }

    /// LEDGER-1: every transaction balances.
    pub proof fn lemma_transaction_balances(tracked t: &Transaction)
        ensures valid(t@), total(t@, Side::Debit) == total(t@, Side::Credit),
    { use_type_invariant(t); }
}
```

When an axiom is locked, its lock covers each named item's signature and contract, and everything those reach by name: spec functions, types, constants (VERUS-2). Function bodies and proofs aren't covered, so the implementation can change freely, but the claim can't.

Checks written as tests are still available, for rules no verifier can state (STYLE-1 scans the workspace's comments) or code outside Verus's subset. They give the `tested` tier:

```rust
#[axiomata::property(GUARD_1)]          // arguments come from their Arbitrary impls
fn every_way_of_running_lock_is_denied(prefix: Index, program: Index) { /* ... */ }

#[axiomata::example(GUARD_4)]           // a plain test case
fn stopping_follows_the_check() { /* ... */ }
```

The doc comment is the statement and is required. The ID is the constant's name with `-` in place of `_` (`LEDGER-1`); pass `id: "..."` to keep an ID when renaming the constant. A crate with Verus specs depends on `vstd`, sets `[package.metadata.verus] verify = true`, and the `vstd` version pins the Verus release it needs (see `examples/ledger/Cargo.toml`).

## Running

Install a released version (each release is tagged, and its binaries are attached to the [GitHub release](https://github.com/Axiomatic-Development/axiomata/releases)):

```sh
cargo install --locked --git https://github.com/Axiomatic-Development/axiomata --tag v0.0.1 axiomata-cli
axiomata --version
```

Install Verus to check specs: download the release matching the `vstd` version in `Cargo.toml` from [its releases](https://github.com/verus-lang/verus/releases), put its directory on `PATH`, and install the Rust toolchain it names (`rustup toolchain install 1.100.0 -c rustc-dev,llvm-tools` for 0.2026.11.29). Without Verus, specs show as not checked, and their axioms as `unchecked`. In CI, run `axiomata check --require-verifier` so that a spec that wasn't checked fails the run.

Then:

```sh
axiomata check                 # at the workspace root: every member
axiomata check -p ledger       # only the named member(s)
cd examples/ledger && axiomata check   # in a package: just that package
axiomata check -v              # also show formal statements and each check
axiomata lock                  # approve the current locked axioms (writes axiomata.lock)
axiomata lock LEDGER-6         # mark it locked and approve only it; other entries stay as they were
axiomata accept LEDGER-5       # proposed → accepted
axiomata retire LEDGER-5       # → retired (a locked one then needs `axiomata lock`)
```

`check` exits 1 if an axiom is failing, a locked axiom changed without approval, or two axioms share an ID. Axiom IDs must be unique across the workspace. Each package keeps its own `axiomata.lock`. `--workspace` covers every member wherever it's run.

To see what a change does to axioms, compare two revisions:

```sh
axiomata diff develop          # develop against the working tree
axiomata diff develop..HEAD    # two revisions
axiomata diff develop...HEAD   # from their merge base, as a pull request sees it
axiomata diff develop -v       # also each statement and each check that changed
axiomata diff --manifests base.json head.json   # two manifests already written
```

`diff` checks each revision in a temporary git worktree (under `.axiomata/diff`, with its own target directory so your builds are untouched) and lists the axioms added, removed or changed, and those that **regressed**: their status got worse, as from `proven` to `tested` or from `tested` to `failing` (DIFF-1 to DIFF-3). It exits 1 if an axiom regressed. `--json` prints the diff for other tools.

`axiomata check` writes `.axiomata/manifest.json`: every axiom with its package, status, tier, checks, dependencies and dependents ([format](docs/manifest.md)). Other tools (the future IDE) read this file.

## Working with agents

The repository's `.claude/settings.json` wires Axiomata into Claude Code, and `CLAUDE.md` gives agents the workflow.

- **Before a tool runs** (`axiomata hook pre-tool-use`): agents can't run `axiomata lock`, write an `axiomata.lock`, or `cargo install` Axiomata (GUARD-1, 2, 5).
- **Before an agent finishes** (`axiomata hook stop`): if the working tree changed since the last passing check, `axiomata check` runs. If it fails, the agent is sent back with the report. A second attempt is let through with a warning to you, since some failures need a person (GUARD-4).
- **Specs and trust are locked**: an agent can rewrite an implementation and its proof, but changing a locked spec, or adding a trusted escape no locked assumption names, fails the check until you approve it.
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
| `crates/axiomata-core` | The language-neutral core: model, status rules, lockfile, guard, with its own axioms (CORE, GUARD) |
| `crates/axiomata-rust` | The Rust adapter: Cargo scope, test checks, the Verus backend, with its own axioms (CORE-9, VERUS) |
| `crates/axiomata` | The library Rust projects use: axiom types, runtime for recording test results |
| `crates/axiomata-macros` | `axioms!`, `#[example]`, `#[property]` |
| `crates/axiomata-hash` | Hashes code by meaning, for the lockfile |
| `crates/axiomata-cli` | The `axiomata` command |
| `crates/axiomata-self` | Axioms about this repository: style rules and check hashing |
| `examples/ledger` | Worked example: a double-entry ledger, proven with Verus |

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the branch model, changelog trailers and how releases are cut, and [SECURITY.md](SECURITY.md) to report a vulnerability. Changes are listed in [CHANGELOG.md](CHANGELOG.md).

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
