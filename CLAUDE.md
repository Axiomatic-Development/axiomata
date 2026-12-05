# Working in this repository

This project is built with Axiomata, and Axiomata checks itself. What must be true is written as axioms in code (`axioms!` blocks). Your work is done when the axioms it touches hold.

## The loop

1. Find the axioms your task touches: `axiomata explain <ID>` shows one in full (statement, formal form, checks, dependencies, last failure). Read the `axioms!` blocks for the rest.
2. If the task needs a new rule, propose it as an axiom with `origin: agent` and `state: proposed`, a doc comment stating it, and a `why`. A person accepts or locks it (`axiomata accept <ID>`, `axiomata lock <ID>`).
3. Make the change, and back each axiom you add or affect with evidence. Prefer a proof: write the rule as Verus specs (`requires`/`ensures`, `spec fn`s, lemmas) inside `verus!` and name them in the axiom's `proven_by`, which makes it `proven`. Where Verus can't reach, use checks, which make it only `tested`: `#[axiomata::property]` where the rule covers many cases, `#[axiomata::example]` for fixed cases.
4. Run `axiomata check` at the repository root. It must exit 0 before you finish. The hooks that enforced this are off for now, so it is on you.
5. Name the axioms you worked on in your summary and commit messages (e.g. "Makes LEDGER-5 hold").

## Rules

- **Never weaken an axiom, a spec or a check to make it pass.** If an axiom looks wrong, say so and let the user decide.
- **Never add a trusted escape** (`#[verifier::external_body]`, `#[verifier::external]`, `assume`, `admit`, `axiom fn`, `assume_specification`) to get past a proof. If something truly can't be proven, propose an assumption that names it in `trusts` and let a person lock it (VERUS-3).
- **Locked axioms are approved by a person.** Don't run `axiomata lock`, `axiomata accept`, `axiomata retire`, write an `axiomata.lock`, or `cargo install` Axiomata unless the user asks you to. The hooks that denied the lock, lockfile and install steps are off for now. If a locked axiom has to change, make the change and ask the user to approve it with `axiomata lock`.
- **Comments**: doc comments only, plus `//` comments that start with `TODO:`, `NOTE:`, `CRITICAL:` or `SAFETY:` (STYLE-1).
- **Formatting and lints**: `cargo fmt --all` (STYLE-2), and `cargo clippy --workspace --all-targets` stays clean.
- Axiom IDs are unique across the workspace (CORE-10).

## Git

- Work on a branch from `develop` named `feature/…`, `fix/…`, `chore/…` (or `docs/`, `ci/`, `refactor/`, `test/`, `perf/`). Pull requests go into `develop`. Never commit to `develop` or `master` directly. Releases are cut by maintainers (CONTRIBUTING.md).
- A pull request's description becomes its squash commit. End it with trailers: `Changelog: added|changed|deprecated|removed|fixed|security|none` (required), `Axioms: CORE-11, HASH-2` (the axioms you worked on), and `Breaking: …` if users must change something.

## Commands

```sh
axiomata check            # every package; -p <name> for one; -v for detail; --json for the manifest
axiomata explain <ID>     # one axiom in full, as of the last check
cargo test --workspace    # the test checks, as plain tests
cargo verus verify -p ledger   # Verus alone, for quick proof iterations
```

Verus must be on `PATH` (a release matching the `vstd` version in `Cargo.toml`), or specs show as not checked.

The installed `axiomata` (from `cargo install --locked --git https://github.com/Axiomatic-Development/axiomata --tag <version> axiomata-cli`) is the one these commands run. Only the user installs or updates it.
