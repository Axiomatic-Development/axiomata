# Working in this repository

This project is built with Axiomata, and Axiomata checks itself. What must be true is written as axioms in code (`axioms!` blocks). Your work is done when the axioms it touches hold.

## The loop

1. Find the axioms your task touches: `axiomata explain <ID>` shows one in full (statement, formal form, checks, dependencies, last failure). Read the `axioms!` blocks for the rest.
2. If the task needs a new rule, propose it as an axiom with `origin: agent` and `state: proposed`, a doc comment stating it, and a `why`. A person accepts or locks it.
3. Make the change, and back each axiom you add or affect with checks: `#[axiomata::property]` where the rule covers many cases, `#[axiomata::example]` for fixed cases, `#[axiomata::proof]` for Kani proofs.
4. Run `axiomata check` at the repository root. It must exit 0 before you finish; the stop hook enforces this.
5. Name the axioms you worked on in your summary and commit messages (e.g. "Makes LEDGER-5 hold").

## Rules

- **Never weaken an axiom or a check to make it pass.** If an axiom looks wrong, say so and let the user decide.
- **Locked axioms are approved by a person.** You can't run `axiomata lock`, write an `axiomata.lock`, or `cargo install` Axiomata; the hooks deny all three. If a locked axiom has to change, make the change and ask the user to approve it with `axiomata lock`.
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
cargo test --workspace    # the same checks, as plain tests
```

The installed `axiomata` (from `cargo install --locked --git https://github.com/Axiomatic-Development/axiomata --tag <version> axiomata-cli`) is what the hooks run. Only the user installs or updates it.
