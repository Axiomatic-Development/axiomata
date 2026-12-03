# Roadmap

Build order follows the agreed path: **solo + steering → trust → team**. From phase 1 on,
Axiomata is developed with Axiomata: every feature lands with the axioms it must satisfy.

## Phase 0: Foundations (done)

- Axioms as code: `axioms!`, `#[example]`, `#[property]`, `#[proof]`
- Derived tiers (example < property < proof), computed status, at-risk propagation
- Lockfile guarding locked axioms and their checks
- `.axiomata/manifest.json`
- Worked example: double-entry ledger, LEDGER-1 holds by proof

## Phase 1: Self-hosting

Axiomata states its own axioms and checks them with itself. `axiomata check` at the
repository root checks everything.

Done:
- **Core rules as axioms** (CORE-1 to CORE-10 in `axiomata-cli`): tier derivation, status
  rules, at-risk transitivity, lock round-trip, lock violations, definition hashing, Kani
  attribution, workspace scope, unique IDs. Mostly property checks.
- **Stack assumption KANI-1**: the Kani output format the proof tier relies on.
- **Style rules** STYLE-1 (comments) and STYLE-2 (rustfmt), locked; **HASH-1** for check hashing.
- **Workspace mode**: a run covers the package it's in, every member at the root, or members
  named with `-p`. Each package keeps its own lockfile.

What self-hosting caught so far:
- rustfmt's trailing commas tripped the lock. Check hashes now ignore formatting (HASH-1).
- Workspace mode's first run found two packages declaring STACK-1. Duplicate IDs now fail
  the run (CORE-10).

Still to do:
- **Compile-fail evidence**: "a check naming a missing axiom does not compile" needs
  compile-fail tests (trybuild). A new kind of evidence: the type-level tier.
- **Scan evidence**: STYLE-1 checks every file, which is exhaustive over the codebase and so
  stronger than an example, but it's recorded as `example`. It needs its own evidence kind.
- **Command-level checks**: exit codes and report output are checked by hand, not by axioms.
- **Trust root**: Axiomata can't be the only witness for itself. Every check still fails
  under plain `cargo test`, so cargo stays an independent judge.

## Phase 2: Agents

Steering made real: agents work towards axioms and can't quietly move the goalposts.

Done:
- **Claude Code hooks**, with the decisions in the binary and stated as axioms GUARD-1 to
  GUARD-5: agents can't run `axiomata lock`, write a lockfile, or install Axiomata; they can't
  finish while `axiomata check` fails (with a way out for failures only a person can fix).
- **The installed binary is the trust root**: the hooks run it, not the workspace build, and
  only a person installs it.
- **Agent workflow guide** in `CLAUDE.md`.
- **Agent-friendly output**: `axiomata check --json`, `axiomata explain <ID>`.
- **Manifest format, version 1**, documented in `docs/manifest.md`.

What self-hosting caught: the guard's property checks found `if …; then axiomata lock; fi`
and `cargo +nightly install …` slipping through on their first runs.

Still to do:
- Guard limits: a script written to a file and then run, or a lockfile written from inside
  another language (`python -c`), is out of the guard's sight.
- A SessionStart hook giving the agent the current axiom status up front.
- Hooks for other agents than Claude Code, from the same decision functions.

## Phase 3: Trust

Evidence that checks really constrain the code, and that the code is all accounted for.

- **Mutation testing** (cargo-mutants): mutants that survive every check of an axiom mark it
  *weak*.
- **Coverage linking**: which code each axiom's checks exercise. Code no axiom touches is
  reported as *unaxiomatised*.
- **History**: how long each axiom has held, and when it last failed.
- **Lock what a check depends on**: done for the check's own file (CORE-11, HASH-2) and for
  test code it reaches in other files of its crate (CORE-12, HASH-3). Code that isn't test
  code is what checks judge, so the lock stops there and never enters other crates. Still to
  do: a way to mark test-support code that isn't `cfg(test)` (a shared test-utilities crate,
  or a scanner like STYLE-1's) as part of the checks.
- **Blocked status**: a check can't run because of a tool bug (as with Kani #5024), as
  distinct from failing or not run.
- `axiomata diff <base>..<head>`: which axioms a change affects, and how their status changed.

## Phase 4: The view

The IDE idea, starting read-only.

- Axiom graph from the manifest: nodes by status and tier, edges for dependencies, links to
  checks and code.
- Review by axiom: a change shown as its effect on axioms, built on `axiomata diff`.
- Steering from the view: "make LEDGER-5 hold" hands the task to an agent.
- Packaging: web first, Tauri app later.

## Phase 5: Teams

- Approval with identity: who locked or approved what, and when.
- Axiom owners (CODEOWNERS-style), so approval goes to the right person.
- CI: a GitHub Action running `axiomata check`, with pull request summaries by axiom.

## Later

- Other languages, via adapters that write the same manifest (TypeScript first).
- Turning simple `formal` statements into property tests automatically.
- A Lean backend for axioms beyond Kani's reach.
