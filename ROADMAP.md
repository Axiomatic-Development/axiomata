# Roadmap

Build order follows the agreed path: **solo + steering → trust → team**. From phase 1 on,
Axiomata is developed with Axiomata: every feature lands with the axioms it must satisfy.

Axiomata's job is to be the layer where people lock in what must be true, agents can't move
it, and a real verifier proves it. It doesn't build its own verifier: Verus proves Rust code
for every input, and other languages get adapters onto their own verifiers.

## Next up

The order work is planned in, across the phases below, and why.

1. **SessionStart hook** (Phase 2). Give an agent the current axiom status up front (what's
   failing, unchecked or waiting for review) instead of leaving it to ask.
2. **Prove CORE-5 and CORE-7** (Phase 2.5). The last core rules that are only tested. CORE-5
   goes through TOML and CORE-7 through SHA-256, so the proof covers a model of each and the
   rest stays tested.
3. **A GitHub Action with pull request summaries by axiom** (Phase 5), built on
   `axiomata diff --json`.
4. **Mutation testing** (Phase 3): axioms whose checks don't catch a mutated implementation
   are *weak*.
5. **Guard limits** (Phase 2): a script written to a file and then run, or a lockfile written
   from `python -c`, is out of the guard's sight.

Smaller items: a Verus version check (below), per-function attribution of Verus errors.

## Phase 0: Foundations (done)

- Axioms as code: `axioms!`, `#[example]`, `#[property]`, `#[proof]`
- Derived tiers (example < property < proof), computed status, at-risk propagation
- Lockfile guarding locked axioms and their checks
- `.axiomata/manifest.json`
- Worked example: double-entry ledger

## Phase 1: Self-hosting

Axiomata states its own axioms and checks them with itself. `axiomata check` at the
repository root checks everything.

Done:
- **Core rules as axioms** (CORE-1 to CORE-10 in `axiomata-cli`): tier derivation, status
  rules, at-risk transitivity, lock round-trip, lock violations, definition hashing, Kani
  attribution, workspace scope, unique IDs. Mostly property checks.
- **Stack assumption KANI-1**: the Kani output format the proof tier relies on.
- **Command-level checks** (CLI-1, CLI-2 in `axiomata-cli/tests/commands.rs`): the built
  binary runs on fixture workspaces written at test time, and its exit codes, `--json` output,
  manifest and report summary are checked against each other.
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

## Phase 2.5: Proven, not just tested

Done:
- **Split into core and adapter**: `axiomata-core` (model, status, lock, guard) knows nothing
  about Cargo or Rust syntax; `axiomata-rust` turns a Cargo workspace into records.
- **Verus backend**: invariants name Verus specs in `proven_by`; `axiomata check` runs
  `cargo verus` and reads its JSON (VERUS-1, VERUS-4). Tiers are now `tested < proven`, and
  statuses `proven` and `tested` replace `holds`.
- **Locks cover specs, not implementations** (VERUS-2): a spec, and every spec function, type
  and constant it reaches, is frozen; bodies and proofs stay free.
- **Trusted escapes need a locked assumption** (VERUS-3): `external_body`, `assume`, `admit`,
  `axiom fn` and `assume_specification` fail every Verus check in their crate otherwise.
- **The ledger is proven**: LEDGER-1 to LEDGER-4 for every input. Porting it found a real
  overflow (a balance summed in `i128` with no cap on entries), now LEDGER-6.
- **Kani removed**: one formal backend. Kani contracts could return as another backend for
  code outside Verus's subset.

- **A verified kernel**: Axiomata's own rules are proven with Verus: status and tier
  (CORE-1 to CORE-3), at-risk propagation (CORE-4), lock comparison (CORE-6, CORE-11,
  CORE-12), duplicate IDs (CORE-10), axiom states (CORE-13 to CORE-15), run scope (CORE-9),
  the stop hook (GUARD-4) and Verus check outcomes (VERUS-1).
- **Failing without the verifier**: `axiomata check --require-verifier` fails the run when a
  spec wasn't checked (CORE-16). CI and releases use it.

Still to do:
- **Verus version check**: compare the installed Verus with the `vstd` version a crate pins.
  Matching dates in their version names (`0.2026.11.29.<commit>` and `0.0.0-2026-11-29-<time>`)
  was tried and dropped: it rests on Verus's naming, which Axiomata would have to assume. An
  exact release pinned in the workspace (`[workspace.metadata.verus]`, also read by CI) avoids
  that.
- **Prove the rest of the core**: CORE-5 (a fresh lock verifies) and CORE-7 (what a definition
  hash depends on) are still only tested.
- **Finer attribution**: a Verus error currently fails every spec in its crate (VERUS-1).
  That's sound, but per-function attribution through the call graph would say more.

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
- **`axiomata diff <base>..<head>`** (done): checks both revisions in a worktree and lists
  the axioms added, removed, changed or regressed (DIFF-1 to DIFF-3, CLI-3), exiting 1 on a
  regression. Pairing and the regression rule are proven; what counts as a change is tested.
  It sees an axiom's definition, state, status and checks, not the implementation code its
  checks exercise: that waits on coverage linking.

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

- Other languages, via adapters onto their own verifiers that write the same manifest: C with
  Frama-C or CBMC, C# with Dafny, C++ (bounded checking only, for now).
- A Lean backend for axioms beyond Verus's reach.
