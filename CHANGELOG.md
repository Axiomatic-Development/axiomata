# Changelog

All notable changes are recorded here. Versions follow [Semantic Versioning](https://semver.org); before 1.0, any release may change things.

## [0.1.0] - 2026-12-02

### Lock
- The lock now also covers what a check uses in its own file: generators (`impl` blocks for types it names), constants, statics, helper functions and macros, reached directly or through each other (CORE-11, HASH-2). A change there is reported separately from a change to the check itself. Doc comments, comments and formatting are ignored, as before.
- Lock entries are now `check-hash:dependency-hash`. Lockfiles written by 0.0.1 still verify, with a note that their locks don't cover helpers yet. Running `axiomata lock` again upgrades them. The upgrade is one-way: 0.0.1 reports every upgraded entry as changed, so upgrade every machine and CI job that checks a repository together.

### Agent guard
- Quoted heredocs (`<<'EOF'`, `<<"EOF"`, `<<\EOF`) are read as data, so a script or commit message that mentions `axiomata lock` is no longer denied. Unquoted heredocs are still checked for `$(...)` and backticks, because the shell runs those. A `<<` in a comment or in arithmetic (`$((1<<2))`, `((...))`, `$[...]`) doesn't start a heredoc, and a heredoc that never ends is checked as commands, so a misread can only make the guard stricter.

### Known limitations
- The lock covers helpers in the check's own file only. Helpers in other files or crates are not hashed.

## [0.0.1] - 2026-12-02

The first release: axioms as code, checked with derived evidence, guarded for agents, and used on Axiomata itself.

### Axioms and checks
- `axioms!` declares assumptions and invariants in Rust: prose statement (the doc comment), optional formal statement, rationale, state, origin and dependencies.
- `#[example]`, `#[property]` (proptest) and `#[proof]` (Kani) tag checks by real path, so a check naming a missing axiom doesn't compile.
- Tier is derived from the strongest passing check (example < property < proof). Status is computed: holds, failing, assumed, unchecked, unverified, retired. Axioms depending on a failing one are flagged at risk.

### The `axiomata` command
- `axiomata check` runs every check (and Kani, when installed) and reports per axiom. At a workspace root it covers every member; `-p` picks members. `--json` prints the manifest; `-v` shows every check.
- `axiomata lock` approves locked axioms by hashing their definitions and checks into each package's `axiomata.lock`. Any later change fails `check` until approved again. Check hashes ignore formatting, comments and trailing commas.
- `axiomata explain <ID>` shows one axiom in full.
- Writes `.axiomata/manifest.json`, format version 1 ([docs/manifest.md](docs/manifest.md)).

### Agents
- `axiomata hook pre-tool-use` and `axiomata hook stop` for Claude Code: agents can't run `axiomata lock`, write a lockfile or install Axiomata, and can't finish while `axiomata check` fails.
- `CLAUDE.md` workflow guide for agents.

### Self-hosting
- Axiomata's own rules are axioms (CORE-1 to CORE-10, GUARD-1 to GUARD-5, KANI-1, HASH-1, STYLE-1, STYLE-2), mostly checked as properties.
- Worked example: a double-entry ledger, with LEDGER-1 proved by Kani.

### Known limitations
- The lock hashes each check's function, but not the generators, constants and helpers it uses, so weakening those doesn't trip the lock.
- The agent guard reads shell commands as a shell splits them; a script written to a file and then run is out of its sight.
- Evidence kinds are example, property and proof; whole-codebase scans (such as STYLE-1) are recorded as examples.

[0.1.0]: https://github.com/Axiomatic-Development/axiomata/compare/v0.0.1...v0.1.0
[0.0.1]: https://github.com/Axiomatic-Development/axiomata/releases/tag/v0.0.1
