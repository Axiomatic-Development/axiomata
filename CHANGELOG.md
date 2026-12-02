# Changelog

All notable changes are recorded here. Versions follow [Semantic Versioning](https://semver.org); before 1.0, any release may change things.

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

[0.0.1]: https://github.com/Axiomatic-Development/axiomata/releases/tag/v0.0.1
