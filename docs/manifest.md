# Manifest format, version 2

`axiomata check` writes `.axiomata/manifest.json` at the root of what it checked (a package, or the workspace root). `axiomata check --json` prints the same document. Tools that show or act on axioms (the IDE, CI, agents) read this file and nothing else.

Fields may be added within a version. Removing or changing the meaning of a field raises `version`.

## Top level

| Field | Type | Meaning |
|---|---|---|
| `version` | number | Format version: `2`. Version 2 replaced the `example < property < proof` tiers with `tested < proven`, the `holds` status with `proven` and `tested`, and the check field `tier` with `kind`. |
| `passed` | bool | Whether the run passed, as its exit code says (CORE-16). |
| `require_verifier` | bool | Whether the run was made with `--require-verifier`, so a spec that wasn't checked fails it. |
| `scope` | string | `"workspace"`, or the package name for a single-package run. |
| `packages` | string[] | Packages the run covered. |
| `summary` | object | Counts: `axioms`, `proven`, `tested`, `failing`, `assumed`, `unchecked`, `unverified`, `retired`. |
| `axioms` | Axiom[] | Every axiom, sorted by package, assumptions first, then ID. |
| `lock` | object | `ok` (bool), `violations` (string[]), `notes` (string[]). |
| `problems` | string[] | Anything else worth knowing. Those starting `duplicate axiom ID` fail the run. |
| `specs_not_checked` | string[] | Paths (`module::check`) of the Verus checks of axioms that aren't retired that weren't run. With `require_verifier`, any of them fails the run. |

## Axiom

Declared by people (from the `axioms!` block):

| Field | Type | Meaning |
|---|---|---|
| `id` | string | Unique across the workspace, e.g. `LEDGER-1`. |
| `kind` | string | `assumption` or `invariant`. |
| `state` | string | `proposed`, `accepted`, `locked` or `retired`. |
| `origin` | string | `human` or `agent`. |
| `statement` | string | The prose statement (the doc comment). |
| `formal` | string or null | Formal statement, for display. The specs in `proven_by` are what is checked. |
| `why` | string or null | Rationale. |
| `depends` | string[] | IDs this axiom relies on. |
| `proven_by` | string[] | Invariants: Verus items whose specs state it, as paths from the crate root. |
| `trusts` | string[] | Assumptions: Verus items trusted without proof (`external_body`, `assume`, ...). |
| `file`, `line` | string, number | Where it's declared. |
| `module` | string | Module path of its `axioms!` block. |
| `package` | string | Cargo package. |

Computed on every run:

| Field | Type | Meaning |
|---|---|---|
| `status` | string | `proven`, `tested`, `failing`, `assumed`, `unchecked`, `unverified` or `retired`. |
| `tier` | string or null | Strongest passing evidence: `tested` (examples, properties) or `proven` (Verus). |
| `checks` | Check[] | Its checks, strongest tier first. |
| `at_risk_from` | string[] | Failing axioms reachable through `depends`. |
| `dependents` | string[] | Axioms that depend on this one directly. |
| `definition_hash` | string | What `axiomata.lock` compares for a locked axiom. |

## Check

| Field | Type | Meaning |
|---|---|---|
| `axiom` | string | The axiom it supports. |
| `check` | string | Function name, or for Verus and trust checks the item's path from the crate root. |
| `module` | string | Module path (the crate name, for Verus and trust checks); `module::check` identifies it. |
| `kind` | string | `example`, `property`, `verus` (a spec Verus checks) or `trust` (an item an assumption trusts). |
| `status` | string | `passed`, `failed`, `not_run` (Verus isn't installed, or doesn't match the `vstd` that `Cargo.lock` pins) or `trusted`. |
| `message` | string or null | Failure message, e.g. proptest's minimal failing input or Verus's errors. |
| `file`, `line` | string, number | Where it's defined. |
| `hash` | string | Hash of its meaning, compared for locked axioms: a test's code (HASH-1), a Verus item's spec and everything it reaches (VERUS-2), or a trusted item's whole code. |
| `deps` | string | Test checks: hashes of what it uses, as `own-file:other-files`: what it reaches in its own file (HASH-2), then the test code it reaches in other files of its crate (HASH-3). Empty for Verus and trust checks. Compared for locked axioms. |
