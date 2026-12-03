# Manifest format, version 1

`axiomata check` writes `.axiomata/manifest.json` at the root of what it checked (a package, or the workspace root). `axiomata check --json` prints the same document. Tools that show or act on axioms (the IDE, CI, agents) read this file and nothing else.

Fields may be added within a version. Removing or changing the meaning of a field raises `version`.

## Top level

| Field | Type | Meaning |
|---|---|---|
| `version` | number | Format version: `1`. |
| `scope` | string | `"workspace"`, or the package name for a single-package run. |
| `packages` | string[] | Packages the run covered. |
| `summary` | object | Counts: `axioms`, `holds`, `failing`, `assumed`, `unchecked`, `unverified`, `retired`. |
| `axioms` | Axiom[] | Every axiom, sorted by package, assumptions first, then ID. |
| `lock` | object | `ok` (bool), `violations` (string[]), `notes` (string[]). |
| `problems` | string[] | Anything else worth knowing. Those starting `duplicate axiom ID` fail the run. |

## Axiom

Declared by people (from the `axioms!` block):

| Field | Type | Meaning |
|---|---|---|
| `id` | string | Unique across the workspace, e.g. `LEDGER-1`. |
| `kind` | string | `assumption` or `invariant`. |
| `state` | string | `proposed`, `accepted`, `locked` or `retired`. |
| `origin` | string | `human` or `agent`. |
| `statement` | string | The prose statement (the doc comment). |
| `formal` | string or null | Formal statement, for display. Not executed. |
| `why` | string or null | Rationale. |
| `depends` | string[] | IDs this axiom relies on. |
| `file`, `line` | string, number | Where it's declared. |
| `module` | string | Module path of its `axioms!` block. |
| `package` | string | Cargo package. |

Computed on every run:

| Field | Type | Meaning |
|---|---|---|
| `status` | string | `holds`, `failing`, `assumed`, `unchecked`, `unverified` or `retired`. |
| `tier` | string or null | Strongest passing evidence: `example`, `property` or `proof`. |
| `checks` | Check[] | Its checks, strongest tier first. |
| `at_risk_from` | string[] | Failing axioms reachable through `depends`. |
| `dependents` | string[] | Axioms that depend on this one directly. |
| `definition_hash` | string | What `axiomata.lock` compares for a locked axiom. |

## Check

| Field | Type | Meaning |
|---|---|---|
| `axiom` | string | The axiom it supports. |
| `check` | string | Function name. |
| `module` | string | Module path; `module::check` identifies it. |
| `tier` | string | `example`, `property` or `proof`. |
| `status` | string | `passed`, `failed` or `not_run` (a proof Kani didn't run). |
| `message` | string or null | Failure message, e.g. proptest's minimal failing input. |
| `file`, `line` | string, number | Where it's defined. |
| `hash` | string | Hash of its meaning (see HASH-1), compared for locked axioms. |
| `deps` | string | Hashes of what it uses, as `own-file:other-files`: what it reaches in its own file (HASH-2), then the test code it reaches in other files of its crate (HASH-3). Compared for locked axioms. |
