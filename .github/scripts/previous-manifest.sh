#!/usr/bin/env bash
# Writes the axiom manifest of release TAG to OUT, for the release notes' axiom report.
# Uses the release's axiomata-manifest.json asset when it has one; otherwise checks out
# the tag in a worktree and runs that version's `axiomata check --json`.
# It builds into its own target directory: sharing one with the current tree would let
# Cargo reuse the old build for the current sources.
# Leaves OUT absent (and exits 0) when neither works, so the report falls back to a baseline.
set -euo pipefail

tag="$1"
out="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"
root="$(git rev-parse --show-toplevel)"
rm -f "$out"

if gh release download "$tag" --pattern axiomata-manifest.json --output "$out" --clobber 2>/dev/null; then
  echo "Manifest for $tag: from the release"
  exit 0
fi

dir="$(mktemp -d)"
git -C "$root" worktree add --detach "$dir" "$tag" >/dev/null 2>&1
(cd "$dir" && CARGO_TARGET_DIR="$root/target/previous-release" cargo run -q -p axiomata-cli -- check --json >"$out" 2>/dev/null) || true
git -C "$root" worktree remove --force "$dir"

if python3 -c 'import json, sys; json.load(open(sys.argv[1]))["axioms"]' "$out" 2>/dev/null; then
  echo "Manifest for $tag: built from the tag"
else
  echo "No manifest for $tag; the axiom report will be a baseline" >&2
  rm -f "$out"
fi
