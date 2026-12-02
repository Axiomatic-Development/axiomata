#!/usr/bin/env bash
# Creates (or rotates) the deploy key the Back-merge workflow pushes to develop with.
# The public half is added to the repository with write access; the private half is
# stored as the DEPLOY_KEY secret of the `release` environment, which only jobs running
# on master can use. The develop ruleset lets deploy keys bypass it, so this key is the
# one way to push to develop without a pull request. The private key never leaves a
# temporary directory that is removed on exit. Needs deploy keys allowed by the
# organization, and `gh` signed in as a repository admin.
set -euo pipefail

repo="${1:-Axiomatic-Development/axiomata}"
title="Release workflow: back-merge into develop"
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT

ssh-keygen -q -t ed25519 -N "" -C "axiomata release back-merge" -f "$dir/key"

for id in $(gh api "repos/$repo/keys" --jq ".[] | select(.title == \"$title\") | .id"); do
  gh api -X DELETE "repos/$repo/keys/$id" --silent
  echo "Removed the old deploy key $id"
done
gh repo deploy-key add "$dir/key.pub" --repo "$repo" --allow-write --title "$title"
gh secret set DEPLOY_KEY --repo "$repo" --env release <"$dir/key"
echo "Deploy key added; DEPLOY_KEY set in the release environment."
