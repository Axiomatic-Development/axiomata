#!/usr/bin/env bash
# Applies the repository's GitHub settings: merge options, labels, Actions permissions,
# security features and the rulesets in .github/rulesets. Safe to run again; it updates
# what exists. Needs `gh` signed in as a repository admin, and a public repository (or a
# paid plan) for rulesets.
set -euo pipefail

repo="${1:-Axiomatic-Development/axiomata}"
root="$(git rev-parse --show-toplevel)"

echo "Merge options and metadata"
gh api -X PATCH "repos/$repo" --silent \
  -F allow_squash_merge=true -F allow_merge_commit=true -F allow_rebase_merge=false \
  -F allow_auto_merge=true -F delete_branch_on_merge=true -F allow_update_branch=true \
  -f squash_merge_commit_title=PR_TITLE -f squash_merge_commit_message=PR_BODY \
  -f merge_commit_title=PR_TITLE -f merge_commit_message=PR_BODY \
  -F has_wiki=false -F has_projects=false -F has_discussions=true \
  -f description="Axiom-driven development: state what must be true as axioms in Rust, and prove them with Verus or check them with examples and properties." \
  -f default_branch=master
gh repo edit "$repo" --add-topic rust,formal-verification,verus,property-based-testing,ai-agents,invariants,claude-code --remove-topic kani >/dev/null

echo "Labels"
gh label create release --repo "$repo" --color 5319E7 --description "Release pull requests" --force
gh label create dependencies --repo "$repo" --color 0366D6 --description "Dependency updates" --force
gh label create axiom --repo "$repo" --color FBCA04 --description "Proposes or changes an axiom" --force

echo "Actions may open pull requests (the release pull request)"
if ! gh api -X PUT "repos/$repo/actions/permissions/workflow" --silent \
  -f default_workflow_permissions=read -F can_approve_pull_request_reviews=true; then
  echo "  warning: allow it for the organization first (Settings > Actions > General > Workflow permissions), then run this again" >&2
fi

echo "Security features"
gh api -X PUT "repos/$repo/private-vulnerability-reporting" --silent
gh api -X PUT "repos/$repo/vulnerability-alerts" --silent
gh api -X PUT "repos/$repo/automated-security-fixes" --silent

echo "Release environment (only jobs on master get its secrets)"
gh api -X PUT "repos/$repo/environments/release" --silent --input - <<'JSON'
{"deployment_branch_policy": {"protected_branches": false, "custom_branch_policies": true}}
JSON
if ! gh api "repos/$repo/environments/release/deployment-branch-policies" --jq '.branch_policies[].name' | grep -qx master; then
  gh api -X POST "repos/$repo/environments/release/deployment-branch-policies" --silent -f name=master -f type=branch
fi
if ! gh secret list --repo "$repo" --env release | grep -q '^DEPLOY_KEY'; then
  echo "  warning: no DEPLOY_KEY in the release environment; run .github/scripts/setup-deploy-key.sh" >&2
fi

echo "Rulesets"
existing="$(gh api "repos/$repo/rulesets" --jq '.[] | "\(.id)\t\(.name)"')"
for file in "$root"/.github/rulesets/*.json; do
  name="$(jq -r .name "$file")"
  id="$(printf '%s\n' "$existing" | awk -F'\t' -v n="$name" '$2 == n { print $1 }')"
  if [ -n "$id" ]; then
    gh api -X PUT "repos/$repo/rulesets/$id" --input "$file" --silent
    echo "  updated: $name"
  else
    gh api -X POST "repos/$repo/rulesets" --input "$file" --silent
    echo "  created: $name"
  fi
done
