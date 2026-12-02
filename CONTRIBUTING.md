# Contributing to Axiomata

Thanks for helping. Axiomata checks itself: what must be true of it is written as axioms in `axioms!` blocks, and `axiomata check` says whether they hold. [CLAUDE.md](CLAUDE.md) describes the working loop. It applies to people as much as to agents.

## Before you open a pull request

```sh
cargo fmt --all
cargo clippy --workspace --all-targets -- -D warnings
cargo run -q -p axiomata-cli -- check      # or `axiomata check`; must exit 0
```

- Never weaken an axiom or a check to make it pass. If an axiom looks wrong, say so in the pull request.
- New rules start as axioms with `state: proposed`. A maintainer accepts or locks them.
- Changing a locked axiom or its checks fails `axiomata check` until a maintainer approves it with `axiomata lock`. Make the change, say why in the description, and a maintainer will commit the new lockfile.

## Branches

```text
feature/*  fix/*  chore/*  docs/*  ci/* ...
        │  squash-merged
        ▼
     develop ──── release/vX.Y.Z ──── master ── tag vX.Y.Z, GitHub release
        ▲              merge commit        │
        └──── merged back by the Back-merge workflow
```

- **develop** is where work happens: every change lands there through a pull request from a short-lived branch named `feature/…`, `fix/…`, `chore/…`, `docs/…`, `ci/…`, `refactor/…`, `test/…` or `perf/…`.
- Pull requests into develop are **squash-merged**; it's the only merge method develop allows. The pull request's title becomes the commit subject and its description the commit body, trailers included. The title should say what changes, in the imperative ("Lock what a check's helpers use").
- **master** is the default branch, so the repository page and `git clone` show the latest release. It only moves when a release (or a hotfix) is merged, always with a merge commit. Open pull requests against develop, not master.
- Both branches require CI to pass and changes to come through pull requests. The one exception is the Back-merge workflow, which pushes master's release commits into develop with a deploy key that only release jobs on master can use.

## Changelog trailers

The description of every pull request into develop ends with trailers, which the changelog and the version number are built from:

```text
Lock what a check's helpers use, so editing a generator trips the lock.

Changelog: changed
Axioms: CORE-11, HASH-2
Breaking: lockfiles written by 0.0.1 must be re-approved with `axiomata lock`.
```

| Trailer | Required | Values |
|---|---|---|
| `Changelog:` | yes | `added`, `changed`, `deprecated`, `removed`, `fixed`, `security` ([Keep a Changelog](https://keepachangelog.com) categories), or `none` for changes users won't notice (CI, refactors, tests) |
| `Axioms:` | no | Axiom IDs the change makes hold, adds or changes, comma-separated, or `none` |
| `Breaking:` | no | What breaks and how to migrate, in one line. Listed under "Breaking changes" in the release notes |

The "Branch and trailers" check fails a pull request without a valid `Changelog:` trailer. Dependabot's pull requests are exempt.

## Releases

Maintainers cut releases from GitHub's Actions tab:

1. Run **Prepare release** with "Use workflow from" set to `develop`. Leave the version blank to infer it from the trailers since the last tag:

   | Since the last release | Before 1.0 | From 1.0 |
   |---|---|---|
   | `Breaking:` or `Changelog: removed` | minor | major |
   | `added` or `deprecated` | patch | minor |
   | anything else but `none` | patch | patch |

2. The workflow opens a `Release vX.Y.Z` pull request into master. It bumps the version, drafts the `CHANGELOG.md` section with [git-cliff](https://git-cliff.org) (see [cliff.toml](cliff.toml)), and previews the release notes with an axiom report. The report compares this release's axioms with the last one's: new axioms, state changes, stronger or weaker evidence.
3. Edit `CHANGELOG.md` on the release branch until it reads well: merge related entries, add the context users need, and explain migrations.
4. Merge the pull request with a merge commit. The **Release** workflow then verifies the commit, builds the binaries, tags `vX.Y.Z`, publishes the GitHub release (notes from the changelog section plus the axiom report), then merges master back into develop. If that merge conflicts, the Back-merge run says how to resolve it on a `back-merge/vX.Y.Z` branch; run **Back-merge** from master again afterwards.

### Hotfixes

Branch `hotfix/…` from master and open a pull request into master, with trailers as above. Then run **Prepare release** with "Use workflow from" set to `master`, and continue from step 2.
