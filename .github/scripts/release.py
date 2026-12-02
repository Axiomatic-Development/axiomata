#!/usr/bin/env python3
"""Release helpers for the Axiomata repository. Standard library only.

Subcommands:
  next-version [--version X]   Print the next version, inferred from trailers since the last tag.
  untrailed                    List pull-request commits since the last tag that lack a Changelog trailer.
  bump VERSION                 Set the workspace version in Cargo.toml.
  changelog VERSION DRAFT      Put a git-cliff draft under a new version heading in CHANGELOG.md.
  notes VERSION [--report F]   Print the GitHub release notes for VERSION.
  axiom-report PREV CUR        Compare two manifest.json files (PREV may be missing) as Markdown.
  check-pr                     Check a pull request's branch and trailers (reads PR_* env vars).

Trailers are described in CONTRIBUTING.md.
"""

import argparse
import datetime
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REPO_URL = "https://github.com/Axiomatic-Development/axiomata"
CATEGORIES = ("added", "changed", "deprecated", "removed", "fixed", "security", "none")
CHANGELOG_RE = re.compile(r"^Changelog:[ \t]*(\S+)[ \t]*$", re.M | re.I)
AXIOMS_RE = re.compile(r"^Axioms:[ \t]*(.*?)[ \t]*$", re.M | re.I)
BREAKING_RE = re.compile(r"^Breaking:[ \t]*(.*?)[ \t]*$", re.M | re.I)
AXIOM_ID_RE = re.compile(r"^[A-Z][A-Z0-9]*-[0-9]+$")
VERSION_RE = re.compile(r"^(\d+)\.(\d+)\.(\d+)$")
PR_SUBJECT_RE = re.compile(r"\(#\d+\)$")
TIERS = {None: 0, "example": 1, "property": 2, "proof": 3}


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout


def fail(message):
    print(f"error: {message}", file=sys.stderr)
    sys.exit(1)


def last_tag():
    try:
        return git("describe", "--tags", "--abbrev=0", "--match", "v[0-9]*").strip()
    except subprocess.CalledProcessError:
        return None


def commits_since(tag):
    """(subject, message) for each commit after `tag`, skipping release and merge commits."""
    span = f"{tag}..HEAD" if tag else "HEAD"
    out = git("log", span, "--format=%B%x1e")
    commits = []
    for message in out.split("\x1e"):
        message = message.strip()
        if not message:
            continue
        subject = message.splitlines()[0]
        if subject.startswith(("Release v", "Merge ")):
            continue
        commits.append((subject, message))
    return commits


def workspace_version():
    text = (ROOT / "Cargo.toml").read_text()
    section = re.search(r"^\[workspace\.package\]\n(.*?)(?=^\[|\Z)", text, re.M | re.S)
    if not section:
        fail("no [workspace.package] in Cargo.toml")
    found = re.search(r'^version = "([^"]+)"', section.group(1), re.M)
    if not found:
        fail("no version in [workspace.package]")
    return found.group(1)


def parse_version(text):
    found = VERSION_RE.match(text)
    if not found:
        fail(f"'{text}' is not a MAJOR.MINOR.PATCH version")
    return tuple(int(part) for part in found.groups())


def infer_level(commits):
    """'major', 'minor', 'patch' or None, from the trailers of `commits`."""
    level = None
    rank = {None: 0, "patch": 1, "minor": 2, "major": 3}
    for _, message in commits:
        categories = [c.lower() for c in CHANGELOG_RE.findall(message)]
        if BREAKING_RE.search(message) or "removed" in categories:
            found = "major"
        elif "added" in categories or "deprecated" in categories:
            found = "minor"
        elif any(c != "none" for c in categories):
            found = "patch"
        else:
            found = None
        if rank[found] > rank[level]:
            level = found
    return level


def bump(current, level):
    major, minor, patch = current
    if major == 0:
        level = {"major": "minor", "minor": "patch", "patch": "patch"}[level]
        if level == "minor":
            return (0, minor + 1, 0)
        return (0, minor, patch + 1)
    if level == "major":
        return (major + 1, 0, 0)
    if level == "minor":
        return (major, minor + 1, 0)
    return (major, minor, patch + 1)


def cmd_next_version(args):
    current = parse_version(workspace_version())
    if args.version:
        wanted = parse_version(args.version.lstrip("v"))
        if wanted <= current:
            fail(f"{args.version} is not newer than {'.'.join(map(str, current))}")
        print(".".join(map(str, wanted)))
        return
    level = infer_level(commits_since(last_tag()))
    if level is None:
        fail("no commit since the last tag has a Changelog trailer other than none; give a version to release anyway")
    print(".".join(map(str, bump(current, level))))


def cmd_untrailed(_args):
    for subject, message in commits_since(last_tag()):
        if PR_SUBJECT_RE.search(subject) and not CHANGELOG_RE.search(message):
            print(f"- {subject}")


def cmd_bump(args):
    new = args.version
    parse_version(new)
    old = workspace_version()
    path = ROOT / "Cargo.toml"
    lines = path.read_text().splitlines(keepends=True)
    in_package = False
    changed = 0
    for i, line in enumerate(lines):
        if line.startswith("["):
            in_package = line.strip() == "[workspace.package]"
        is_package_version = in_package and line.startswith("version = ")
        is_internal_dep = 'path = "' in line and f'version = "{old}"' in line
        if is_package_version or is_internal_dep:
            lines[i] = line.replace(f'"{old}"', f'"{new}"', 1)
            changed += 1
    path.write_text("".join(lines))
    print(f"Cargo.toml: {old} -> {new} ({changed} lines)")


def cmd_changelog(args):
    version = args.version
    draft = Path(args.draft).read_text().strip()
    date = args.date or datetime.date.today().isoformat()
    path = ROOT / "CHANGELOG.md"
    text = path.read_text()
    if f"## [{version}]" in text:
        fail(f"CHANGELOG.md already has a section for {version}")

    unreleased = re.search(r"^## \[Unreleased\][^\n]*\n(.*?)(?=^## \[|^\[[^\]]+\]: |\Z)", text, re.M | re.S)
    kept = unreleased.group(1).strip() if unreleased else ""
    body = "\n\n".join(part for part in (kept, draft) if part)
    if not body:
        fail("nothing to put in the changelog: no draft entries and no [Unreleased] section")
    section = f"## [{version}] - {date}\n\n{body}\n\n"

    if unreleased:
        text = text[: unreleased.start()] + section + text[unreleased.end() :]
    else:
        first = re.search(r"^## \[", text, re.M)
        at = first.start() if first else len(text)
        text = text[:at] + section + text[at:]

    text = re.sub(r"^\[Unreleased\]: .*\n", "", text, flags=re.M)
    previous = last_tag()
    target = f"{REPO_URL}/compare/{previous}...v{version}" if previous else f"{REPO_URL}/releases/tag/v{version}"
    link = f"[{version}]: {target}\n"
    first_link = re.search(r"^\[[^\]]+\]: ", text, re.M)
    if first_link:
        text = text[: first_link.start()] + link + text[first_link.start() :]
    else:
        text = text.rstrip("\n") + "\n\n" + link
    path.write_text(text)
    print(f"CHANGELOG.md: added {version}")


def changelog_section(version):
    text = (ROOT / "CHANGELOG.md").read_text()
    found = re.search(
        rf"^## \[{re.escape(version)}\][^\n]*\n(.*?)(?=^## \[|^\[[^\]]+\]: |\Z)", text, re.M | re.S
    )
    if not found or not found.group(1).strip():
        fail(f"CHANGELOG.md has no section for {version}")
    return found.group(1).strip()


def cmd_notes(args):
    version = args.version
    parts = ["## What's changed", changelog_section(version)]
    if args.report:
        report = Path(args.report).read_text().strip()
        if report:
            parts.append(report)
    previous = args.previous or last_tag()
    if previous and previous != f"v{version}":
        parts.append(f"**Full changelog**: {REPO_URL}/compare/{previous}...v{version}")
    print("\n\n".join(parts))


def load_manifest(path):
    if not path or not Path(path).is_file():
        return None
    with open(path) as handle:
        data = json.load(handle)
    return {axiom["id"]: axiom for axiom in data.get("axioms", [])}, data.get("summary", {})


def first_sentence(text):
    text = " ".join((text or "").split())
    found = re.match(r"(.+?[.!?])(\s|$)", text)
    return found.group(1) if found else text


def describe(axiom):
    if axiom["status"] == "holds" and axiom.get("tier"):
        evidence = f"holds by {axiom['tier']}"
    else:
        evidence = axiom["status"]
    return f"{axiom['kind']}, {axiom['state']}, {evidence}"


def summary_line(summary):
    order = ("holds", "failing", "assumed", "unchecked", "unverified", "retired")
    label = {"holds": "hold"}
    return " · ".join(f"{summary[key]} {label.get(key, key)}" for key in order if summary.get(key))


def cmd_axiom_report(args):
    current = load_manifest(args.current)
    if current is None:
        fail(f"no manifest at {args.current}")
    axioms, summary = current
    previous = load_manifest(args.previous)
    label = args.previous_label or "the last release"
    out = ["## Axioms", ""]

    if previous is None:
        out.append(f"**{summary.get('axioms', len(axioms))} axioms**: {summary_line(summary)}.")
        out.append("")
        out.append("<details><summary>Every axiom</summary>")
        out.append("")
        out.append("| Axiom | Package | State | Status |")
        out.append("|---|---|---|---|")
        for axiom in axioms.values():
            status = describe(axiom).split(", ", 2)[2]
            out.append(f"| **{axiom['id']}** | {axiom['package']} | {axiom['state']} | {status} |")
        out.append("")
        out.append("</details>")
        print("\n".join(out))
        return

    old, old_summary = previous
    delta = summary.get("axioms", len(axioms)) - old_summary.get("axioms", len(old))
    change = f" ({delta:+d} since {label})" if delta else ""
    out.append(f"**{summary.get('axioms', len(axioms))} axioms**{change}: {summary_line(summary)}.")

    added = [a for i, a in axioms.items() if i not in old]
    removed = [a for i, a in old.items() if i not in axioms]
    states, stronger, weaker, statuses, relocked = [], [], [], [], []
    for axiom_id, axiom in axioms.items():
        before = old.get(axiom_id)
        if before is None:
            continue
        if before["state"] != axiom["state"]:
            states.append(f"- **{axiom_id}**: {before['state']} → {axiom['state']}")
        if TIERS.get(axiom.get("tier"), 0) > TIERS.get(before.get("tier"), 0):
            stronger.append(f"- **{axiom_id}**: {before.get('tier') or 'none'} → {axiom['tier']}")
        elif TIERS.get(axiom.get("tier"), 0) < TIERS.get(before.get("tier"), 0):
            weaker.append(f"- **{axiom_id}**: {before.get('tier')} → {axiom.get('tier') or 'none'}")
        if before["status"] != axiom["status"]:
            statuses.append(f"- **{axiom_id}**: {before['status']} → {axiom['status']}")
        if (
            before["state"] == "locked"
            and axiom["state"] == "locked"
            and before.get("definition_hash") != axiom.get("definition_hash")
        ):
            relocked.append(f"- **{axiom_id}**: {first_sentence(axiom['statement'])}")

    sections = [
        ("New", [f"- **{a['id']}** ({describe(a)}): {first_sentence(a['statement'])}" for a in added]),
        ("State changes", states),
        ("Stronger evidence", stronger),
        ("Weaker evidence", weaker),
        ("Status changes", statuses),
        ("Locked axioms changed and re-approved", relocked),
        ("Removed", [f"- **{a['id']}**: {first_sentence(a['statement'])}" for a in removed]),
    ]
    shown = False
    for title, items in sections:
        if items:
            out += ["", f"### {title}", "", *items]
            shown = True
    if not shown:
        out += ["", f"No axiom changed since {label}."]
    print("\n".join(out))


def cmd_check_pr(_args):
    base = os.environ.get("PR_BASE", "")
    head = os.environ.get("PR_HEAD", "")
    body = os.environ.get("PR_BODY", "") or ""
    author = os.environ.get("PR_AUTHOR", "")
    errors, warnings = [], []
    bot = author.endswith("[bot]")

    if base == "develop":
        allowed = ("feature/", "fix/", "chore/", "docs/", "ci/", "refactor/", "test/", "perf/", "dependabot/")
        if head != "master" and not head.startswith(allowed):
            errors.append(f"branch '{head}' should start with one of: {', '.join(allowed)}")
        needs_trailer = head != "master" and not bot
    elif base == "master":
        if not re.match(r"^release/v\d+\.\d+\.\d+$", head) and not head.startswith("hotfix/"):
            errors.append(f"only release/vX.Y.Z and hotfix/* branches merge into master, not '{head}'")
        needs_trailer = head.startswith("hotfix/")
    else:
        needs_trailer = False

    categories = CHANGELOG_RE.findall(body)
    if needs_trailer and not categories:
        errors.append(
            "the description needs a `Changelog:` trailer line, one of: " + ", ".join(CATEGORIES)
        )
    if len(categories) > 1:
        errors.append("the description has more than one `Changelog:` trailer; split the pull request or pick one")
    for category in categories:
        if category.lower() not in CATEGORIES:
            errors.append(f"`Changelog: {category}` is not one of: {', '.join(CATEGORIES)}")

    for value in AXIOMS_RE.findall(body):
        if value.lower() in ("", "none"):
            continue
        for axiom_id in (part.strip() for part in value.split(",")):
            if not AXIOM_ID_RE.match(axiom_id):
                errors.append(f"`{axiom_id}` in the Axioms trailer is not an axiom ID like CORE-11")
                continue
            found = subprocess.run(
                ["git", "grep", "-q", "-w", axiom_id.replace("-", "_"), "--", "*.rs"], cwd=ROOT, check=False
            )
            if found.returncode != 0:
                warnings.append(f"{axiom_id} isn't mentioned in any Rust file")

    if BREAKING_RE.search(body) and [c.lower() for c in categories] == ["none"]:
        errors.append("a change with a `Breaking:` trailer needs a Changelog category other than none")

    for warning in warnings:
        print(f"::warning::{warning}")
    for error in errors:
        print(f"::error::{error}")
    if errors:
        sys.exit(1)
    print("Branch and trailers look right.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("next-version")
    p.add_argument("--version", default="")
    p.set_defaults(func=cmd_next_version)
    p = sub.add_parser("untrailed")
    p.set_defaults(func=cmd_untrailed)
    p = sub.add_parser("bump")
    p.add_argument("version")
    p.set_defaults(func=cmd_bump)
    p = sub.add_parser("changelog")
    p.add_argument("version")
    p.add_argument("draft")
    p.add_argument("--date", default="")
    p.set_defaults(func=cmd_changelog)
    p = sub.add_parser("notes")
    p.add_argument("version")
    p.add_argument("--report", default="")
    p.add_argument("--previous", default="")
    p.set_defaults(func=cmd_notes)
    p = sub.add_parser("axiom-report")
    p.add_argument("previous")
    p.add_argument("current")
    p.add_argument("--previous-label", default="")
    p.set_defaults(func=cmd_axiom_report)
    p = sub.add_parser("check-pr")
    p.set_defaults(func=cmd_check_pr)
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
