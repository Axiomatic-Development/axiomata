//! `axiomata diff`: which axioms a change affects, and how their status changed (CLI-3).

use crate::{Paint, git};
use axiomata_core::diff::{self as rules, AxiomChange, Change, Manifest};
use axiomata_core::model::Status;
use serde_json::json;
use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// One side of a diff: where its manifest came from, and the manifest.
struct Side {
    /// What the user named: a revision, `working tree`, or a manifest's path.
    label: String,
    /// The commit checked, for a revision.
    commit: Option<String>,
    manifest: Manifest,
}

/// What to compare.
enum Target {
    /// Two revisions, or a revision and the working tree when `head` is `None`.
    Revisions { base: String, head: Option<String> },
    /// Two manifests already written.
    Manifests { base: PathBuf, head: PathBuf },
}

pub fn run(args: &[String]) -> ExitCode {
    let mut json_out = false;
    let mut verbose = false;
    let mut scope_args: Vec<String> = Vec::new();
    let mut manifests: Option<(PathBuf, PathBuf)> = None;
    let mut range: Option<String> = None;
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "--json" => json_out = true,
            "-v" | "--verbose" => verbose = true,
            "--workspace" => scope_args.push(arg.clone()),
            "-p" | "--package" => match rest.next() {
                Some(name) => scope_args.extend([arg.clone(), name.clone()]),
                None => return usage_error(&format!("{arg} needs a package name")),
            },
            "--manifests" => match (rest.next(), rest.next()) {
                (Some(b), Some(h)) => manifests = Some((b.into(), h.into())),
                _ => return usage_error("--manifests needs two paths: the base, then the head"),
            },
            other if !other.starts_with('-') && range.is_none() => range = Some(other.into()),
            other => return usage_error(&format!("unknown argument `{other}`")),
        }
    }
    let target = match (range, manifests) {
        (Some(_), Some(_)) => {
            return usage_error("give a revision range or --manifests, not both");
        }
        (None, None) => {
            return usage_error("diff needs a revision range, e.g. `axiomata diff develop..HEAD`");
        }
        (None, Some((base, head))) => {
            if !scope_args.is_empty() {
                return usage_error(
                    "--manifests compares what they hold; -p and --workspace don't apply",
                );
            }
            Target::Manifests { base, head }
        }
        (Some(range), None) => match parse_range(&range) {
            Ok(t) => t,
            Err(e) => return usage_error(&e),
        },
    };

    let (base, head) = match sides(target, &scope_args, json_out) {
        Ok(sides) => sides,
        Err(e) => {
            eprintln!("axiomata: {e}");
            return ExitCode::from(2);
        }
    };
    let changes = rules::diff(&base.manifest.axioms, &head.manifest.axioms);
    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&to_json(&base, &head, &changes)).unwrap()
        );
    } else {
        print_diff(
            &base,
            &head,
            &changes,
            verbose,
            &Paint(std::io::stdout().is_terminal()),
        );
    }
    if changes.iter().any(|c| c.regressed) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn usage_error(message: &str) -> ExitCode {
    eprintln!(
        "axiomata: {message}\n\nUsage: axiomata diff <base>[..<head>|...<head>] [-p <name>] [--workspace] [--json] [-v]\n       axiomata diff --manifests <base.json> <head.json> [--json] [-v]"
    );
    ExitCode::from(2)
}

/// `a..b` compares `a` with `b`, `a...b` compares the merge base of `a` and `b` with `b`, and
/// a bare `a` compares `a` with the working tree.
fn parse_range(range: &str) -> Result<Target, String> {
    if let Some((a, b)) = range.split_once("...") {
        let (a, b) = (or_head(a), or_head(b));
        let base = git(Path::new("."), &["merge-base", a, b])
            .ok_or_else(|| format!("no merge base for {a} and {b}"))?;
        return Ok(Target::Revisions {
            base: base.trim().to_string(),
            head: Some(b.to_string()),
        });
    }
    if let Some((a, b)) = range.split_once("..") {
        return Ok(Target::Revisions {
            base: or_head(a).to_string(),
            head: Some(or_head(b).to_string()),
        });
    }
    Ok(Target::Revisions {
        base: range.to_string(),
        head: None,
    })
}

/// An empty end of a range means `HEAD`, as in git.
fn or_head(rev: &str) -> &str {
    if rev.is_empty() { "HEAD" } else { rev }
}

fn sides(target: Target, scope_args: &[String], quiet: bool) -> Result<(Side, Side), String> {
    match target {
        Target::Manifests { base, head } => Ok((read_manifest(&base)?, read_manifest(&head)?)),
        Target::Revisions { base, head } => {
            let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
            let root = git(&cwd, &["rev-parse", "--show-toplevel"])
                .map(|r| PathBuf::from(r.trim()))
                .ok_or("axiomata diff with revisions needs a git repository")?;
            let prefix = git(&cwd, &["rev-parse", "--show-prefix"]).unwrap_or_default();
            let check_rev = |rev: &str| -> Result<Side, String> {
                let commit = git(
                    &cwd,
                    &["rev-parse", "--verify", &format!("{rev}^{{commit}}")],
                )
                .map(|c| c.trim().to_string())
                .ok_or_else(|| format!("{rev} is not a commit"))?;
                if !quiet {
                    eprintln!(
                        "Checking {rev} ({}) in a worktree…",
                        &commit[..12.min(commit.len())]
                    );
                }
                let manifest = check_commit(&root, &commit, prefix.trim(), scope_args)
                    .map_err(|e| format!("could not check {rev}: {e}"))?;
                Ok(Side {
                    label: rev.to_string(),
                    commit: Some(commit),
                    manifest,
                })
            };
            let base = check_rev(&base)?;
            let head = match head {
                Some(rev) => check_rev(&rev)?,
                None => {
                    if !quiet {
                        eprintln!("Checking the working tree…");
                    }
                    Side {
                        label: "working tree".into(),
                        commit: None,
                        manifest: check_in(&cwd, scope_args, None)
                            .map_err(|e| format!("could not check the working tree: {e}"))?,
                    }
                }
            };
            Ok((base, head))
        }
    }
}

fn read_manifest(path: &Path) -> Result<Side, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    Ok(Side {
        label: path.display().to_string(),
        commit: None,
        manifest: rules::parse_manifest(&text).map_err(|e| format!("{}: {e}", path.display()))?,
    })
}

/// Checks `commit` in a detached worktree at `.axiomata/diff/worktree`, from the same
/// directory within the repository, and removes the worktree afterwards. The working tree and
/// its builds are untouched.
///
/// Every revision is checked at that one path, with its own target directory beside it, so
/// builds of dependencies carry over from one revision to the next. Sharing the working
/// tree's target directory would not be safe: cargo names a workspace member's build the
/// same wherever it lives, and a fresh checkout's newer timestamps make the worktree's build
/// look current for the working tree too.
fn check_commit(
    root: &Path,
    commit: &str,
    prefix: &str,
    scope_args: &[String],
) -> Result<Manifest, String> {
    let diff_dir = root.join(".axiomata").join("diff");
    let dir = diff_dir.join("worktree");
    remove_worktree(root, &dir);
    std::fs::create_dir_all(&diff_dir).map_err(|e| e.to_string())?;
    let added = Command::new("git")
        .args(["worktree", "add", "--detach", "--quiet"])
        .arg(&dir)
        .arg(commit)
        .current_dir(root)
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !added.status.success() {
        return Err(format!(
            "git worktree add failed: {}",
            String::from_utf8_lossy(&added.stderr).trim()
        ));
    }
    let result = check_in(
        &dir.join(prefix),
        scope_args,
        Some(&diff_dir.join("target")),
    );
    remove_worktree(root, &dir);
    result
}

fn remove_worktree(root: &Path, dir: &Path) {
    if dir.exists() {
        let _ = Command::new("git")
            .args(["worktree", "remove", "--force"])
            .arg(dir)
            .current_dir(root)
            .output();
        let _ = std::fs::remove_dir_all(dir);
    }
    let _ = Command::new("git")
        .args(["worktree", "prune"])
        .current_dir(root)
        .output();
}

/// Runs `axiomata check --json` in `dir`, building in `target_dir` if given, and reads the
/// manifest it prints. A failing run still gives a manifest; a run that couldn't judge
/// anything (exit 2) doesn't.
fn check_in(
    dir: &Path,
    scope_args: &[String],
    target_dir: Option<&Path>,
) -> Result<Manifest, String> {
    if !dir.is_dir() {
        return Err(format!("{} doesn't exist there", dir.display()));
    }
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("axiomata"));
    let mut command = Command::new(exe);
    command
        .args(["check", "--json"])
        .args(scope_args)
        .current_dir(dir);
    if let Some(t) = target_dir {
        command.env("CARGO_TARGET_DIR", t);
    }
    let out = command
        .output()
        .map_err(|e| format!("cannot run axiomata: {e}"))?;
    match out.status.code() {
        Some(0 | 1) => rules::parse_manifest(&String::from_utf8_lossy(&out.stdout)),
        _ => {
            let stderr = String::from_utf8_lossy(&out.stderr);
            let lines: Vec<&str> = stderr.lines().collect();
            Err(format!(
                "axiomata check couldn't judge it:\n{}",
                lines[lines.len().saturating_sub(20)..].join("\n")
            ))
        }
    }
}

fn to_json(base: &Side, head: &Side, changes: &[AxiomChange]) -> serde_json::Value {
    let side = |s: &Side| {
        json!({
            "label": s.label,
            "commit": s.commit,
            "passed": s.manifest.passed,
            "axioms": s.manifest.axioms.len(),
        })
    };
    let count = |change: Change| changes.iter().filter(|c| c.change == change).count();
    json!({
        "version": 1,
        "base": side(base),
        "head": side(head),
        "summary": {
            "regressed": changes.iter().filter(|c| c.regressed).count(),
            "changed": count(Change::Changed),
            "added": count(Change::Added),
            "removed": count(Change::Removed),
        },
        "axioms": changes,
    })
}

fn label(s: &Side) -> String {
    match &s.commit {
        Some(c) => format!("{} ({})", s.label, &c[..7.min(c.len())]),
        None => s.label.clone(),
    }
}

fn status_word(status: &Option<String>) -> String {
    match status.as_deref().and_then(Status::parse) {
        Some(s) => s.label().to_string(),
        None => status.clone().unwrap_or_else(|| "—".into()),
    }
}

fn paint_status(paint: &Paint, status: &Option<String>) -> String {
    let word = status_word(status);
    match status.as_deref().and_then(Status::parse) {
        Some(Status::Proven) => paint.green(&word),
        Some(Status::Tested) => paint.cyan(&word),
        Some(Status::Failing) => paint.red(&word),
        Some(Status::Unverified | Status::Unchecked) => paint.yellow(&word),
        _ => paint.dim(&word),
    }
}

/// What changed about an axiom present in both runs, beyond its status.
fn details(c: &AxiomChange) -> Vec<String> {
    let mut out = Vec::new();
    if c.definition_changed {
        out.push("definition changed".into());
    }
    if c.base_state != c.head_state {
        out.push(format!(
            "{} → {}",
            c.base_state.as_deref().unwrap_or("—"),
            c.head_state.as_deref().unwrap_or("—")
        ));
    }
    if c.base_status == c.head_status && c.base_tier != c.head_tier {
        out.push(format!(
            "tier {} → {}",
            c.base_tier.as_deref().unwrap_or("none"),
            c.head_tier.as_deref().unwrap_or("none")
        ));
    }
    for (change, word) in [
        ("added", "added"),
        ("removed", "removed"),
        ("changed", "changed"),
    ] {
        let n = c.checks.iter().filter(|k| k.change == change).count();
        if n > 0 {
            out.push(format!("{n} check(s) {word}"));
        }
    }
    out
}

fn print_diff(base: &Side, head: &Side, changes: &[AxiomChange], verbose: bool, paint: &Paint) {
    println!(
        "\n{}",
        paint.bold(&format!(
            "axiomata diff · {} → {}",
            label(base),
            label(head)
        ))
    );
    let id_w = changes.iter().map(|c| c.id.len()).max().unwrap_or(0);
    let group = |c: &AxiomChange| match c.change {
        _ if c.regressed => "Regressed",
        Change::Changed => "Changed",
        Change::Added => "Added",
        Change::Removed => "Removed",
    };
    for title in ["Regressed", "Changed", "Added", "Removed"] {
        let members: Vec<&AxiomChange> = changes.iter().filter(|c| group(c) == title).collect();
        if members.is_empty() {
            continue;
        }
        let heading = if title == "Regressed" {
            paint.red(title)
        } else {
            paint.bold(title)
        };
        println!("\n {heading}");
        for c in members {
            let status = match c.change {
                Change::Changed if c.base_status != c.head_status => format!(
                    "{} → {}",
                    paint_status(paint, &c.base_status),
                    paint_status(paint, &c.head_status)
                ),
                Change::Changed | Change::Added => paint_status(paint, &c.head_status),
                Change::Removed => paint_status(paint, &c.base_status),
            };
            let state = match c.change {
                Change::Added => c.head_state.clone().unwrap_or_default(),
                Change::Removed => c.base_state.clone().unwrap_or_default(),
                Change::Changed => String::new(),
            };
            let mut extra = match c.change {
                Change::Changed => details(c),
                Change::Added | Change::Removed => Vec::new(),
            };
            if !state.is_empty() {
                extra.insert(0, state);
            }
            println!(
                "  {:id_w$}  {status}  {}",
                c.id,
                paint.dim(&extra.join(" · "))
            );
            if verbose {
                println!("  {:id_w$}  {}", "", paint.dim(&c.statement));
                for k in &c.checks {
                    let outcome = match (&k.base_status, &k.head_status) {
                        (Some(b), Some(h)) if b != h => format!("{b} → {h}"),
                        (_, Some(h)) => h.clone(),
                        (Some(b), None) => b.clone(),
                        (None, None) => String::new(),
                    };
                    let mark = match k.change.as_str() {
                        "added" => "+",
                        "removed" => "-",
                        _ => "~",
                    };
                    let code = if k.change == "changed" && k.code_changed {
                        " (code changed)"
                    } else {
                        ""
                    };
                    println!(
                        "  {:id_w$}    {mark} {:8} {}  {}",
                        "",
                        k.kind,
                        k.path,
                        paint.dim(&format!("{outcome}{code}"))
                    );
                }
            }
        }
    }

    let regressed = changes.iter().filter(|c| c.regressed).count();
    let count = |change: Change| changes.iter().filter(|c| c.change == change).count();
    let mut parts = Vec::new();
    for (n, word) in [
        (regressed, "regressed"),
        (count(Change::Changed) - regressed, "changed"),
        (count(Change::Added), "added"),
        (count(Change::Removed), "removed"),
    ] {
        if n > 0 {
            parts.push(format!("{n} {word}"));
        }
    }
    let run = |s: &Side| {
        format!(
            "{} axioms, {}",
            s.manifest.axioms.len(),
            if s.manifest.passed {
                "passed"
            } else {
                "failed"
            }
        )
    };
    println!();
    if changes.is_empty() {
        println!("No axiom changed.");
    } else {
        println!("{} axiom(s) affected: {}", changes.len(), parts.join(" · "));
    }
    println!(
        "{}",
        paint.dim(&format!("Base: {}. Head: {}.", run(base), run(head)))
    );
}
