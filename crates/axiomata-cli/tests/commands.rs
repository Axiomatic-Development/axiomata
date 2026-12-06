//! Axioms about the `axiomata` command as a whole, checked by running the built binary on
//! small fixture workspaces written at run time.

use axiomata_core::{CORE_16, DIFF_1, DIFF_2, DIFF_3};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

axiomata::axioms! {
    /// `axiomata check` exits 0 when the run passes and 1 when it fails: an axiom is failing,
    /// a problem is fatal (such as a duplicate ID), a locked axiom changed without approval, or,
    /// with `--require-verifier`, a spec wasn't checked. It exits 2 when nothing could be
    /// judged: the code doesn't compile, no axioms are declared, or an option is unknown.
    pub CLI_1: invariant {
        state: proposed,
        origin: agent,
        depends: [CORE_16],
        why: "CI, releases and the stop hook act on the exit code alone. CORE-16 proves the decision; this checks that the binary reports it, and keeps 'failed' apart from 'couldn't run'.",
    }

    /// The manifest agrees with the run: `axiomata check --json` prints what it writes to
    /// `.axiomata/manifest.json`, `passed` is true exactly when the exit code is 0, the summary
    /// counts the axioms by status, and the report's closing line gives the same counts.
    pub CLI_2: invariant {
        state: proposed,
        origin: agent,
        depends: [CLI_1],
        why: "Tools read the manifest, people read the report, and CI reads the exit code. If they disagree, one of them is lying about the run.",
    }

    /// `axiomata diff <base>..<head>` checks each revision in a temporary git worktree and
    /// lists the axioms DIFF-1 and DIFF-2 call added, removed or changed, marking those DIFF-3
    /// calls regressed; `axiomata diff <base>` compares with the working tree. The working tree
    /// and the repository's worktrees are left as they were. It exits 1 exactly when an axiom
    /// regressed, 0 when none did, and 2 when a side couldn't be checked or the arguments are
    /// wrong. `--json` gives the same diff as JSON.
    pub CLI_3: invariant {
        state: accepted,
        origin: agent,
        depends: [CLI_1, DIFF_1, DIFF_2, DIFF_3],
        why: "Review by axiom starts here: a pull request shown as its effect on axioms, and CI failing when it weakens one. The command has to check both sides the same way, without disturbing the work in progress it's run from.",
    }
}

/// The repository root, for path dependencies and the lockfile fixtures start from.
fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A fixture package named `name`, its own workspace, with `lib` as `src/lib.rs`. With
/// `verus`, it depends on `vstd` too.
fn fixture(name: &str, lib: &str, verus: bool) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("fixtures")
        .join(name);
    let _ = std::fs::remove_dir_all(dir.join("src"));
    let _ = std::fs::remove_dir_all(dir.join(".axiomata"));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let axiomata = repo().join("crates/axiomata");
    let vstd = if verus {
        "vstd = \"=0.0.0-2026-11-29-0413\"\n"
    } else {
        ""
    };
    let manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
         [dependencies]\naxiomata = {{ path = {:?} }}\n{vstd}\n[workspace]\n",
        axiomata.display().to_string()
    );
    std::fs::write(dir.join("Cargo.toml"), manifest).unwrap();
    if !dir.join("Cargo.lock").exists() {
        std::fs::copy(repo().join("Cargo.lock"), dir.join("Cargo.lock")).unwrap();
    }
    std::fs::write(dir.join("src/lib.rs"), lib).unwrap();
    dir
}

/// `PATH` without any directory holding Verus, so fixtures never run it.
fn path_without_verus() -> std::ffi::OsString {
    let path = std::env::var_os("PATH").unwrap_or_default();
    let kept: Vec<PathBuf> = std::env::split_paths(&path)
        .filter(|d| !d.join("cargo-verus").exists() && !d.join("verus").exists())
        .collect();
    std::env::join_paths(kept).unwrap()
}

/// What one `axiomata` run did.
struct Outcome {
    code: i32,
    stdout: String,
    stderr: String,
    /// `.axiomata/manifest.json` after the run, if it wrote one.
    manifest: Option<Value>,
}

fn axiomata(dir: &Path, args: &[&str]) -> Outcome {
    let out = Command::new(env!("CARGO_BIN_EXE_axiomata"))
        .args(args)
        .current_dir(dir)
        .env(
            "CARGO_TARGET_DIR",
            Path::new(env!("CARGO_TARGET_TMPDIR")).join("fixtures-target"),
        )
        .env("PATH", path_without_verus())
        .output()
        .expect("the axiomata binary runs");
    let manifest = std::fs::read_to_string(dir.join(".axiomata/manifest.json"))
        .ok()
        .map(|text| serde_json::from_str(&text).expect("the manifest is JSON"));
    Outcome {
        code: out.status.code().expect("axiomata exits with a code"),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        manifest,
    }
}

/// The counts on the report's closing line, `N axioms: 1 proven · 2 tested`, with the total
/// under `axioms`.
fn report_counts(stdout: &str) -> Vec<(String, u64)> {
    let line = stdout
        .lines()
        .rev()
        .find(|l| l.contains(" axioms: "))
        .unwrap_or_else(|| panic!("no summary line in:\n{stdout}"));
    let (total, rest) = line.split_once(" axioms: ").unwrap();
    let mut counts = vec![("axioms".to_string(), total.trim().parse().unwrap())];
    for part in rest.split(" · ") {
        let (n, word) = part.trim().split_once(' ').unwrap();
        counts.push((word.to_string(), n.parse().unwrap()));
    }
    counts.sort();
    counts
}

/// Checks the manifest against the run that wrote it (CLI-2), and returns it.
fn agreeing_manifest(run: &Outcome) -> Value {
    let manifest = run.manifest.clone().expect("the run wrote a manifest");
    assert_eq!(
        manifest["passed"],
        run.code == 0,
        "passed vs exit {}",
        run.code
    );

    let statuses: Vec<&str> = manifest["axioms"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["status"].as_str().unwrap())
        .collect();
    let summary = manifest["summary"].as_object().unwrap();
    assert_eq!(summary["axioms"], statuses.len());
    let mut nonzero = vec![("axioms".to_string(), statuses.len() as u64)];
    for (status, count) in summary.iter().filter(|(k, _)| *k != "axioms") {
        let n = statuses.iter().filter(|s| **s == status).count() as u64;
        assert_eq!(count, n, "summary count of {status}");
        if n > 0 {
            nonzero.push((status.clone(), n));
        }
    }
    nonzero.sort();
    assert_eq!(report_counts(&run.stdout), nonzero);
    manifest
}

const PASSING: &str = r#"
axiomata::axioms! {
    /// Addition is commutative.
    pub FIX_1: invariant { state: accepted, }
}

#[cfg(test)]
mod checks {
    use super::*;

    #[axiomata::example(FIX_1)]
    fn two_and_three() {
        assert_eq!(2 + 3, 3 + 2);
    }
}
"#;

#[axiomata::example(CLI_1, CLI_2)]
fn a_run_where_everything_holds_exits_zero() {
    let dir = fixture("fixture_passing", PASSING, false);
    let run = axiomata(&dir, &["check"]);
    assert_eq!(run.code, 0, "{}{}", run.stdout, run.stderr);
    let manifest = agreeing_manifest(&run);
    assert_eq!(manifest["axioms"][0]["status"], "tested");

    let json = axiomata(&dir, &["check", "--json"]);
    assert_eq!(json.code, 0);
    let printed: Value = serde_json::from_str(&json.stdout).expect("--json prints JSON");
    assert_eq!(Some(printed), json.manifest);
}

#[axiomata::example(CLI_1, CLI_2)]
fn a_failing_check_exits_one() {
    let lib = r#"
axiomata::axioms! {
    /// Addition is commutative.
    pub FIX_1: invariant { state: accepted, }
}

#[cfg(test)]
mod checks {
    use super::*;

    #[axiomata::example(FIX_1)]
    fn wrong() {
        assert_eq!(2 + 3, 6);
    }
}
"#;
    let run = axiomata(&fixture("fixture_failing", lib, false), &["check"]);
    assert_eq!(run.code, 1, "{}{}", run.stdout, run.stderr);
    let manifest = agreeing_manifest(&run);
    assert_eq!(manifest["axioms"][0]["status"], "failing");
}

#[axiomata::example(CLI_1, CLI_2)]
fn an_unapproved_lock_exits_one() {
    let lib = PASSING.replace("state: accepted", "state: locked");
    let run = axiomata(&fixture("fixture_unapproved", &lib, false), &["check"]);
    assert_eq!(run.code, 1, "{}{}", run.stdout, run.stderr);
    let manifest = agreeing_manifest(&run);
    assert_eq!(manifest["lock"]["ok"], false);
    assert_eq!(manifest["axioms"][0]["status"], "tested");
}

#[axiomata::example(CLI_1, CLI_2)]
fn a_duplicate_id_exits_one() {
    let lib = PASSING.replace(
        "pub FIX_1: invariant { state: accepted, }",
        "pub FIX_1: invariant { state: accepted, }\n\n    /// The same ID again.\n    pub FIX_ONE: invariant { id: \"FIX-1\", state: accepted, }",
    );
    let run = axiomata(&fixture("fixture_duplicate", &lib, false), &["check"]);
    assert_eq!(run.code, 1, "{}{}", run.stdout, run.stderr);
    let manifest = agreeing_manifest(&run);
    assert!(
        manifest["problems"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p.as_str().unwrap().starts_with("duplicate axiom ID FIX-1"))
    );
}

#[axiomata::example(CLI_1, CLI_2)]
fn a_spec_not_checked_fails_only_when_the_verifier_is_required() {
    let lib = r#"
use vstd::prelude::*;

verus! {

pub fn one() -> (r: u8)
    ensures
        r == 1,
{
    1
}

}

axiomata::axioms! {
    /// `one` returns one.
    pub FIX_1: invariant { state: accepted, proven_by: [crate::one], }
}
"#;
    let dir = fixture("fixture_unchecked", lib, true);

    let plain = axiomata(&dir, &["check"]);
    assert_eq!(plain.code, 0, "{}{}", plain.stdout, plain.stderr);
    let manifest = agreeing_manifest(&plain);
    assert_eq!(manifest["axioms"][0]["status"], "unchecked");
    assert_eq!(manifest["require_verifier"], false);

    let strict = axiomata(&dir, &["check", "--require-verifier"]);
    assert_eq!(strict.code, 1, "{}{}", strict.stdout, strict.stderr);
    let manifest = agreeing_manifest(&strict);
    assert_eq!(manifest["axioms"][0]["status"], "unchecked");
    assert_eq!(manifest["require_verifier"], true);
    assert_eq!(
        manifest["specs_not_checked"],
        serde_json::json!(["fixture_unchecked::one"])
    );
    assert!(strict.stdout.contains("--require-verifier"));
}

#[axiomata::example(CLI_1)]
fn nothing_to_judge_exits_two() {
    let broken = fixture(
        "fixture_broken",
        "pub fn f() -> u8 { \"not a number\" }\n",
        false,
    );
    let run = axiomata(&broken, &["check"]);
    assert_eq!(run.code, 2, "{}{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("does not compile"));

    let empty = fixture("fixture_empty", "pub fn f() -> u8 { 1 }\n", false);
    let run = axiomata(&empty, &["check"]);
    assert_eq!(run.code, 2, "{}{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("no axioms found"));

    let run = axiomata(&empty, &["check", "--no-such-option"]);
    assert_eq!(run.code, 2);
    assert!(run.stderr.contains("unknown option"));
}

/// Runs `git` in `dir` and returns its standard output, panicking if it fails.
fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args([
            "-c",
            "user.name=fixture",
            "-c",
            "user.email=fixture@example.com",
        ])
        .args(args)
        .current_dir(dir)
        .output()
        .expect("git runs");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Two axioms with passing examples, and a third with none.
const DIFF_BASE: &str = r#"
axiomata::axioms! {
    /// Addition is commutative.
    pub FIX_1: invariant { state: accepted, }

    /// Multiplication is commutative.
    pub FIX_2: invariant { state: accepted, }

    /// To be removed.
    pub FIX_3: invariant { state: accepted, }
}

#[cfg(test)]
mod checks {
    use super::*;

    #[axiomata::example(FIX_1)]
    fn add() {
        assert_eq!(2 + 3, 3 + 2);
    }

    #[axiomata::example(FIX_2)]
    fn multiply() {
        assert_eq!(2 * 3, 3 * 2);
    }
}
"#;

/// FIX-1's check now fails, FIX-2 is reworded, FIX-3 is gone and FIX-4 is new.
const DIFF_HEAD: &str = r#"
axiomata::axioms! {
    /// Addition is commutative.
    pub FIX_1: invariant { state: accepted, }

    /// Multiplication of two numbers is commutative.
    pub FIX_2: invariant { state: accepted, }

    /// Newly added.
    pub FIX_4: invariant { state: accepted, }
}

#[cfg(test)]
mod checks {
    use super::*;

    #[axiomata::example(FIX_1)]
    fn add() {
        assert_eq!(2 + 3, 6);
    }

    #[axiomata::example(FIX_2)]
    fn multiply() {
        assert_eq!(2 * 3, 3 * 2);
    }
}
"#;

/// A fixture git repository named `name` with `DIFF_BASE` committed, then `DIFF_HEAD`. The
/// worktrees' target directory is kept from one test run to the next, so dependencies build
/// once.
fn diff_fixture(name: &str) -> PathBuf {
    let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let cache = tmp.join(format!("{name}_target"));
    let kept = tmp
        .join("fixtures")
        .join(name)
        .join(".axiomata/diff/target");
    if kept.exists() {
        let _ = std::fs::remove_dir_all(&cache);
        std::fs::rename(&kept, &cache).unwrap();
    }
    let dir = fixture(name, DIFF_BASE, false);
    let _ = std::fs::remove_dir_all(dir.join(".git"));
    if cache.exists() {
        std::fs::create_dir_all(dir.join(".axiomata/diff")).unwrap();
        std::fs::rename(&cache, &kept).unwrap();
    }
    std::fs::write(dir.join(".gitignore"), "/target\n.axiomata/\n").unwrap();
    git(&dir, &["init", "--quiet"]);
    git(&dir, &["add", "."]);
    git(&dir, &["commit", "--quiet", "-m", "base"]);
    std::fs::write(dir.join("src/lib.rs"), DIFF_HEAD).unwrap();
    git(&dir, &["commit", "--quiet", "-am", "head"]);
    dir
}

#[axiomata::example(CLI_3)]
fn a_diff_of_two_revisions_lists_each_change_and_exits_one_on_a_regression() {
    let dir = diff_fixture("fixture_diff_revisions");
    let run = axiomata(&dir, &["diff", "HEAD~1..HEAD", "--json"]);
    assert_eq!(run.code, 1, "{}{}", run.stdout, run.stderr);
    let diff: Value = serde_json::from_str(&run.stdout).expect("--json prints JSON");

    let listed: Vec<(&str, &str, bool)> = diff["axioms"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| {
            (
                a["id"].as_str().unwrap(),
                a["change"].as_str().unwrap(),
                a["regressed"].as_bool().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        listed,
        [
            ("FIX-1", "changed", true),
            ("FIX-2", "changed", false),
            ("FIX-3", "removed", false),
            ("FIX-4", "added", false),
        ]
    );
    let fix1 = &diff["axioms"][0];
    assert_eq!(fix1["base_status"], "tested");
    assert_eq!(fix1["head_status"], "failing");
    assert_eq!(diff["axioms"][1]["definition_changed"], true);
    assert_eq!(diff["base"]["passed"], true);
    assert_eq!(diff["head"]["passed"], false);
    assert_eq!(
        diff["summary"],
        serde_json::json!({"regressed": 1, "changed": 2, "added": 1, "removed": 1})
    );

    let text = axiomata(&dir, &["diff", "HEAD~1..HEAD"]);
    assert_eq!(text.code, 1, "{}{}", text.stdout, text.stderr);
    for word in ["Regressed", "FIX-1", "Added", "FIX-4", "Removed", "FIX-3"] {
        assert!(text.stdout.contains(word), "{word} in:\n{}", text.stdout);
    }

    assert_eq!(git(&dir, &["status", "--porcelain"]), "");
    assert_eq!(
        git(&dir, &["worktree", "list", "--porcelain"])
            .matches("worktree ")
            .count(),
        1
    );
}

#[axiomata::example(CLI_3)]
fn a_diff_without_regressions_exits_zero() {
    let dir = diff_fixture("fixture_diff_working_tree");
    let run = axiomata(&dir, &["diff", "HEAD"]);
    assert_eq!(run.code, 0, "{}{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("No axiom changed"), "{}", run.stdout);

    let fixed = DIFF_HEAD.replace("assert_eq!(2 + 3, 6)", "assert_eq!(2 + 3, 5)");
    std::fs::write(dir.join("src/lib.rs"), fixed).unwrap();
    let run = axiomata(&dir, &["diff", "HEAD", "--json"]);
    assert_eq!(run.code, 0, "{}{}", run.stdout, run.stderr);
    let diff: Value = serde_json::from_str(&run.stdout).unwrap();
    assert_eq!(diff["axioms"][0]["id"], "FIX-1");
    assert_eq!(diff["axioms"][0]["head_status"], "tested");
    assert_eq!(diff["head"]["label"], "working tree");

    let saved = dir.join(".axiomata/manifest.json");
    let run = axiomata(
        &dir,
        &[
            "diff",
            "--manifests",
            saved.to_str().unwrap(),
            saved.to_str().unwrap(),
        ],
    );
    assert_eq!(run.code, 0, "{}{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("No axiom changed"), "{}", run.stdout);
}

#[axiomata::example(CLI_3)]
fn a_diff_that_cannot_check_a_side_exits_two() {
    let dir = diff_fixture("fixture_diff_broken");
    let run = axiomata(&dir, &["diff", "no-such-revision..HEAD"]);
    assert_eq!(run.code, 2, "{}{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("not a commit"), "{}", run.stderr);

    let run = axiomata(&dir, &["diff"]);
    assert_eq!(run.code, 2);

    let run = axiomata(&dir, &["diff", "HEAD", "--no-such-option"]);
    assert_eq!(run.code, 2);
    assert!(run.stderr.contains("unknown argument"));
}
