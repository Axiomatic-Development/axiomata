use crate::comments::workspace_violations;
use crate::{HASH_1, HASH_2, STYLE_1, STYLE_2, workspace_root};
use axiomata_hash::{check_hash_of, dependency_hash};
use std::process::Command;

#[axiomata::example(STYLE_1)]
fn every_comment_uses_an_approved_keyword() {
    let found = workspace_violations(&workspace_root());
    let listing: Vec<String> = found
        .iter()
        .map(|v| format!("{}:{}  {}", v.file.display(), v.line, v.text))
        .collect();
    assert!(
        found.is_empty(),
        "{} comment(s) without an approved keyword:\n{}",
        found.len(),
        listing.join("\n")
    );
}

#[axiomata::example(STYLE_2)]
fn code_is_rustfmt_formatted() {
    let out = Command::new("cargo")
        .args(["fmt", "--all", "--", "--check", "--files-with-diff"])
        .current_dir(workspace_root())
        .output()
        .expect("cargo fmt runs");
    assert!(
        out.status.success(),
        "files not formatted with rustfmt (run `cargo fmt --all`):\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn hash(src: &str) -> String {
    check_hash_of(src).expect("parses as a function")
}

#[axiomata::example(HASH_1)]
fn formatting_comments_and_trailing_commas_do_not_change_the_hash() {
    let compact = hash("fn c() { let e = vec![E { a: 1, b: 2 }]; f(x, y); }");
    let spread = hash(
        "/// Explains the check.
        fn c() {
            // a comment
            let e = vec![
                E {
                    a: 1,
                    b: 2,
                },
            ];
            f(x, y,);
        }",
    );
    assert_eq!(compact, spread);
}

#[axiomata::example(HASH_1)]
fn changes_in_meaning_change_the_hash() {
    let base = hash("fn c() { assert_eq!(a, b); }");
    for changed in [
        "fn c() { assert!(a >= b); }",
        "#[ignore] fn c() { assert_eq!(a, b); }",
        "fn c() { assert_eq!(a, c); }",
        "fn d() { assert_eq!(a, b); }",
        "fn c() { assert_eq!((a, b)); }",
    ] {
        assert_ne!(hash(changed), base, "{changed}");
    }
}

const SAMPLE: &str = r"
const CASES: &[u32] = &[1, 2, 3];
const UNUSED: u32 = 7;
fn helper(x: u32) -> bool { x < LIMIT }
const LIMIT: u32 = 10;
struct Input(u32);
impl Arbitrary for Input { fn arbitrary() -> Self { Input(4) } }
fn unrelated() {}
#[axiomata::property(X_1)]
fn the_check(input: Input) { for c in CASES { assert!(helper(*c + input.0)); } }
";

fn deps(src: &str) -> String {
    dependency_hash(src, "the_check").expect("hashes")
}

#[axiomata::example(HASH_2)]
fn what_a_check_reaches_changes_its_dependency_hash() {
    let base = deps(SAMPLE);
    for (from, to) in [
        ("&[1, 2, 3]", "&[1, 2]"),
        ("x < LIMIT", "x <= LIMIT"),
        ("LIMIT: u32 = 10", "LIMIT: u32 = 11"),
        ("Input(4)", "Input(5)"),
    ] {
        assert_ne!(deps(&SAMPLE.replace(from, to)), base, "{from} -> {to}");
    }
}

#[axiomata::example(HASH_2)]
fn what_a_check_does_not_reach_leaves_its_dependency_hash_alone() {
    let base = deps(SAMPLE);
    for (from, to) in [
        ("UNUSED: u32 = 7", "UNUSED: u32 = 8"),
        ("fn unrelated() {}", "fn unrelated() { panic!() }"),
        (
            "const LIMIT",
            "/// The limit.\n// NOTE: a comment\nconst LIMIT",
        ),
        (
            "fn helper(x: u32) -> bool { x < LIMIT }",
            "fn helper(x: u32) -> bool {\n    x < LIMIT\n}",
        ),
    ] {
        assert_eq!(deps(&SAMPLE.replace(from, to)), base, "{from} -> {to}");
    }
    assert!(dependency_hash(SAMPLE, "missing").is_err());
}
