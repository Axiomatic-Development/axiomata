use crate::HASH_3;
use axiomata_hash::{CrateRoot, Reach};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// A library crate whose check, in `src/checks.rs`, reaches test code in three other files
/// and code under test in a fourth.
const FIXTURE: &[(&str, &str)] = &[
    (
        "src/lib.rs",
        "pub mod ledger;
         #[cfg(test)] mod support;
         #[cfg(test)] mod checks;
         #[cfg(any(test, kani))] #[path = \"gen/inputs.rs\"] mod inputs;
         pub fn library_helper() -> u32 { 1 }",
    ),
    (
        "src/ledger.rs",
        "pub fn post(x: u32) -> u32 { x }
         #[cfg(test)] pub fn audit(x: u32) -> bool { x > 0 }",
    ),
    (
        "src/support.rs",
        "use crate::ledger::{self, post};
         pub const CASES: &[u32] = &[1, 2, 3];
         const LIMIT: u32 = 10;
         pub fn strict(x: u32) -> bool { post(x) < LIMIT && ledger::audit(x) }
         pub fn unused() -> u32 { 7 }
         pub mod nested { pub fn deep() -> u32 { super::DEPTH } }
         const DEPTH: u32 = 1;
         #[macro_export] macro_rules! bound { () => { 100 } }",
    ),
    (
        "src/gen/inputs.rs",
        "pub struct Input(pub u32);
         impl Arbitrary for Input { fn arbitrary() -> Self { Input(4) } }",
    ),
    (
        "src/checks.rs",
        "use crate::support::{self, CASES};
         use super::inputs::*;
         fn the_check(input: Input) {
             for c in CASES {
                 assert!(support::strict(*c + input.0 + support::nested::deep()));
                 assert!(crate::library_helper() < bound!());
             }
         }",
    ),
];

/// A source edit: in `file`, replace `from` with `to`.
type Edit<'a> = (&'a str, &'a str, &'a str);

/// The other-files hash of `the_check` in `check_file`, in the crate rooted at `root`.
fn other_files(
    files: &[(&str, &str)],
    edits: &[Edit],
    root: CrateRoot,
    check_file: &str,
) -> String {
    let mut map: BTreeMap<PathBuf, String> = files
        .iter()
        .map(|(p, s)| (PathBuf::from(p), s.to_string()))
        .collect();
    for (file, from, to) in edits {
        let src = map.get_mut(Path::new(file)).expect("edited file exists");
        assert!(src.contains(from), "{from} not found in {file}");
        *src = src.replace(from, to);
    }
    let read = |p: &Path| map.get(p).cloned();
    Reach::new(&read)
        .other_files_hash(&[root], Path::new(check_file), "the_check")
        .expect("hashes")
}

fn fixture(edits: &[Edit]) -> String {
    let root = CrateRoot {
        file: "src/lib.rs".into(),
        test: false,
    };
    other_files(FIXTURE, edits, root, "src/checks.rs")
}

#[axiomata::example(HASH_3)]
fn test_code_a_check_reaches_in_other_files_changes_the_hash() {
    let base = fixture(&[]);
    for edit in [
        ("src/support.rs", "&[1, 2, 3]", "&[1, 2]"),
        ("src/support.rs", "post(x) < LIMIT", "post(x) <= LIMIT"),
        ("src/support.rs", "LIMIT: u32 = 10", "LIMIT: u32 = 11"),
        ("src/support.rs", "DEPTH: u32 = 1", "DEPTH: u32 = 2"),
        ("src/ledger.rs", "x > 0", "x >= 0"),
        ("src/gen/inputs.rs", "Input(4)", "Input(5)"),
        ("src/support.rs", "{ 100 }", "{ 1000 }"),
    ] {
        assert_ne!(fixture(&[edit]), base, "{edit:?}");
    }
}

#[axiomata::example(HASH_3)]
fn code_under_test_unreached_code_and_formatting_leave_the_hash_alone() {
    let base = fixture(&[]);
    for edit in [
        ("src/ledger.rs", "{ x }", "{ x + 1 }"),
        ("src/lib.rs", "-> u32 { 1 }", "-> u32 { 2 }"),
        ("src/support.rs", "-> u32 { 7 }", "-> u32 { 8 }"),
        (
            "src/support.rs",
            "const LIMIT",
            "/// The limit.\n// NOTE: a comment\nconst LIMIT",
        ),
        (
            "src/support.rs",
            "&[1, 2, 3]",
            "&[\n    1,\n    2,\n    3,\n]",
        ),
    ] {
        assert_eq!(fixture(&[edit]), base, "{edit:?}");
    }
}

#[axiomata::example(HASH_3)]
fn the_walk_stops_at_code_that_is_not_test_code() {
    let ungated = ("src/lib.rs", "#[cfg(test)] mod support;", "mod support;");
    assert_ne!(fixture(&[ungated]), fixture(&[]));
    assert_eq!(
        fixture(&[ungated, ("src/support.rs", "&[1, 2, 3]", "&[1, 2]")]),
        fixture(&[ungated]),
        "support is code under test once it isn't cfg(test)"
    );
}

const TEST_TARGET: &[(&str, &str)] = &[
    (
        "tests/it.rs",
        "mod common;
         use ledger::post;
         fn the_check() { assert!(common::helper(post(1))); }",
    ),
    (
        "tests/common/mod.rs",
        "pub fn helper(x: u32) -> bool { x > 0 }",
    ),
    (
        "src/lib.rs",
        "#[cfg(test)] pub mod x {} pub fn post(x: u32) -> u32 { x }",
    ),
];

#[axiomata::example(HASH_3)]
fn all_of_a_test_target_is_test_code_and_other_crates_are_not_entered() {
    let it = |edits: &[Edit]| {
        let root = CrateRoot {
            file: "tests/it.rs".into(),
            test: true,
        };
        other_files(TEST_TARGET, edits, root, "tests/it.rs")
    };
    let base = it(&[]);
    assert_ne!(it(&[("tests/common/mod.rs", "x > 0", "x >= 0")]), base);
    assert_eq!(it(&[("src/lib.rs", "{ x }", "{ x + 1 }")]), base);
}
