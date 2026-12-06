use crate::verus::{self, CrateResult, CrateSpecs, Escape};
use crate::workspace::{MetaPackage, MetaTarget, Metadata, Scope, scope_from};
use crate::{CORE_9, VERUS_1, VERUS_2, VERUS_3, VERUS_4, VERUS_6};
use axiomata::proptest::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

fn metadata(root: &Path) -> Metadata {
    let package = |name: &str, dir: &str| MetaPackage {
        id: format!("{name}-id"),
        name: name.into(),
        manifest_path: root.join(dir).join("Cargo.toml"),
        targets: vec![MetaTarget {
            name: name.into(),
            kind: vec!["lib".into()],
        }],
    };
    Metadata {
        packages: vec![
            package("alpha", "crates/alpha"),
            package("beta", "crates/beta"),
        ],
        workspace_members: vec!["alpha-id".into(), "beta-id".into()],
        workspace_root: root.to_path_buf(),
    }
}

#[axiomata::example(CORE_9)]
fn scope_follows_where_it_is_run() {
    let root = PathBuf::from("/w");
    let names = |s: &Scope| -> Vec<String> { s.packages.iter().map(|p| p.name.clone()).collect() };

    let s = scope_from(metadata(&root), &root.join("crates/beta/src"), &[], false).unwrap();
    assert!(!s.workspace);
    assert_eq!(names(&s), ["beta"]);
    assert_eq!(s.root, root.join("crates/beta"));

    let s = scope_from(metadata(&root), &root, &[], false).unwrap();
    assert!(s.workspace);
    assert_eq!(names(&s), ["alpha", "beta"]);
    assert_eq!(s.root, root);

    let s = scope_from(metadata(&root), &root, &["beta".into()], false).unwrap();
    assert_eq!(names(&s), ["beta"]);

    let s = scope_from(metadata(&root), &root.join("crates/alpha"), &[], true).unwrap();
    assert!(s.workspace);
    assert_eq!(names(&s), ["alpha", "beta"]);

    assert!(scope_from(metadata(&root), &root, &["gamma".into()], false).is_err());
}

/// A crate made of in-memory files, keyed by path; `lib.rs` is the root.
fn scan(files: &[(&str, &str)]) -> CrateSpecs {
    let files: BTreeMap<PathBuf, String> = files
        .iter()
        .map(|(p, s)| (PathBuf::from(p), s.to_string()))
        .collect();
    let read = |p: &Path| files.get(p).cloned();
    let display = |p: &Path| p.to_path_buf();
    verus::scan_crate(Path::new("lib.rs"), &read, &display)
}

const LEDGER: &str = r#"
use vstd::prelude::*;

pub mod inner;

verus! {

pub const CAP: u64 = 10;

pub struct Account { pub id: u32 }

pub struct Book { entries: Vec<u64> }

impl View for Book {
    type V = Seq<u64>;
    closed spec fn view(&self) -> Seq<u64> { self.entries@ }
}

pub open spec fn sum(s: Seq<u64>) -> int decreases s.len() {
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() as int }
}

pub open spec fn unrelated(x: int) -> int { x + 1 }

impl Book {
    pub fn total(&self) -> (r: u128)
        requires self@.len() <= CAP,
        ensures r == sum(self@),
    {
        let mut t: u128 = 0;
        t
    }
}

/// The sum is never negative.
pub proof fn lemma_sum_nonneg(s: Seq<u64>)
    ensures sum(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 { lemma_sum_nonneg(s.drop_last()); }
}

}
"#;

const INNER: &str = r#"
use vstd::prelude::*;

verus! {

pub fn helper(x: u64) -> (r: u64) ensures r == x { x }

}
"#;

fn hash_of(src: &str, path: &str) -> String {
    scan(&[("lib.rs", src), ("inner.rs", INNER)])
        .spec_hash(path)
        .unwrap()
}

#[axiomata::example(VERUS_2)]
fn spec_hash_covers_the_claim_and_not_the_implementation() {
    let base = hash_of(LEDGER, "Book::total");
    let same = |from: &str, to: &str| {
        let changed = LEDGER.replacen(from, to, 1);
        assert_ne!(changed, LEDGER, "replacement {from:?} did nothing");
        assert_eq!(hash_of(&changed, "Book::total"), base, "{from:?} -> {to:?}");
    };
    let differs = |from: &str, to: &str| {
        let changed = LEDGER.replacen(from, to, 1);
        assert_ne!(changed, LEDGER, "replacement {from:?} did nothing");
        assert_ne!(hash_of(&changed, "Book::total"), base, "{from:?} -> {to:?}");
    };

    same("let mut t: u128 = 0;", "let mut t: u128 = 1 + 2;");
    same(
        "pub open spec fn unrelated(x: int) -> int { x + 1 }",
        "pub open spec fn unrelated(x: int) -> int { x + 2 }",
    );
    same(
        "lemma_sum_nonneg(s.drop_last()); }",
        "lemma_sum_nonneg(s.drop_last()); assert(true); }",
    );
    same("ensures r == sum(self@),", "ensures   r ==  sum(self@) ,");
    same("/// The sum is never negative.", "/// Never negative.");
    same("pub fn total(&self)", "/// Docs.\n    pub fn total(&self)");

    differs("ensures r == sum(self@),", "ensures r >= sum(self@),");
    differs(
        "requires self@.len() <= CAP,",
        "requires self@.len() <= CAP + 1,",
    );
    differs("s.last() as int }", "s.last() as int + 0 }");
    differs(
        "closed spec fn view(&self) -> Seq<u64> { self.entries@ }",
        "closed spec fn view(&self) -> Seq<u64> { Seq::empty() }",
    );
    differs("pub const CAP: u64 = 10;", "pub const CAP: u64 = 11;");

    let lemma = hash_of(LEDGER, "lemma_sum_nonneg");
    let proof_changed =
        LEDGER.replacen("if s.len() > 0 { lemma_sum_nonneg(s.drop_last()); }", "", 1);
    assert_eq!(hash_of(&proof_changed, "lemma_sum_nonneg"), lemma);
    let statement_changed = LEDGER.replacen("ensures sum(s) >= 0,", "ensures sum(s) >= 1,", 1);
    assert_ne!(hash_of(&statement_changed, "lemma_sum_nonneg"), lemma);

    let specs = scan(&[("lib.rs", LEDGER), ("inner.rs", INNER)]);
    assert!(
        specs.spec_hash("inner::helper").is_ok(),
        "items in other files are found"
    );
    assert!(
        specs.spec_hash("sum").is_err(),
        "only a function or lemma can be named"
    );
    assert!(specs.spec_hash("missing").is_err());
}

const ESCAPES: &str = r#"
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub fn trusted_body(x: u64) -> (r: u64) ensures r > x { x + 1 }

pub fn assumes(x: u64) -> u64 {
    proof { assume(x > 0); }
    x
}

pub proof fn admits() ensures false { admit(); }

pub axiom fn everything() ensures false;

pub assume_specification[ core::cmp::max ](a: u64, b: u64) -> u64;

#[verifier::external]
pub fn outside() {}

impl Thing {
    #[verifier::external_body]
    pub fn method(&self) {}
}

pub struct Thing { x: u64 }

pub fn clean(x: u64) -> (r: u64) ensures r == x { x }

}
"#;

#[axiomata::example(VERUS_3)]
fn every_escape_is_found_where_it_is() {
    let specs = scan(&[("lib.rs", ESCAPES)]);
    assert!(specs.problems.is_empty(), "{:?}", specs.problems);
    let found: BTreeSet<(String, String)> = specs
        .escapes
        .iter()
        .map(|e| (e.item.clone(), e.what.clone()))
        .collect();
    let has = |item: &str, what: &str| {
        assert!(
            found.iter().any(|(i, w)| i == item && w.contains(what)),
            "missing {what} in {item}: {found:?}"
        );
    };
    has("trusted_body", "external_body");
    has("assumes", "assume");
    has("admits", "admit");
    has("everything", "axiom");
    has("max", "assume_specification");
    has("outside", "external");
    has("Thing::method", "external_body");
    assert!(!found.iter().any(|(i, _)| i == "clean"));

    let clean = scan(&[("lib.rs", LEDGER), ("inner.rs", INNER)]);
    assert!(clean.escapes.is_empty(), "{:?}", clean.escapes);
}

fn escape(item: &str) -> Escape {
    Escape {
        item: item.into(),
        what: "assume(...)".into(),
        file: "lib.rs".into(),
        line: 1,
    }
}

#[axiomata::property(VERUS_1)]
fn a_verus_check_passes_exactly_when_all_three_hold(
    success: bool,
    listed: bool,
    escapes: Vec<(bool, bool)>,
) {
    let key = "k::f".to_string();
    let result = CrateResult {
        success,
        verified: 1,
        errors: usize::from(!success),
        functions: if listed {
            [key.clone()].into()
        } else {
            BTreeSet::new()
        },
    };
    let all: Vec<Escape> = (0..escapes.len())
        .map(|i| escape(&format!("e{i}")))
        .collect();
    let approved: BTreeMap<String, bool> = escapes
        .iter()
        .enumerate()
        .filter(|(_, (named, _))| *named)
        .map(|(i, (_, locked))| (format!("e{i}"), *locked))
        .collect();
    let unapproved = verus::unapproved(&all, &approved);
    let every_escape_locked = escapes.iter().all(|(named, locked)| *named && *locked);
    prop_assert_eq!(unapproved.is_empty(), every_escape_locked);

    let (status, message) = verus::verdict(Some(&result), "", &key, &unapproved, "");
    let expected = success && listed && every_escape_locked;
    prop_assert_eq!(status == "passed", expected);
    prop_assert_eq!(status == "failed", !expected);
    prop_assert_eq!(message.is_none(), expected);
}

#[axiomata::example(VERUS_1)]
fn a_verus_check_without_verus_did_not_run() {
    let (status, message) = verus::verdict(None, "not installed", "k::f", &[], "");
    assert_eq!(status, "not_run");
    assert_eq!(message.as_deref(), Some("not installed"));
}

#[axiomata::example(VERUS_4)]
fn verus_output_is_read_per_crate() {
    let output = r#"{
  "func-details": { "vstd::seq::Seq::len": { "obligation_proof_notes": [], "failed_proof_notes": [] } },
  "verification-results": { "encountered-error": false, "success": true, "verified": 2357, "errors": 0 },
  "verus": { "version": "0.2026.11.29" }
}
{
  "func-details": {
    "ledger::ledger::Transaction::new": { "obligation_proof_notes": [], "failed_proof_notes": [] },
    "ledger::ledger::total": { "obligation_proof_notes": [], "failed_proof_notes": [] }
  },
  "verification-results": { "encountered-error": true, "success": false, "verified": 6, "errors": 1 },
  "verus": { "version": "0.2026.11.29" }
}"#;
    let r = verus::parse_output(output, "ledger").expect("the ledger's result");
    assert!(!r.success);
    assert_eq!(r.errors, 1);
    assert!(r.functions.contains("ledger::ledger::Transaction::new"));
    assert!(!r.functions.contains("vstd::seq::Seq::len"));
    assert!(verus::parse_output(output, "other").is_none());

    let stderr = "error: postcondition not satisfied\n  --> examples/ledger/src/ledger.rs:54:13\n   |\nerror: could not compile `ledger` (lib) due to 1 previous error\n";
    assert_eq!(
        verus::error_summary(stderr, 5),
        "error: postcondition not satisfied (examples/ledger/src/ledger.rs:54:13)"
    );
}

fn release(d: (u32, u32, u32)) -> String {
    format!("0.{}.{:02}.{:02}.f823b28", d.0, d.1, d.2)
}

fn vstd(d: (u32, u32, u32)) -> String {
    format!("0.0.0-{}-{:02}-{:02}-0413", d.0, d.1, d.2)
}

#[axiomata::property(VERUS_6)]
fn verus_runs_exactly_when_every_pinned_vstd_has_its_date(
    installed: (u32, u32, u32),
    pinned: Vec<(u32, u32, u32)>,
) {
    let small = |d: (u32, u32, u32)| (2020 + d.0 % 4, 1 + d.1 % 2, 1 + d.2 % 2);
    let installed = small(installed);
    let pinned: Vec<(u32, u32, u32)> = pinned.into_iter().map(small).collect();
    let versions: Vec<String> = pinned.iter().copied().map(vstd).collect();
    let why = verus::mismatch(&release(installed), &versions);
    let expected = !pinned.is_empty() && pinned.iter().all(|d| *d == installed);
    prop_assert_eq!(why.is_none(), expected);
    if let Some(why) = why {
        prop_assert!(why.contains("not checked"));
        if !pinned.is_empty() {
            prop_assert!(why.contains(&release(installed)));
            for (d, v) in pinned.iter().zip(&versions) {
                prop_assert_eq!(why.contains(v.as_str()), *d != installed);
            }
        }
    }
}

#[axiomata::example(VERUS_6)]
fn versions_are_read_from_verus_and_cargo_lock() {
    let output = "Verus\n  Version: 0.2026.11.29.f823b28\n  Profile: release\n";
    assert_eq!(
        verus::installed_version(output).as_deref(),
        Some("0.2026.11.29.f823b28")
    );
    assert_eq!(
        verus::installed_version("Verus\n  Profile: release\n"),
        None
    );

    let lock = "[[package]]\nname = \"vstd\"\nversion = \"0.0.0-2026-11-29-0413\"\n\n[[package]]\nname = \"verus_builtin\"\nversion = \"0.0.0-2026-11-01-0251\"\n";
    let pinned = verus::pinned_vstd(lock);
    assert_eq!(pinned, ["0.0.0-2026-11-29-0413"]);
    assert_eq!(verus::mismatch("0.2026.11.29.f823b28", &pinned), None);

    let why = verus::mismatch("0.2026.11.01.0123abc", &pinned).unwrap();
    assert!(why.contains("0.2026.11.01.0123abc") && why.contains("0.0.0-2026-11-29-0413"));

    assert!(verus::mismatch("0.2026.11.29.f823b28", &[]).is_some());
    for unreadable in [
        "",
        "main",
        "0.2026.11.29",
        "1.2026.11.29.abc",
        "0.2026.xx.29.abc",
    ] {
        assert!(
            verus::mismatch(unreadable, &pinned).is_some(),
            "{unreadable}"
        );
    }
    assert_eq!(verus::vstd_date("0.0.0-2026-11-29"), None);
    assert_eq!(verus::vstd_date("0.1.0-2026-11-29-0413"), None);
}
