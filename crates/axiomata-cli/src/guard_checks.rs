use crate::guard::{self, CheckOutcome, Decision, INSTALL_REASON, LOCK_REASON, LOCKFILE_REASON};
use crate::{GUARD_1, GUARD_2, GUARD_3, GUARD_4, GUARD_5};
use axiomata::proptest::prelude::*;
use axiomata::proptest::sample::Index;
use serde_json::json;

const PREFIXES: &[&str] = &[
    "",
    "RUST_LOG=debug ",
    "A=1 B=2 ",
    "sudo ",
    "env A=b ",
    "command ",
    "nohup ",
    "time ",
];
const PROGRAMS: &[&str] = &[
    "axiomata",
    "./target/debug/axiomata",
    "~/.cargo/bin/axiomata",
    "/usr/local/bin/axiomata",
    "../../target/release/axiomata",
    "cargo run -p axiomata-cli --",
    "cargo run -q -p axiomata-cli --",
    "cargo run --bin axiomata --",
    "cargo +stable run -p axiomata-cli --",
];
const SUFFIXES: &[&str] = &["", " -p ledger", " --workspace", " -v"];
const WRAPS: &[&str] = &[
    "{}",
    "cd examples/ledger && {}",
    "{} ; echo done",
    "true || {}",
    "{} | tee out.txt",
    "( {} )",
    "sh -c '{}'",
    "bash -lc \"{}\"",
    "zsh -c '{} && echo ok'",
    "eval '{}'",
    "echo $({})",
    "echo \"$({})\"",
    "echo `{}`",
    "cargo build\n{}",
    "if true; then {}; fi",
];

fn pick<'a>(list: &[&'a str], i: &Index) -> &'a str {
    list[i.index(list.len())]
}

fn denied_for(decision: Decision, reason: &str) -> bool {
    decision == Decision::Deny(reason.into())
}

#[axiomata::property(GUARD_1)]
fn every_way_of_running_lock_is_denied(prefix: Index, program: Index, suffix: Index, wrap: Index) {
    let inner = format!(
        "{}{} lock{}",
        pick(PREFIXES, &prefix),
        pick(PROGRAMS, &program),
        pick(SUFFIXES, &suffix)
    );
    let cmd = pick(WRAPS, &wrap).replace("{}", &inner);
    prop_assert!(
        denied_for(guard::command(&cmd), LOCK_REASON),
        "not denied: {cmd}"
    );
}

const LOCK_PATHS: &[&str] = &[
    "axiomata.lock",
    "examples/ledger/axiomata.lock",
    "./crates/axiomata-self/axiomata.lock",
    "/abs/project/axiomata.lock",
    "${HOME}/axiomata.lock",
];
const WRITES: &[&str] = &[
    "echo x > {p}",
    "echo x >> {p}",
    "printf '' >{p}",
    "tee {p} < /dev/null",
    "sed -i '' 's/a/b/' {p}",
    "rm {p}",
    "rm -f {p}",
    "cp /tmp/x {p}",
    "mv /tmp/x {p}",
    "git checkout -- {p}",
    "git restore {p}",
    "truncate -s 0 {p}",
    "perl -pi -e 's/a/b/' {p}",
    "ln -sf /tmp/x {p}",
];

#[axiomata::property(GUARD_2)]
fn writing_a_lockfile_is_denied(path: Index, write: Index, wrap: Index) {
    let inner = pick(WRITES, &write).replace("{p}", pick(LOCK_PATHS, &path));
    let cmd = pick(WRAPS, &wrap).replace("{}", &inner);
    prop_assert!(
        denied_for(guard::command(&cmd), LOCKFILE_REASON),
        "not denied: {cmd}"
    );
}

#[axiomata::property(GUARD_2)]
fn editing_a_lockfile_is_denied(path: Index, tool: Index) {
    let tool = pick(&["Edit", "Write", "MultiEdit"], &tool);
    let input = json!({ "file_path": pick(LOCK_PATHS, &path), "content": "x" });
    prop_assert!(denied_for(
        guard::pre_tool_use(tool, &input),
        LOCKFILE_REASON
    ));
}

const ORDINARY: &[&str] = &[
    "axiomata check",
    "axiomata check -v --workspace",
    "./target/debug/axiomata check -p ledger",
    "axiomata explain LEDGER-1",
    "axiomata check --json | jq .summary",
    "cargo test --workspace",
    "cargo run -p axiomata-cli -- check",
    "cat examples/ledger/axiomata.lock",
    "git diff crates/axiomata-self/axiomata.lock",
    "git add examples/ledger/axiomata.lock",
    "git -C crates/axiomata-self diff axiomata.lock",
    "git commit -m 'Approve: the user ran axiomata lock'",
    "echo \"remember to run axiomata lock\"",
    "grep definition axiomata.lock",
    "ls crates",
    "git log --oneline",
    "rg lock src",
    "cargo fmt --all",
    "echo ${HOME}/notes.txt",
    "cat Cargo.lock",
];
const JOINS: &[&str] = &[" && ", "; ", " || ", "\n"];

#[axiomata::property(GUARD_3)]
fn ordinary_commands_are_allowed(parts: Vec<Index>, join: Index) {
    prop_assume!(!parts.is_empty());
    let cmd = parts
        .iter()
        .take(3)
        .map(|i| pick(ORDINARY, i))
        .collect::<Vec<_>>()
        .join(pick(JOINS, &join));
    prop_assert_eq!(guard::command(&cmd), Decision::Allow, "denied: {}", cmd);
}

#[axiomata::example(GUARD_3)]
fn ordinary_edits_are_allowed() {
    for path in [
        "src/lock.rs",
        "axiomata.lock.md",
        "Cargo.lock",
        "docs/axiomata.lock-format.md",
    ] {
        let input = json!({ "file_path": path, "content": "x" });
        assert_eq!(
            guard::pre_tool_use("Write", &input),
            Decision::Allow,
            "{path}"
        );
    }
    assert_eq!(
        guard::pre_tool_use("Read", &json!({ "file_path": "axiomata.lock" })),
        Decision::Allow
    );
}

#[axiomata::example(GUARD_4)]
fn stopping_follows_the_check() {
    let failed = CheckOutcome::Failed("CORE-1 FAILING".into());
    let broken = CheckOutcome::Broken("does not compile".into());

    assert_eq!(guard::stop(false, Some(&failed), false), Decision::Allow);
    assert_eq!(guard::stop(true, None, false), Decision::Allow);
    assert_eq!(
        guard::stop(true, Some(&CheckOutcome::Passed), false),
        Decision::Allow
    );
    assert!(matches!(
        guard::stop(true, Some(&failed), false),
        Decision::Deny(r) if r.contains("CORE-1 FAILING")
    ));
    assert!(matches!(
        guard::stop(true, Some(&broken), false),
        Decision::Deny(r) if r.contains("does not compile")
    ));
    assert!(matches!(
        guard::stop(true, Some(&failed), true),
        Decision::Warn(r) if r.contains("CORE-1 FAILING")
    ));
}

const INSTALLS: &[&str] = &[
    "cargo install --path crates/axiomata-cli",
    "cargo install --path ./crates/axiomata-cli --force",
    "cargo install --locked --path /abs/repo/crates/axiomata-cli",
    "cargo install axiomata-cli",
    "cargo install --force axiomata-cli --root ~/.local",
    "cargo +nightly install --path crates/axiomata-cli",
    "cargo install --locked --git https://github.com/Axiomatic-Development/axiomata --tag v0.0.1 axiomata-cli",
];

#[axiomata::property(GUARD_5)]
fn installing_axiomata_is_denied(prefix: Index, install: Index, wrap: Index) {
    let inner = format!("{}{}", pick(PREFIXES, &prefix), pick(INSTALLS, &install));
    let cmd = pick(WRAPS, &wrap).replace("{}", &inner);
    prop_assert!(
        denied_for(guard::command(&cmd), INSTALL_REASON),
        "not denied: {cmd}"
    );
}

#[axiomata::example(GUARD_5)]
fn installing_other_crates_is_allowed() {
    for cmd in [
        "cargo install cargo-mutants",
        "cargo install --locked kani-verifier",
        "cargo install ripgrep && cargo kani setup",
    ] {
        assert_eq!(guard::command(cmd), Decision::Allow, "{cmd}");
    }
}
