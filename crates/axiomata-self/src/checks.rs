use crate::comments::workspace_violations;
use crate::{STYLE_1, STYLE_2, workspace_root};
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
