//! Finds comments in Rust source and checks them against the comment rule (STYLE-1).
//!
//! Doc comments (`///`, `//!`, `/** */`, `/*! */`) are always allowed. Any other comment
//! must begin with an approved keyword. A line comment on its own line, directly below an
//! approved one, continues it and is allowed too.

use std::path::{Path, PathBuf};

pub const APPROVED: &[&str] = &["TODO:", "NOTE:", "CRITICAL:", "SAFETY:"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Doc,
    Line,
    Block,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comment {
    pub line: usize,
    pub text: String,
    pub kind: Kind,
    /// Nothing but whitespace precedes the comment on its line.
    pub own_line: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    pub file: PathBuf,
    pub line: usize,
    pub text: String,
}

fn is_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Every comment in `src`, in order. Comment markers inside string, raw string and
/// character literals are not comments.
pub fn comments(src: &str) -> Vec<Comment> {
    let c: Vec<char> = src.chars().collect();
    let at = |i: usize| c.get(i).copied();
    let mut out = Vec::new();
    let mut i = 0;
    let mut line = 1;
    let mut code_on_line = false;

    while i < c.len() {
        match c[i] {
            '\n' => {
                line += 1;
                code_on_line = false;
                i += 1;
            }
            '/' if at(i + 1) == Some('/') => {
                let start = i;
                while i < c.len() && c[i] != '\n' {
                    i += 1;
                }
                let text: String = c[start..i].iter().collect();
                let doc = (text.starts_with("///") && !text.starts_with("////"))
                    || text.starts_with("//!");
                out.push(Comment {
                    line,
                    text,
                    kind: if doc { Kind::Doc } else { Kind::Line },
                    own_line: !code_on_line,
                });
            }
            '/' if at(i + 1) == Some('*') => {
                let (start, start_line, own_line) = (i, line, !code_on_line);
                let mut depth = 1;
                i += 2;
                while i < c.len() && depth > 0 {
                    if c[i] == '/' && at(i + 1) == Some('*') {
                        depth += 1;
                        i += 2;
                    } else if c[i] == '*' && at(i + 1) == Some('/') {
                        depth -= 1;
                        i += 2;
                    } else {
                        if c[i] == '\n' {
                            line += 1;
                        }
                        i += 1;
                    }
                }
                let text: String = c[start..i].iter().collect();
                let doc = (text.starts_with("/**") && !text.starts_with("/***") && text != "/**/")
                    || text.starts_with("/*!");
                out.push(Comment {
                    line: start_line,
                    text,
                    kind: if doc { Kind::Doc } else { Kind::Block },
                    own_line,
                });
                code_on_line = true;
            }
            '"' => {
                i = skip_string(&c, i + 1, &mut line);
                code_on_line = true;
            }
            'r' if raw_string_start(&c, i) => {
                i = skip_raw_string(&c, i + 1, &mut line);
                code_on_line = true;
            }
            '\'' => {
                i = skip_char_or_lifetime(&c, i);
                code_on_line = true;
            }
            ch => {
                if !ch.is_whitespace() {
                    code_on_line = true;
                }
                i += 1;
            }
        }
    }
    out
}

fn skip_string(c: &[char], mut i: usize, line: &mut usize) -> usize {
    while i < c.len() {
        match c[i] {
            '\\' => i += 2,
            '"' => return i + 1,
            '\n' => {
                *line += 1;
                i += 1;
            }
            _ => i += 1,
        }
    }
    i
}

/// `r"`, `r#"`, `br"`, `cr#"` and so on, but not an identifier that happens to end in `r`.
fn raw_string_start(c: &[char], i: usize) -> bool {
    let prefix_ok = match i.checked_sub(1).map(|p| c[p]) {
        None => true,
        Some('b' | 'c') => i < 2 || !is_ident(c[i - 2]),
        Some(p) => !is_ident(p),
    };
    let mut j = i + 1;
    while c.get(j) == Some(&'#') {
        j += 1;
    }
    prefix_ok && c.get(j) == Some(&'"')
}

fn skip_raw_string(c: &[char], mut i: usize, line: &mut usize) -> usize {
    let mut hashes = 0;
    while c.get(i) == Some(&'#') {
        hashes += 1;
        i += 1;
    }
    i += 1;
    while i < c.len() {
        if c[i] == '\n' {
            *line += 1;
        }
        if c[i] == '"' && (1..=hashes).all(|k| c.get(i + k) == Some(&'#')) {
            return i + 1 + hashes;
        }
        i += 1;
    }
    i
}

/// A character literal (`'x'`, `'\n'`, `'"'`) or a lifetime/label (`'a`).
fn skip_char_or_lifetime(c: &[char], i: usize) -> usize {
    if c.get(i + 1) == Some(&'\\') {
        let mut j = i + 3;
        while j < c.len() && c[j] != '\'' {
            j += 1;
        }
        j + 1
    } else if c.get(i + 2) == Some(&'\'') {
        i + 3
    } else {
        i + 1
    }
}

pub fn is_approved(text: &str) -> bool {
    let body = text
        .strip_prefix("//")
        .or_else(|| text.strip_prefix("/*"))
        .unwrap_or(text)
        .trim_start();
    APPROVED.iter().any(|k| body.starts_with(k))
}

/// Lines and text of every comment in `src` that breaks the comment rule.
pub fn violations(src: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut continues_from: Option<usize> = None;
    for c in comments(src) {
        match c.kind {
            Kind::Doc => continues_from = None,
            Kind::Line if is_approved(&c.text) => {
                continues_from = c.own_line.then_some(c.line);
            }
            Kind::Line if c.own_line && continues_from == Some(c.line - 1) => {
                continues_from = Some(c.line);
            }
            Kind::Line | Kind::Block => {
                continues_from = None;
                if !is_approved(&c.text) {
                    out.push((c.line, c.text.trim().to_string()));
                }
            }
        }
    }
    out
}

/// Every `.rs` file under `root`, skipping `target` and hidden directories.
pub fn rust_files(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            if path.is_dir() {
                if name != "target" && !name.starts_with('.') {
                    stack.push(path);
                }
            } else if name.ends_with(".rs") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

pub fn workspace_violations(root: &Path) -> Vec<Violation> {
    rust_files(root)
        .into_iter()
        .flat_map(|file| {
            let src = std::fs::read_to_string(&file).unwrap_or_default();
            let rel = file.strip_prefix(root).unwrap_or(&file).to_path_buf();
            violations(&src)
                .into_iter()
                .map(move |(line, text)| Violation {
                    file: rel.clone(),
                    line,
                    text,
                })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(src: &str) -> Vec<usize> {
        violations(src).into_iter().map(|(l, _)| l).collect()
    }

    #[test]
    fn plain_comments_are_violations() {
        assert_eq!(
            lines("// hello\nfn f() {} // trailing\n/* block */"),
            [1, 2, 3]
        );
    }

    #[test]
    fn approved_keywords_and_docs_are_allowed() {
        let src = "/// doc\n//! inner doc\n/** block doc */\n// TODO: x\n//NOTE: y\n\
                   fn f() {} // CRITICAL: z\n/* SAFETY: w */";
        assert!(violations(src).is_empty());
    }

    #[test]
    fn four_slashes_is_not_a_doc_comment() {
        assert_eq!(lines("//// heading"), [1]);
    }

    #[test]
    fn continuation_lines_follow_an_approved_comment() {
        assert!(violations("// NOTE: first\n// second\n// third").is_empty());
        assert_eq!(lines("// NOTE: first\n\n// detached"), [3]);
        assert_eq!(
            lines("let a = 1; // NOTE: trailing\n// not a continuation"),
            [2]
        );
    }

    #[test]
    fn markers_inside_literals_are_not_comments() {
        let src = r####"
            let url = "https://example.com";
            let raw = r#"// not a comment "quoted""#;
            let bytes = br"/* nor this */";
            let quote = '"';
            let slash = '/';
            fn f<'a>(x: &'a str) -> &'a str { x }
            let esc = "escaped \" // still a string";
        "####;
        assert!(comments(src).is_empty(), "{:?}", comments(src));
    }

    #[test]
    fn nested_block_comments_are_one_comment() {
        let found = comments("/* outer /* inner */ still outer */ fn f() {}");
        assert_eq!(found.len(), 1);
        assert!(found[0].text.ends_with("still outer */"));
    }

    #[test]
    fn line_numbers_count_multiline_strings() {
        assert_eq!(lines("let s = \"a\nb\";\n// here"), [3]);
    }
}
