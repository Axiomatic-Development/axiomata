//! Decisions for the Claude Code hooks: what an agent may not do, and when it may not stop.
//!
//! The guard is a guard rail, not a sandbox. It reads shell commands as a shell would split
//! them, so it catches the direct and the common indirect ways of locking or writing a
//! lockfile, but a script written to a file and then run is out of its sight. Lockfile
//! changes still show in `git diff`.

use vstd::prelude::*;

const LOCK_FILE: &str = "axiomata.lock";
const WRAPPERS: &[&str] = &[
    "sudo", "doas", "env", "command", "builtin", "exec", "time", "nohup", "nice", "xargs",
];
/// Shell words that may come before a command in the same segment.
const KEYWORDS: &[&str] = &[
    "{", "}", "!", "if", "then", "else", "elif", "do", "while", "until",
];
const SHELLS: &[&str] = &["sh", "bash", "zsh", "dash", "ksh", "fish"];
const READ_ONLY: &[&str] = &[
    "cat",
    "head",
    "tail",
    "less",
    "more",
    "grep",
    "egrep",
    "fgrep",
    "rg",
    "wc",
    "diff",
    "bat",
    "file",
    "stat",
    "ls",
    "shasum",
    "sha256sum",
    "md5",
    "md5sum",
    "jq",
];
const GIT_READ_OR_COMMIT: &[&str] = &[
    "diff", "show", "log", "status", "blame", "add", "commit", "ls-files", "grep",
];

pub const LOCK_REASON: &str = "Running `axiomata lock` approves changes to locked axioms, so only a person may do it. Ask the user to run it.";
pub const INSTALL_REASON: &str = "The installed `axiomata` is what the hooks trust to judge your work, so only a person may install or replace it. Ask the user to run `cargo install --locked --git https://github.com/Axiomatic-Development/axiomata --tag <version> axiomata-cli`.";
pub const LOCKFILE_REASON: &str = "axiomata.lock records a person's approval of locked axioms. It changes only when the user runs `axiomata lock`.";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decision {
    Allow,
    /// Allow, but tell the user something.
    Warn(String),
    Deny(String),
}

/// The decision for a tool call, from the hook's `tool_name` and `tool_input`.
pub fn pre_tool_use(tool_name: &str, input: &serde_json::Value) -> Decision {
    match tool_name {
        "Bash" => command(input["command"].as_str().unwrap_or("")),
        "Edit" | "Write" | "MultiEdit" | "NotebookEdit" => {
            let path = input["file_path"]
                .as_str()
                .or_else(|| input["notebook_path"].as_str())
                .unwrap_or("");
            if is_lockfile(path) {
                Decision::Deny(LOCKFILE_REASON.into())
            } else {
                Decision::Allow
            }
        }
        _ => Decision::Allow,
    }
}

/// The decision for a shell command.
pub fn command(cmd: &str) -> Decision {
    let mut reasons = Vec::new();
    analyse(cmd, &mut reasons, 0);
    match reasons.into_iter().next() {
        Some(r) => Decision::Deny(r.into()),
        None => Decision::Allow,
    }
}

verus! {

/// The result of the `axiomata check` the stop hook ran.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckOutcome {
    Passed,
    /// Exit 1: failing axioms, lock violations or duplicate IDs. Carries the report.
    Failed(String),
    /// Exit 2 or worse: it couldn't run (doesn't compile, no axioms). Carries the output.
    Broken(String),
}

/// What the stop hook does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StopVerdict {
    Allow,
    /// Let the agent finish, and warn the user.
    Warn,
    /// Keep the agent working, with the report.
    Block,
}

/// Whether an agent may finish (GUARD-4): blocked the first time it tries while the check
/// fails on changes since the last check, let through with a warning the second time, and
/// never blocked when nothing changed or the check passed.
pub open spec fn may_stop(
    changed: bool,
    outcome: Option<&CheckOutcome>,
    already_blocked: bool,
) -> StopVerdict {
    if !changed {
        StopVerdict::Allow
    } else {
        match outcome {
            None => StopVerdict::Allow,
            Some(CheckOutcome::Passed) => StopVerdict::Allow,
            Some(_) => if already_blocked {
                StopVerdict::Warn
            } else {
                StopVerdict::Block
            },
        }
    }
}

/// Whether an agent may finish, by [`may_stop`] (GUARD-4).
pub fn stop_verdict(changed: bool, outcome: Option<&CheckOutcome>, already_blocked: bool) -> (r:
    StopVerdict)
    ensures
        r == may_stop(changed, outcome, already_blocked),
        r is Block ==> changed && !already_blocked,
        !changed ==> r is Allow,
        outcome matches Some(CheckOutcome::Passed) ==> r is Allow,
{
    if !changed {
        return StopVerdict::Allow;
    }
    match outcome {
        None | Some(CheckOutcome::Passed) => StopVerdict::Allow,
        Some(_) => if already_blocked {
            StopVerdict::Warn
        } else {
            StopVerdict::Block
        },
    }
}

}

/// Whether an agent may finish. `changed`: the working tree differs from what was last
/// checked. `already_blocked`: Claude Code is continuing because this hook blocked before.
/// The verdict is [`stop_verdict`]'s; this adds the words.
pub fn stop(changed: bool, outcome: Option<&CheckOutcome>, already_blocked: bool) -> Decision {
    let problem = match outcome {
        Some(CheckOutcome::Failed(report)) => format!(
            "`axiomata check` fails. Fix the failing axioms, or tell the user why you can't. \
             Don't weaken an axiom or a check to make it pass.\n\n{report}"
        ),
        Some(CheckOutcome::Broken(output)) => {
            format!("`axiomata check` could not run. Fix that before finishing.\n\n{output}")
        }
        _ => String::new(),
    };
    match stop_verdict(changed, outcome, already_blocked) {
        StopVerdict::Allow => Decision::Allow,
        StopVerdict::Warn => Decision::Warn(format!(
            "Finished with `axiomata check` still failing.\n\n{problem}"
        )),
        StopVerdict::Block => Decision::Deny(problem),
    }
}

fn is_lockfile(path: &str) -> bool {
    basename(path) == LOCK_FILE
}

fn basename(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

#[derive(Debug, PartialEq)]
enum Tok {
    Word(String),
    Sep,
    Redirect,
}

/// Splits a command the way a shell would, far enough to find programs, arguments,
/// redirections and command separators.
fn tokenize(cmd: &str) -> Vec<Tok> {
    let chars: Vec<char> = cmd.chars().collect();
    let mut toks = Vec::new();
    let mut word = String::new();
    let mut in_word = false;
    let mut i = 0;
    let flush = |word: &mut String, in_word: &mut bool, toks: &mut Vec<Tok>| {
        if *in_word {
            toks.push(Tok::Word(std::mem::take(word)));
            *in_word = false;
        }
    };
    while i < chars.len() {
        let c = chars[i];
        match c {
            '\'' => {
                in_word = true;
                i += 1;
                while i < chars.len() && chars[i] != '\'' {
                    word.push(chars[i]);
                    i += 1;
                }
            }
            '"' => {
                in_word = true;
                i += 1;
                while i < chars.len() && chars[i] != '"' {
                    if chars[i] == '\\' && i + 1 < chars.len() {
                        i += 1;
                    }
                    word.push(chars[i]);
                    i += 1;
                }
            }
            '\\' => {
                in_word = true;
                if i + 1 < chars.len() {
                    i += 1;
                    if chars[i] != '\n' {
                        word.push(chars[i]);
                    }
                }
            }
            '#' if !in_word => {
                while i < chars.len() && chars[i] != '\n' {
                    i += 1;
                }
                continue;
            }
            ';' | '&' | '|' | '\n' | '(' | ')' | '`' => {
                flush(&mut word, &mut in_word, &mut toks);
                toks.push(Tok::Sep);
            }
            '>' => {
                flush(&mut word, &mut in_word, &mut toks);
                if chars.get(i + 1) == Some(&'>') {
                    i += 1;
                }
                toks.push(Tok::Redirect);
            }
            '<' => flush(&mut word, &mut in_word, &mut toks),
            c if c.is_whitespace() => flush(&mut word, &mut in_word, &mut toks),
            c => {
                in_word = true;
                word.push(c);
            }
        }
        i += 1;
    }
    flush(&mut word, &mut in_word, &mut toks);
    toks
}

/// Text inside `$(...)` and backticks within a word, which the shell runs as commands.
fn substitutions(word: &str) -> Vec<String> {
    let mut found = Vec::new();
    let chars: Vec<char> = word.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '$' && chars.get(i + 1) == Some(&'(') {
            let mut depth = 1;
            let start = i + 2;
            let mut j = start;
            while j < chars.len() && depth > 0 {
                match chars[j] {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    _ => {}
                }
                j += 1;
            }
            let end = if depth == 0 { j - 1 } else { j };
            found.push(chars[start..end].iter().collect());
            i = j;
        } else if chars[i] == '`' {
            let start = i + 1;
            let mut j = start;
            while j < chars.len() && chars[j] != '`' {
                j += 1;
            }
            found.push(chars[start..j].iter().collect());
            i = j + 1;
        } else {
            i += 1;
        }
    }
    found
}

/// An open bracket that [`split_heredocs`] is inside.
#[derive(PartialEq)]
enum Paren {
    Plain,
    Arithmetic,
    Bracket,
}

/// Takes heredoc bodies out of a command. Returns the command without them, and the bodies
/// of unquoted heredocs, where the shell still runs `$(...)` and backticks. Quoted heredocs
/// (`<<'EOF'`, `<<"EOF"`, `<<\EOF`) are plain data and are dropped.
///
/// `<<` inside a comment or an arithmetic context (`$((...))`, `((...))`, `$[...]`) is not
/// a heredoc. A heredoc whose terminator never appears is kept in the command, so that a
/// misread `<<` can only make the guard stricter.
fn split_heredocs(cmd: &str) -> (String, Vec<String>) {
    let chars: Vec<char> = cmd.chars().collect();
    let mut out = String::new();
    let mut live_bodies = Vec::new();
    let mut pending: Vec<(String, bool, bool)> = Vec::new();
    let (mut single, mut double) = (false, false);
    let mut parens: Vec<Paren> = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        let arithmetic = parens
            .iter()
            .any(|p| matches!(p, Paren::Arithmetic | Paren::Bracket));
        if c == '\n' && !single && !double && !pending.is_empty() {
            out.push('\n');
            i += 1;
            for (delimiter, quoted, strip_tabs) in pending.drain(..) {
                let start = i;
                let mut terminated = false;
                let mut body = String::new();
                while i < chars.len() {
                    let end = chars[i..]
                        .iter()
                        .position(|&ch| ch == '\n')
                        .map_or(chars.len(), |p| i + p);
                    let line: String = chars[i..end].iter().collect();
                    i = (end + 1).min(chars.len());
                    let compared = if strip_tabs {
                        line.trim_start_matches('\t')
                    } else {
                        &line
                    };
                    if compared == delimiter {
                        terminated = true;
                        break;
                    }
                    body.push_str(&line);
                    body.push('\n');
                }
                if !terminated {
                    i = start;
                    break;
                }
                if !quoted {
                    live_bodies.push(body);
                }
            }
            continue;
        }
        match c {
            '\'' if !double => single = !single,
            '"' if !single => double = !double,
            '#' if !single
                && !double
                && out
                    .chars()
                    .last()
                    .is_none_or(|p| p.is_whitespace() || ";&|()".contains(p)) =>
            {
                while i < chars.len() && chars[i] != '\n' {
                    out.push(chars[i]);
                    i += 1;
                }
                continue;
            }
            '(' if !single && !double => {
                if chars.get(i + 1) == Some(&'(') {
                    parens.push(Paren::Arithmetic);
                    out.push_str("((");
                    i += 2;
                    continue;
                }
                parens.push(Paren::Plain);
            }
            ')' if !single && !double => {
                if parens.last() == Some(&Paren::Arithmetic) && chars.get(i + 1) == Some(&')') {
                    parens.pop();
                    out.push_str("))");
                    i += 2;
                    continue;
                }
                if parens.last() == Some(&Paren::Plain) {
                    parens.pop();
                }
            }
            '[' if !single && !double && out.ends_with('$') => parens.push(Paren::Bracket),
            ']' if !single && !double && parens.last() == Some(&Paren::Bracket) => {
                parens.pop();
            }
            '\\' if !single && i + 1 < chars.len() => {
                out.push(c);
                out.push(chars[i + 1]);
                i += 2;
                continue;
            }
            '<' if !single
                && !double
                && !arithmetic
                && chars.get(i + 1) == Some(&'<')
                && chars.get(i + 2) != Some(&'<') =>
            {
                let mut j = i + 2;
                let strip_tabs = chars.get(j) == Some(&'-');
                if strip_tabs {
                    j += 1;
                }
                while chars.get(j).is_some_and(|ch| *ch == ' ' || *ch == '\t') {
                    j += 1;
                }
                let mut delimiter = String::new();
                let mut quoted = false;
                while let Some(&ch) = chars.get(j) {
                    match ch {
                        '\'' | '"' => {
                            quoted = true;
                            let close = ch;
                            j += 1;
                            while let Some(&inner) = chars.get(j) {
                                j += 1;
                                if inner == close {
                                    break;
                                }
                                delimiter.push(inner);
                            }
                        }
                        '\\' => {
                            quoted = true;
                            j += 1;
                        }
                        ch if ch.is_whitespace() || ";&|<>()".contains(ch) => break,
                        ch => {
                            delimiter.push(ch);
                            j += 1;
                        }
                    }
                }
                if !delimiter.is_empty() {
                    pending.push((delimiter, quoted, strip_tabs));
                    out.push(' ');
                    i = j;
                    continue;
                }
            }
            _ => {}
        }
        out.push(c);
        i += 1;
    }
    (out, live_bodies)
}

fn analyse(cmd: &str, reasons: &mut Vec<&'static str>, depth: usize) {
    if depth > 8 {
        return;
    }
    let (cmd, live_bodies) = split_heredocs(cmd);
    for body in &live_bodies {
        for inner in substitutions(body) {
            analyse(&inner, reasons, depth + 1);
        }
    }
    let toks = tokenize(&cmd);
    for segment in toks.split(|t| *t == Tok::Sep) {
        let mut words = Vec::new();
        let mut redirect_next = false;
        for tok in segment {
            match tok {
                Tok::Redirect => redirect_next = true,
                Tok::Word(w) if redirect_next => {
                    redirect_next = false;
                    if is_lockfile(w) {
                        reasons.push(LOCKFILE_REASON);
                    }
                }
                Tok::Word(w) => words.push(w.as_str()),
                Tok::Sep => {}
            }
        }
        for w in &words {
            for inner in substitutions(w) {
                analyse(&inner, reasons, depth + 1);
            }
        }
        segment_decision(&words, reasons, depth);
    }
}

fn is_assignment(word: &str) -> bool {
    match word.split_once('=') {
        Some((name, _)) => {
            !name.is_empty()
                && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && !name.starts_with(|c: char| c.is_ascii_digit())
        }
        None => false,
    }
}

fn segment_decision(words: &[&str], reasons: &mut Vec<&'static str>, depth: usize) {
    let mut i = 0;
    while i < words.len() {
        let w = words[i];
        if is_assignment(w) || KEYWORDS.contains(&w) {
            i += 1;
        } else if WRAPPERS.contains(&basename(w)) {
            i += 1;
            while i < words.len()
                && (words[i].starts_with('-') || words[i].chars().all(|c| c.is_ascii_digit()))
            {
                i += 1;
            }
        } else {
            break;
        }
    }
    let Some(&program) = words.get(i) else {
        return;
    };
    let args = &words[i + 1..];
    let base = basename(program);

    if SHELLS.contains(&base)
        && let Some(at) = args
            .iter()
            .position(|a| a.starts_with('-') && !a.starts_with("--") && a.contains('c'))
        && let Some(script) = args.get(at + 1)
    {
        analyse(script, reasons, depth + 1);
    }
    if base == "eval" {
        analyse(&args.join(" "), reasons, depth + 1);
    }

    let first_subcommand = |list: &[&str]| -> Option<String> {
        list.iter()
            .find(|a| !a.starts_with('-') && !a.starts_with('+'))
            .map(|s| s.to_string())
    };
    let runs_lock = match base {
        "axiomata" => first_subcommand(args).as_deref() == Some("lock"),
        "cargo" => {
            args.contains(&"run")
                && args
                    .iter()
                    .any(|a| *a == "axiomata-cli" || *a == "axiomata")
                && args
                    .iter()
                    .position(|a| *a == "--")
                    .and_then(|at| first_subcommand(&args[at + 1..]))
                    .as_deref()
                    == Some("lock")
        }
        _ => false,
    };
    if runs_lock {
        reasons.push(LOCK_REASON);
    }
    if base == "cargo"
        && first_subcommand(args).as_deref() == Some("install")
        && args.iter().any(|a| a.contains("axiomata"))
    {
        reasons.push(INSTALL_REASON);
    }

    if args.iter().any(|a| is_lockfile(a)) {
        let allowed = if base == "git" {
            let mut j = 0;
            while j < args.len() && args[j].starts_with('-') {
                j += if args[j] == "-C" || args[j] == "-c" {
                    2
                } else {
                    1
                };
            }
            args.get(j)
                .is_some_and(|sub| GIT_READ_OR_COMMIT.contains(sub))
        } else {
            READ_ONLY.contains(&base)
        };
        if !allowed {
            reasons.push(LOCKFILE_REASON);
        }
    }
}
