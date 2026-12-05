//! Changes an axiom's `state` in its `axioms!` block, leaving the rest of the file as it was
//! (EDIT-1).

use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};

/// The `state` of axiom `id` in `src`: what its block says, or `proposed` when it says
/// nothing.
pub fn state_of(src: &str, id: &str) -> Result<String, String> {
    let body = find(src, id)?;
    Ok(state_field(&body)
        .map(|(_, value)| value)
        .unwrap_or_else(|| "proposed".into()))
}

/// `src` with axiom `id`'s `state` set to `state`. `src` must declare exactly one axiom with
/// that ID. An existing `state` field has its value replaced; otherwise a `state` field is
/// added as the block's first field, indented like the next one. Every other byte of `src` is
/// kept.
pub fn set_state(src: &str, id: &str, state: &str) -> Result<String, String> {
    let body = find(src, id)?;
    let mut out = String::with_capacity(src.len() + 16);
    if let Some((range, _)) = state_field(&body) {
        out.push_str(&src[..range.start]);
        out.push_str(state);
        out.push_str(&src[range.end..]);
        return Ok(out);
    }
    match body.stream().into_iter().next() {
        Some(first) => {
            let at = first.span().byte_range().start;
            let line_start = src[..at].rfind('\n').map_or(0, |i| i + 1);
            let indent = &src[line_start..at];
            let indent = if indent.trim().is_empty() { indent } else { "" };
            out.push_str(&src[..at]);
            out.push_str(&format!("state: {state},\n{indent}"));
            out.push_str(&src[at..]);
        }
        None => {
            let at = body.span_open().byte_range().end;
            out.push_str(&src[..at]);
            out.push_str(&format!(" state: {state}, "));
            out.push_str(&src[at..]);
        }
    }
    Ok(out)
}

/// The body of the one axiom in `src` whose ID is `id`.
fn find(src: &str, id: &str) -> Result<Group, String> {
    let tokens: TokenStream = src
        .parse()
        .map_err(|e| format!("cannot read the file as Rust tokens: {e}"))?;
    let mut found = Vec::new();
    search(tokens, id, &mut found);
    match found.len() {
        1 => Ok(found.remove(0)),
        0 => Err(format!(
            "no axiom {id} is declared in this file any more; run `axiomata check` and try again"
        )),
        n => Err(format!("{n} axioms named {id} are declared in this file")),
    }
}

fn search(tokens: TokenStream, id: &str, found: &mut Vec<Group>) {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    for (i, tree) in trees.iter().enumerate() {
        if let [
            TokenTree::Ident(name),
            TokenTree::Punct(colon),
            TokenTree::Ident(kind),
            TokenTree::Group(body),
            ..,
        ] = &trees[i..]
            && colon.as_char() == ':'
            && (kind == "invariant" || kind == "assumption")
            && body.delimiter() == Delimiter::Brace
            && declared_id(&name.to_string(), body) == id
        {
            found.push(body.clone());
        }
        if let TokenTree::Group(g) = tree {
            search(g.stream(), id, found);
        }
    }
}

/// The ID an axiom declares: its `id` field, or its name with `_` read as `-`.
fn declared_id(name: &str, body: &Group) -> String {
    let fields: Vec<TokenTree> = body.stream().into_iter().collect();
    for window in fields.windows(3) {
        if let [
            TokenTree::Ident(key),
            TokenTree::Punct(colon),
            TokenTree::Literal(value),
        ] = window
            && key == "id"
            && colon.as_char() == ':'
        {
            return value.to_string().trim_matches('"').to_string();
        }
    }
    name.replace('_', "-")
}

/// The byte range of the `state` field's value, and the value, if the block has one.
fn state_field(body: &Group) -> Option<(std::ops::Range<usize>, String)> {
    let fields: Vec<TokenTree> = body.stream().into_iter().collect();
    for (i, field) in fields.iter().enumerate() {
        let at_field_start =
            i == 0 || matches!(&fields[i - 1], TokenTree::Punct(p) if p.as_char() == ',');
        if let (
            true,
            TokenTree::Ident(key),
            Some(TokenTree::Punct(colon)),
            Some(TokenTree::Ident(value)),
        ) = (at_field_start, field, fields.get(i + 1), fields.get(i + 2))
            && key == "state"
            && colon.as_char() == ':'
        {
            return Some((value.span().byte_range(), value.to_string()));
        }
    }
    None
}
