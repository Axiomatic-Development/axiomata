//! Hashes an axiomata check by its meaning, for the lockfile.
//!
//! Changes that can't weaken a check don't change its hash: whitespace, comments, doc
//! comments, and trailing commas (which rustfmt adds and removes).

use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};
use quote::ToTokens;
use sha2::{Digest, Sha256};
use syn::ItemFn;

mod reach;
pub use reach::{CrateRoot, Reach};

/// The check's hash: 16 hex characters.
pub fn check_hash(item: &ItemFn) -> String {
    let mut item = item.clone();
    item.attrs.retain(|a| !a.path().is_ident("doc"));
    let mut canonical = String::new();
    canonical_tokens(item.to_token_stream(), &mut canonical);
    let digest = Sha256::digest(canonical.as_bytes());
    digest.iter().take(8).map(|b| format!("{b:02x}")).collect()
}

fn canonical_tokens(tokens: TokenStream, out: &mut String) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let last = tokens.len().saturating_sub(1);
    for (i, token) in tokens.iter().enumerate() {
        match token {
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                out.push_str(open);
                canonical_tokens(g.stream(), out);
                out.push_str(close);
                out.push(' ');
            }
            TokenTree::Punct(p) if p.as_char() == ',' && i == last => {}
            TokenTree::Punct(p) => {
                out.push(p.as_char());
                if p.spacing() == Spacing::Alone {
                    out.push(' ');
                }
            }
            other => {
                out.push_str(&other.to_string());
                out.push(' ');
            }
        }
    }
}

/// Hash of a set of token streams by meaning: doc comments (at any depth), comments,
/// whitespace and trailing commas don't change it, and neither does the order of the parts.
/// Used for code other than test checks, such as Verus specs (VERUS-2).
pub fn tokens_hash(parts: impl IntoIterator<Item = TokenStream>) -> String {
    digest(parts.into_iter().map(|tokens| {
        let mut s = String::new();
        canonical_tokens(strip_docs(tokens), &mut s);
        s
    }))
}

/// Every identifier in `tokens`, at any depth.
pub fn token_idents(tokens: TokenStream) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    idents(tokens, &mut out);
    out
}

/// Parses `src` as a function and hashes it.
pub fn check_hash_of(src: &str) -> syn::Result<String> {
    Ok(check_hash(&syn::parse_str::<ItemFn>(src)?))
}

/// Hash of what a check uses in its own source file: the items it reaches through names,
/// directly or through other such items. Items are functions, constants, statics, types,
/// macros, and `impl` blocks for types it names (so its proptest generators are included).
/// Code in other files is not: [`Reach`] covers that. The check function itself is left out,
/// since [`check_hash`] covers it. Doc comments, comments and formatting don't change the hash.
pub fn dependency_hash(file_src: &str, check: &str) -> Result<String, String> {
    let file = syn::parse_file(file_src).map_err(|e| format!("could not parse: {e}"))?;
    let mut items = Vec::new();
    collect_items(&file.items, &mut items);
    let (_, included) = own_reach(&items, check)?;
    Ok(digest(
        items
            .iter()
            .zip(&included)
            .filter(|(_, inc)| **inc)
            .map(|(item, _)| canonical_item(item)),
    ))
}

/// Which of a file's items are the check (`.0`) and which it reaches by name (`.1`).
/// The check itself is never in `.1`.
fn own_reach(items: &[&syn::Item], check: &str) -> Result<(Vec<bool>, Vec<bool>), String> {
    let roots: Vec<bool> = items
        .iter()
        .map(|item| matches!(item, syn::Item::Fn(f) if f.sig.ident == check))
        .collect();
    if !roots.contains(&true) {
        return Err(format!("no function `{check}` in the file"));
    }

    let mut names = std::collections::BTreeSet::new();
    for (item, _) in items.iter().zip(&roots).filter(|(_, r)| **r) {
        idents(root_tokens(item), &mut names);
    }

    let mut included = vec![false; items.len()];
    loop {
        let mut grew = false;
        for (i, item) in items.iter().enumerate() {
            if included[i] || roots[i] {
                continue;
            }
            if item_names(item).iter().any(|n| names.contains(n)) {
                included[i] = true;
                grew = true;
                idents(strip_docs(item.to_token_stream()), &mut names);
            }
        }
        if !grew {
            break;
        }
    }
    Ok((roots, included))
}

/// A check function's tokens without its attributes, which name axioms rather than code it
/// uses.
fn root_tokens(item: &syn::Item) -> TokenStream {
    match item {
        syn::Item::Fn(f) => {
            let mut f = f.clone();
            f.attrs.clear();
            f.to_token_stream()
        }
        other => other.to_token_stream(),
    }
}

fn canonical_item(item: &syn::Item) -> String {
    let mut s = String::new();
    canonical_tokens(strip_docs(item.to_token_stream()), &mut s);
    s
}

/// 16 hex characters of the SHA-256 of the sorted parts, one per line.
fn digest(parts: impl Iterator<Item = String>) -> String {
    let mut parts: Vec<String> = parts.collect();
    parts.sort();
    let digest = Sha256::digest(parts.join("\n").as_bytes());
    digest.iter().take(8).map(|b| format!("{b:02x}")).collect()
}

fn collect_items<'a>(items: &'a [syn::Item], out: &mut Vec<&'a syn::Item>) {
    for item in items {
        if let syn::Item::Mod(m) = item {
            if let Some((_, inner)) = &m.content {
                collect_items(inner, out);
            }
        } else {
            out.push(item);
        }
    }
}

/// The names by which other code can reach an item.
fn item_names(item: &syn::Item) -> Vec<String> {
    use syn::Item;
    let name = match item {
        Item::Fn(i) => Some(&i.sig.ident),
        Item::Const(i) => Some(&i.ident),
        Item::Static(i) => Some(&i.ident),
        Item::Struct(i) => Some(&i.ident),
        Item::Enum(i) => Some(&i.ident),
        Item::Union(i) => Some(&i.ident),
        Item::Type(i) => Some(&i.ident),
        Item::Trait(i) => Some(&i.ident),
        Item::Macro(i) => i.ident.as_ref(),
        Item::Impl(i) => {
            return match &*i.self_ty {
                syn::Type::Path(p) => p
                    .path
                    .segments
                    .last()
                    .map(|s| vec![s.ident.to_string()])
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
        }
        _ => None,
    };
    name.map(|n| vec![n.to_string()]).unwrap_or_default()
}

fn idents(tokens: TokenStream, out: &mut std::collections::BTreeSet<String>) {
    for token in tokens {
        match token {
            TokenTree::Ident(i) => {
                out.insert(i.to_string());
            }
            TokenTree::Group(g) => idents(g.stream(), out),
            _ => {}
        }
    }
}

/// Removes `#[doc = ...]` and `#![doc = ...]` attributes, at any depth.
fn strip_docs(tokens: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if let TokenTree::Punct(p) = &tokens[i]
            && p.as_char() == '#'
        {
            let bang =
                matches!(&tokens.get(i + 1), Some(TokenTree::Punct(b)) if b.as_char() == '!');
            let at = if bang { i + 2 } else { i + 1 };
            if let Some(TokenTree::Group(g)) = tokens.get(at)
                && g.delimiter() == Delimiter::Bracket
                && matches!(g.stream().into_iter().next(), Some(TokenTree::Ident(id)) if id == "doc")
            {
                i = at + 1;
                continue;
            }
        }
        out.push(match &tokens[i] {
            TokenTree::Group(g) => {
                let mut ng = proc_macro2::Group::new(g.delimiter(), strip_docs(g.stream()));
                ng.set_span(g.span());
                TokenTree::Group(ng)
            }
            other => other.clone(),
        });
        i += 1;
    }
    out.into_iter().collect()
}
