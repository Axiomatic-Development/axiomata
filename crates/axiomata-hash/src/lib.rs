//! Hashes an axiomata check by its meaning, for the lockfile.
//!
//! Changes that can't weaken a check don't change its hash: whitespace, comments, doc
//! comments, and trailing commas (which rustfmt adds and removes).

use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};
use quote::ToTokens;
use sha2::{Digest, Sha256};
use syn::ItemFn;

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

/// Parses `src` as a function and hashes it.
pub fn check_hash_of(src: &str) -> syn::Result<String> {
    Ok(check_hash(&syn::parse_str::<ItemFn>(src)?))
}
