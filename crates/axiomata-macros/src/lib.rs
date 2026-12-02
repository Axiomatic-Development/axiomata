//! Procedural macros for axiomata. Use them through the `axiomata` crate.

use proc_macro::TokenStream;
use proc_macro2::{Delimiter, Spacing, Span, TokenStream as TokenStream2, TokenTree};
use quote::{ToTokens, format_ident, quote, quote_spanned};
use sha2::{Digest, Sha256};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{
    Attribute, Expr, ExprLit, FnArg, Ident, ItemFn, Lit, LitStr, Meta, Path, Token, Visibility,
    braced, bracketed, parse_macro_input,
};

struct AxiomDef {
    docs: Vec<String>,
    doc_attrs: Vec<Attribute>,
    vis: Visibility,
    name: Ident,
    kind: Ident,
    id: Option<LitStr>,
    state: Option<Ident>,
    origin: Option<Ident>,
    depends: Vec<Path>,
    formal: Option<LitStr>,
    why: Option<LitStr>,
}

struct AxiomBlock {
    defs: Vec<AxiomDef>,
}

impl Parse for AxiomBlock {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut defs = Vec::new();
        while !input.is_empty() {
            defs.push(input.parse()?);
        }
        Ok(AxiomBlock { defs })
    }
}

impl Parse for AxiomDef {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let mut docs = Vec::new();
        let mut doc_attrs = Vec::new();
        for attr in attrs {
            if !attr.path().is_ident("doc") {
                return Err(syn::Error::new_spanned(
                    attr,
                    "only doc comments are allowed on an axiom",
                ));
            }
            if let Meta::NameValue(nv) = &attr.meta
                && let Expr::Lit(ExprLit {
                    lit: Lit::Str(s), ..
                }) = &nv.value
            {
                docs.push(s.value());
            }
            doc_attrs.push(attr);
        }
        let vis: Visibility = input.parse()?;
        let name: Ident = input.parse()?;
        input.parse::<Token![:]>()?;
        let kind: Ident = input.parse()?;
        if kind != "assumption" && kind != "invariant" {
            return Err(syn::Error::new_spanned(
                &kind,
                "an axiom's kind is `assumption` or `invariant`",
            ));
        }
        if docs.iter().all(|d| d.trim().is_empty()) {
            return Err(syn::Error::new_spanned(
                &name,
                "every axiom needs a doc comment (`/// ...`) stating it in prose",
            ));
        }

        let body;
        braced!(body in input);
        let mut def = AxiomDef {
            docs,
            doc_attrs,
            vis,
            name,
            kind,
            id: None,
            state: None,
            origin: None,
            depends: Vec::new(),
            formal: None,
            why: None,
        };
        while !body.is_empty() {
            let key: Ident = body.parse()?;
            body.parse::<Token![:]>()?;
            match key.to_string().as_str() {
                "id" => def.id = Some(body.parse()?),
                "state" => {
                    let v: Ident = body.parse()?;
                    if !["proposed", "accepted", "locked", "retired"]
                        .contains(&v.to_string().as_str())
                    {
                        return Err(syn::Error::new_spanned(
                            v,
                            "state is one of `proposed`, `accepted`, `locked`, `retired`",
                        ));
                    }
                    def.state = Some(v);
                }
                "origin" => {
                    let v: Ident = body.parse()?;
                    if v != "human" && v != "agent" {
                        return Err(syn::Error::new_spanned(v, "origin is `human` or `agent`"));
                    }
                    def.origin = Some(v);
                }
                "depends" => {
                    let list;
                    bracketed!(list in body);
                    let paths: Punctuated<Path, Token![,]> =
                        list.parse_terminated(Path::parse, Token![,])?;
                    def.depends = paths.into_iter().collect();
                }
                "formal" => def.formal = Some(body.parse()?),
                "why" => def.why = Some(body.parse()?),
                other => {
                    return Err(syn::Error::new_spanned(
                        &key,
                        format!(
                            "unknown field `{other}`; expected id, state, origin, depends, formal or why"
                        ),
                    ));
                }
            }
            if !body.is_empty() {
                body.parse::<Token![,]>()?;
            }
        }
        Ok(def)
    }
}

/// `LEDGER_1` -> `LEDGER-1`.
fn default_id(name: &Ident) -> String {
    name.to_string().replace('_', "-")
}

/// Joins doc-comment lines into one statement: lines join with spaces, blank lines start paragraphs.
fn statement(docs: &[String]) -> String {
    let mut paragraphs: Vec<String> = vec![String::new()];
    for line in docs {
        let line = line.trim();
        if line.is_empty() {
            if !paragraphs.last().unwrap().is_empty() {
                paragraphs.push(String::new());
            }
        } else {
            let p = paragraphs.last_mut().unwrap();
            if !p.is_empty() {
                p.push(' ');
            }
            p.push_str(line);
        }
    }
    paragraphs.retain(|p| !p.is_empty());
    paragraphs.join("\n\n")
}

fn capitalised(ident: &Ident) -> Ident {
    let s = ident.to_string();
    let mut chars = s.chars();
    let first = chars.next().unwrap().to_ascii_uppercase();
    Ident::new(&format!("{first}{}", chars.as_str()), ident.span())
}

/// Declares axioms. Each becomes a constant (`LEDGER_1`) that checks refer to.
///
/// ```ignore
/// axiomata::axioms! {
///     /// Every transaction balances: total debits equal total credits.
///     LEDGER_1: invariant {
///         state: locked,              // proposed (default) | accepted | locked | retired
///         origin: human,              // human (default) | agent
///         depends: [STACK_2],         // other axioms, by path; checked by the compiler
///         formal: "∀ t : Σ debits(t) = Σ credits(t)",
///         why: "An unbalanced transaction creates or destroys money.",
///     }
/// }
/// ```
///
/// The ID is the constant's name with `_` replaced by `-` (`LEDGER-1`), unless
/// `id: "..."` is given. Give `id` when renaming a constant, so the ID stays the same.
#[proc_macro]
pub fn axioms(input: TokenStream) -> TokenStream {
    let block = parse_macro_input!(input as AxiomBlock);
    if block.defs.is_empty() {
        return quote! {}.into();
    }

    let mut items = Vec::new();
    let mut names = Vec::new();
    for def in &block.defs {
        let AxiomDef {
            doc_attrs,
            vis,
            name,
            ..
        } = def;
        let id = def
            .id
            .as_ref()
            .map(|l| l.value())
            .unwrap_or_else(|| default_id(name));
        let kind = capitalised(&def.kind);
        let state = capitalised(
            def.state
                .as_ref()
                .unwrap_or(&Ident::new("proposed", Span::call_site())),
        );
        let origin = capitalised(
            def.origin
                .as_ref()
                .unwrap_or(&Ident::new("human", Span::call_site())),
        );
        let stmt = statement(&def.docs);
        let formal = match &def.formal {
            Some(f) => quote! { ::core::option::Option::Some(#f) },
            None => quote! { ::core::option::Option::None },
        };
        let why = match &def.why {
            Some(w) => quote! { ::core::option::Option::Some(#w) },
            None => quote! { ::core::option::Option::None },
        };
        let depends = &def.depends;
        let span = name.span();
        let location = quote_spanned! {span=> file: ::core::file!(), line: ::core::line!(), };
        items.push(quote! {
            #(#doc_attrs)*
            #vis const #name: ::axiomata::Axiom = ::axiomata::Axiom {
                id: #id,
                kind: ::axiomata::Kind::#kind,
                state: ::axiomata::State::#state,
                origin: ::axiomata::Origin::#origin,
                statement: #stmt,
                formal: #formal,
                why: #why,
                depends: &[#(&#depends),*],
                #location
            };
        });
        names.push(name.clone());
    }

    let registry = format_ident!(
        "__axiomata_registry_{}",
        names[0].to_string().to_lowercase()
    );
    quote! {
        #(#items)*

        #[cfg(test)]
        #[test]
        #[doc(hidden)]
        fn #registry() {
            ::axiomata::__rt::register(&[#(&#names),*], ::core::module_path!());
        }
    }
    .into()
}

struct AxiomList(Vec<Path>);

impl Parse for AxiomList {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let paths: Punctuated<Path, Token![,]> = Punctuated::parse_terminated(input)?;
        if paths.is_empty() {
            return Err(
                input.error("name the axiom(s) this check supports, e.g. `#[property(LEDGER_1)]`")
            );
        }
        Ok(AxiomList(paths.into_iter().collect()))
    }
}

/// Hash of a check's meaning, for the lockfile. Changes that can't weaken a check are
/// ignored: whitespace, comments, doc comments, and trailing commas (which rustfmt adds and
/// removes).
fn hash(item: &ItemFn) -> String {
    let mut item = item.clone();
    item.attrs.retain(|a| !a.path().is_ident("doc"));
    let mut canonical = String::new();
    canonical_tokens(item.to_token_stream(), &mut canonical);
    let digest = Sha256::digest(canonical.as_bytes());
    digest.iter().take(8).map(|b| format!("{b:02x}")).collect()
}

fn canonical_tokens(tokens: TokenStream2, out: &mut String) {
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

fn meta(item: &ItemFn, tier: &str) -> TokenStream2 {
    let name = item.sig.ident.to_string();
    let tier = Ident::new(tier, Span::call_site());
    let h = hash(item);
    let span = item.sig.ident.span();
    let location = quote_spanned! {span=> file: ::core::file!(), line: ::core::line!(), };
    quote! {
        ::axiomata::__rt::CheckMeta {
            name: #name,
            module: ::core::module_path!(),
            tier: ::axiomata::Tier::#tier,
            hash: #h,
            #location
        }
    }
}

fn reject_args(item: &ItemFn, what: &str) -> Option<TokenStream> {
    if !item.sig.inputs.is_empty() {
        return Some(
            syn::Error::new_spanned(
                &item.sig.inputs,
                format!("{what} checks take no arguments; use #[property] for generated inputs"),
            )
            .to_compile_error()
            .into(),
        );
    }
    None
}

/// A concrete test case supporting one or more axioms. Becomes a `#[test]`.
///
/// ```ignore
/// #[axiomata::example(LEDGER_1)]
/// fn unbalanced_transaction_is_rejected() {
///     assert!(Transaction::new(vec![debit(1, 100), credit(2, 90)]).is_err());
/// }
/// ```
#[proc_macro_attribute]
pub fn example(attr: TokenStream, item: TokenStream) -> TokenStream {
    let AxiomList(axioms) = parse_macro_input!(attr as AxiomList);
    let item = parse_macro_input!(item as ItemFn);
    if let Some(err) = reject_args(&item, "example") {
        return err;
    }
    let meta = meta(&item, "Example");
    let ItemFn {
        attrs,
        vis,
        sig,
        block,
    } = &item;
    quote! {
        #[test]
        #(#attrs)*
        #vis #sig {
            ::axiomata::__rt::run_check(&[#(&#axioms),*], #meta, || #block);
        }
    }
    .into()
}

/// A property checked over generated inputs with proptest. Each argument is
/// generated from its type's `Arbitrary` implementation. Use `prop_assert!` and
/// friends in the body.
///
/// ```ignore
/// #[axiomata::property(LEDGER_2)]
/// fn trial_balance_is_zero(txs: Vec<Transaction>) {
///     let mut ledger = Ledger::new();
///     for t in txs { ledger.post(t); }
///     prop_assert_eq!(ledger.trial_balance(), 0);
/// }
/// ```
#[proc_macro_attribute]
pub fn property(attr: TokenStream, item: TokenStream) -> TokenStream {
    let AxiomList(axioms) = parse_macro_input!(attr as AxiomList);
    let item = parse_macro_input!(item as ItemFn);
    if item.sig.inputs.is_empty() {
        return syn::Error::new_spanned(
            &item.sig,
            "a property needs at least one generated argument; use #[example] for a fixed case",
        )
        .to_compile_error()
        .into();
    }
    let mut pats = Vec::new();
    let mut strategies = Vec::new();
    for arg in &item.sig.inputs {
        match arg {
            FnArg::Typed(pt) => {
                let pat = &pt.pat;
                let ty = &pt.ty;
                pats.push(quote! { #pat });
                strategies.push(quote! { ::axiomata::__rt::proptest::arbitrary::any::<#ty>() });
            }
            FnArg::Receiver(r) => {
                return syn::Error::new_spanned(r, "a property cannot take `self`")
                    .to_compile_error()
                    .into();
            }
        }
    }
    let meta = meta(&item, "Property");
    let ItemFn {
        attrs,
        vis,
        sig,
        block,
    } = &item;
    let ident = &sig.ident;
    quote! {
        #[test]
        #(#attrs)*
        #vis fn #ident() {
            ::axiomata::__rt::run_check(&[#(&#axioms),*], #meta, || {
                let config = ::axiomata::__rt::proptest::test_runner::Config {
                    source_file: ::core::option::Option::Some(::core::file!()),
                    ..::axiomata::__rt::proptest::test_runner::Config::default()
                };
                let mut runner = ::axiomata::__rt::proptest::test_runner::TestRunner::new(config);
                let result = runner.run(&(#(#strategies,)*), |(#(#pats,)*)| {
                    let _: () = #block;
                    ::core::result::Result::Ok(())
                });
                if let ::core::result::Result::Err(e) = result {
                    ::core::panic!("{}", e);
                }
            });
        }
    }
    .into()
}

/// A Kani proof harness supporting one or more axioms. Under `cargo kani` it is a
/// `#[kani::proof]`; under `cargo test` it only records that the proof exists.
/// Other attributes (such as `#[kani::unwind(4)]`) are kept on the harness.
///
/// ```ignore
/// #[axiomata::proof(LEDGER_1)]
/// fn two_entry_transactions_balance() {
///     let a: u64 = kani::any();
///     // ...
/// }
/// ```
///
/// The crate needs `unexpected_cfgs = { level = "warn", check-cfg = ["cfg(kani)"] }`
/// under `[lints.rust]` in its Cargo.toml.
#[proc_macro_attribute]
pub fn proof(attr: TokenStream, item: TokenStream) -> TokenStream {
    let AxiomList(axioms) = parse_macro_input!(attr as AxiomList);
    let item = parse_macro_input!(item as ItemFn);
    if let Some(err) = reject_args(&item, "proof") {
        return err;
    }
    let meta = meta(&item, "Proof");
    let ItemFn {
        attrs,
        vis,
        sig,
        block,
    } = &item;
    let stub = format_ident!("__axiomata_proof_{}", sig.ident);
    quote! {
        #[cfg(kani)]
        #[kani::proof]
        #(#attrs)*
        #vis #sig #block

        #[cfg(test)]
        #[test]
        #[doc(hidden)]
        fn #stub() {
            ::axiomata::__rt::declare_proof(&[#(&#axioms),*], #meta);
        }
    }
    .into()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(src: &str) -> String {
        hash(&syn::parse_str::<ItemFn>(src).unwrap())
    }

    #[test]
    fn formatting_and_trailing_commas_do_not_change_the_hash() {
        let a = h("fn c() { let e = vec![E { a: 1, b: 2 }]; f(x, y); }");
        let b = h(
            "fn c() {\n    let e = vec![\n        E {\n            a: 1,\n            b: 2,\n        },\n    ];\n    f(x, y,);\n}",
        );
        assert_eq!(a, b);
    }

    #[test]
    fn doc_comments_do_not_change_the_hash() {
        assert_eq!(
            h("fn c() { f(); }"),
            h("/// Explains the check.\nfn c() { f(); }")
        );
    }

    #[test]
    fn changes_in_meaning_change_the_hash() {
        let base = h("fn c() { assert_eq!(a, b); }");
        assert_ne!(base, h("fn c() { assert!(a >= b); }"));
        assert_ne!(base, h("#[ignore] fn c() { assert_eq!(a, b); }"));
        assert_ne!(h("fn c() { a::b(); }"), h("fn c() { a::c(); }"));
    }
}
