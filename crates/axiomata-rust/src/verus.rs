//! The Verus backend: reads a crate's `verus!` code, hashes the specs an axiom names
//! (VERUS-2), finds trusted escapes (VERUS-3), reads Verus's results (VERUS-4) and decides
//! each Verus check (VERUS-1).

use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use verus_syn::visit::Visit;
use verus_syn::{Attribute, FnMode, ImplItem, Item, Signature, TraitItem, Type};
use vstd::prelude::*;

/// What part of an item a spec hash covers when the item is reached.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// A `spec fn`: its definition is part of what's claimed, so the whole item counts.
    Spec,
    /// A `proof fn` (lemma): its statement counts; its proof is checked by Verus.
    Proof,
    /// An executable function: its signature and contract count; its body is checked by Verus.
    Exec,
    /// A type, constant or trait: the whole item counts.
    Data,
}

/// One item of a crate's `verus!` code.
#[derive(Debug, Clone)]
pub struct SpecItem {
    /// Path from the crate root, without the crate name: `ledger::Transaction::new`.
    pub path: String,
    /// The item's own name: `new`.
    pub name: String,
    /// For items in an `impl` block, the last segment of the type it's for: `Transaction`.
    pub owner: Option<String>,
    pub mode: Mode,
    /// What a spec hash covers when this item is reached, without doc comments.
    pub contract: TokenStream,
    /// The whole item, for the hash of a trusted item.
    pub full: TokenStream,
    pub file: PathBuf,
    pub line: usize,
}

/// A place where Verus is told to trust something instead of checking it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Escape {
    /// Path of the item it's in or on, from the crate root, without the crate name. For an
    /// `assume_specification`, the module path followed by the specified function's name.
    pub item: String,
    /// What it is, e.g. `#[verifier::external_body]` or `assume(...)`.
    pub what: String,
    pub file: PathBuf,
    pub line: usize,
}

/// Everything read from one crate's `verus!` code.
#[derive(Debug, Default)]
pub struct CrateSpecs {
    pub items: Vec<SpecItem>,
    pub escapes: Vec<Escape>,
    /// Files that couldn't be read or parsed.
    pub problems: Vec<String>,
}

/// A path written in an axiom (`crate::ledger::Transaction::new`) as a path from the crate
/// root without the crate name (`ledger::Transaction::new`).
pub fn relative(path: &str) -> &str {
    path.strip_prefix("crate::").unwrap_or(path)
}

/// Reads the crate whose root file is `root`, following `mod` declarations. `display` turns a
/// file path into the form shown in reports.
pub fn scan_crate(
    root: &Path,
    read: &dyn Fn(&Path) -> Option<String>,
    display: &dyn Fn(&Path) -> PathBuf,
) -> CrateSpecs {
    let mut specs = CrateSpecs::default();
    let mut seen = BTreeSet::new();
    scan_file(root, &[], true, read, display, &mut specs, &mut seen);
    specs
}

fn scan_file(
    file: &Path,
    module: &[String],
    mod_rs: bool,
    read: &dyn Fn(&Path) -> Option<String>,
    display: &dyn Fn(&Path) -> PathBuf,
    specs: &mut CrateSpecs,
    seen: &mut BTreeSet<PathBuf>,
) {
    if !seen.insert(file.to_path_buf()) {
        return;
    }
    let Some(src) = read(file) else {
        return;
    };
    let parsed = match verus_syn::parse_file(&src) {
        Ok(f) => f,
        Err(e) => {
            specs
                .problems
                .push(format!("could not parse {}: {e}", display(file).display()));
            return;
        }
    };
    let ctx = FileCtx {
        file,
        shown: display(file),
        mod_rs,
        read,
        display,
    };
    walk(&ctx, &parsed.items, module, false, specs, seen);
}

struct FileCtx<'a> {
    file: &'a Path,
    shown: PathBuf,
    /// Whether `mod x;` in this file looks for `x.rs` beside it (a crate root or `mod.rs`)
    /// rather than in a directory named after the file.
    mod_rs: bool,
    read: &'a dyn Fn(&Path) -> Option<String>,
    display: &'a dyn Fn(&Path) -> PathBuf,
}

fn walk(
    ctx: &FileCtx,
    items: &[Item],
    module: &[String],
    in_verus: bool,
    specs: &mut CrateSpecs,
    seen: &mut BTreeSet<PathBuf>,
) {
    for item in items {
        match item {
            Item::Macro(m) if m.mac.path.is_ident("verus") => {
                match verus_syn::parse2::<verus_syn::File>(m.mac.tokens.clone()) {
                    Ok(body) => walk(ctx, &body.items, module, true, specs, seen),
                    Err(e) => specs.problems.push(format!(
                        "could not parse the verus! block in {}: {e}",
                        ctx.shown.display()
                    )),
                }
            }
            Item::Mod(m) => {
                let mut inner = module.to_vec();
                inner.push(m.ident.to_string());
                if in_verus {
                    attr_escapes(ctx, &m.attrs, &inner.join("::"), specs);
                }
                match &m.content {
                    Some((_, items)) => walk(ctx, items, &inner, in_verus, specs, seen),
                    None => {
                        let (file, mod_rs) = module_file(ctx, &m.attrs, &m.ident.to_string());
                        if let Some(file) = file {
                            scan_file(&file, &inner, mod_rs, ctx.read, ctx.display, specs, seen);
                        }
                    }
                }
            }
            _ if in_verus => verus_item(ctx, item, module, specs),
            _ => {}
        }
    }
}

/// The file a `mod name;` declaration in `ctx.file` refers to, and whether it is a `mod.rs`.
fn module_file(ctx: &FileCtx, attrs: &[Attribute], name: &str) -> (Option<PathBuf>, bool) {
    let dir = ctx.file.parent().unwrap_or(Path::new(""));
    for attr in attrs {
        if attr.path().is_ident("path")
            && let verus_syn::Meta::NameValue(nv) = &attr.meta
            && let verus_syn::Expr::Lit(lit) = &nv.value
            && let verus_syn::Lit::Str(s) = &lit.lit
        {
            return (Some(dir.join(s.value())), true);
        }
    }
    let base = if ctx.mod_rs {
        dir.to_path_buf()
    } else {
        let stem = ctx.file.file_stem().unwrap_or_default();
        dir.join(stem)
    };
    let flat = base.join(format!("{name}.rs"));
    if (ctx.read)(&flat).is_some() {
        return (Some(flat), false);
    }
    let nested = base.join(name).join("mod.rs");
    if (ctx.read)(&nested).is_some() {
        return (Some(nested), true);
    }
    (None, false)
}

fn join(module: &[String], rest: &[&str]) -> String {
    module
        .iter()
        .map(String::as_str)
        .chain(rest.iter().copied())
        .collect::<Vec<_>>()
        .join("::")
}

fn without_docs(attrs: &[Attribute]) -> Vec<&Attribute> {
    attrs.iter().filter(|a| !a.path().is_ident("doc")).collect()
}

fn fn_mode(sig: &Signature) -> Mode {
    match sig.mode {
        FnMode::Spec(_) | FnMode::SpecChecked(_) => Mode::Spec,
        FnMode::Proof(_) | FnMode::ProofAxiom(_) => Mode::Proof,
        FnMode::Exec(_) | FnMode::Default => Mode::Exec,
    }
}

/// The last path segment of an `impl` block's type, e.g. `Transaction` for `impl View for
/// Transaction` or `impl<T> Wrapper<T>`.
fn type_name(ty: &Type) -> Option<String> {
    match ty {
        Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        Type::Reference(r) => type_name(&r.elem),
        _ => None,
    }
}

fn line_of(ident: &proc_macro2::Ident) -> usize {
    ident.span().start().line
}

#[allow(clippy::too_many_arguments)]
fn push_fn(
    ctx: &FileCtx,
    specs: &mut CrateSpecs,
    module: &[String],
    owner: Option<&str>,
    attrs: &[Attribute],
    vis: TokenStream,
    sig: &Signature,
    full: TokenStream,
) {
    let name = sig.ident.to_string();
    let path = match owner {
        Some(o) => join(module, &[o, &name]),
        None => join(module, &[&name]),
    };
    let mode = fn_mode(sig);
    let kept = without_docs(attrs);
    let contract = match mode {
        Mode::Spec | Mode::Data => full.clone(),
        Mode::Proof | Mode::Exec => quote!(#(#kept)* #vis #sig),
    };
    attr_escapes(ctx, attrs, &path, specs);
    if matches!(sig.mode, FnMode::ProofAxiom(_)) {
        specs.escapes.push(Escape {
            item: path.clone(),
            what: "axiom fn".into(),
            file: ctx.shown.clone(),
            line: line_of(&sig.ident),
        });
    }
    specs.items.push(SpecItem {
        path,
        name,
        owner: owner.map(String::from),
        mode,
        contract,
        full,
        file: ctx.shown.clone(),
        line: line_of(&sig.ident),
    });
}

fn verus_item(ctx: &FileCtx, item: &Item, module: &[String], specs: &mut CrateSpecs) {
    match item {
        Item::Fn(f) => {
            let mut whole = f.clone();
            whole.attrs.retain(|a| !a.path().is_ident("doc"));
            body_escapes(
                ctx,
                &f.block,
                &join(module, &[&f.sig.ident.to_string()]),
                specs,
            );
            push_fn(
                ctx,
                specs,
                module,
                None,
                &f.attrs,
                f.vis.to_token_stream(),
                &f.sig,
                whole.to_token_stream(),
            );
        }
        Item::Impl(i) => {
            let owner = type_name(&i.self_ty);
            let owner_name = owner.clone().unwrap_or_else(|| "_".into());
            attr_escapes(ctx, &i.attrs, &join(module, &[&owner_name]), specs);
            for impl_item in &i.items {
                match impl_item {
                    ImplItem::Fn(f) => {
                        let mut whole = f.clone();
                        whole.attrs.retain(|a| !a.path().is_ident("doc"));
                        let path = join(module, &[&owner_name, &f.sig.ident.to_string()]);
                        body_escapes(ctx, &f.block, &path, specs);
                        push_fn(
                            ctx,
                            specs,
                            module,
                            Some(&owner_name),
                            &f.attrs,
                            f.vis.to_token_stream(),
                            &f.sig,
                            whole.to_token_stream(),
                        );
                    }
                    ImplItem::Const(c) => {
                        let mut c = c.clone();
                        c.attrs.retain(|a| !a.path().is_ident("doc"));
                        let tokens = c.to_token_stream();
                        specs.items.push(SpecItem {
                            path: join(module, &[&owner_name, &c.ident.to_string()]),
                            name: c.ident.to_string(),
                            owner: Some(owner_name.clone()),
                            mode: Mode::Data,
                            contract: tokens.clone(),
                            full: tokens,
                            file: ctx.shown.clone(),
                            line: line_of(&c.ident),
                        });
                    }
                    _ => {}
                }
            }
        }
        Item::Trait(t) => {
            let name = t.ident.to_string();
            let path = join(module, &[&name]);
            attr_escapes(ctx, &t.attrs, &path, specs);
            for trait_item in &t.items {
                if let TraitItem::Fn(f) = trait_item {
                    attr_escapes(
                        ctx,
                        &f.attrs,
                        &join(module, &[&name, &f.sig.ident.to_string()]),
                        specs,
                    );
                    if let Some(block) = &f.default {
                        body_escapes(
                            ctx,
                            block,
                            &join(module, &[&name, &f.sig.ident.to_string()]),
                            specs,
                        );
                    }
                }
            }
            let mut whole = t.clone();
            whole.attrs.retain(|a| !a.path().is_ident("doc"));
            data(
                ctx,
                specs,
                path,
                name,
                whole.to_token_stream(),
                line_of(&t.ident),
            );
        }
        Item::Struct(s) => {
            let mut whole = s.clone();
            whole.attrs.retain(|a| !a.path().is_ident("doc"));
            let name = s.ident.to_string();
            attr_escapes(ctx, &s.attrs, &join(module, &[&name]), specs);
            data(
                ctx,
                specs,
                join(module, &[&name]),
                name,
                whole.to_token_stream(),
                line_of(&s.ident),
            );
        }
        Item::Enum(e) => {
            let mut whole = e.clone();
            whole.attrs.retain(|a| !a.path().is_ident("doc"));
            let name = e.ident.to_string();
            attr_escapes(ctx, &e.attrs, &join(module, &[&name]), specs);
            data(
                ctx,
                specs,
                join(module, &[&name]),
                name,
                whole.to_token_stream(),
                line_of(&e.ident),
            );
        }
        Item::Const(c) => {
            let mut whole = c.clone();
            whole.attrs.retain(|a| !a.path().is_ident("doc"));
            let name = c.ident.to_string();
            data(
                ctx,
                specs,
                join(module, &[&name]),
                name,
                whole.to_token_stream(),
                line_of(&c.ident),
            );
        }
        Item::Type(t) => {
            let mut whole = t.clone();
            whole.attrs.retain(|a| !a.path().is_ident("doc"));
            let name = t.ident.to_string();
            data(
                ctx,
                specs,
                join(module, &[&name]),
                name,
                whole.to_token_stream(),
                line_of(&t.ident),
            );
        }
        Item::AssumeSpecification(a) => {
            let target = a
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            let path = join(module, &[&target]);
            let line = a.assume_specification.span.start().line;
            specs.escapes.push(Escape {
                item: path.clone(),
                what: "assume_specification".into(),
                file: ctx.shown.clone(),
                line,
            });
            let mut whole = a.clone();
            whole.attrs.retain(|a| !a.path().is_ident("doc"));
            let tokens = whole.to_token_stream();
            specs.items.push(SpecItem {
                path,
                name: target,
                owner: None,
                mode: Mode::Data,
                contract: tokens.clone(),
                full: tokens,
                file: ctx.shown.clone(),
                line,
            });
        }
        _ => {}
    }
}

fn data(
    ctx: &FileCtx,
    specs: &mut CrateSpecs,
    path: String,
    name: String,
    tokens: TokenStream,
    line: usize,
) {
    specs.items.push(SpecItem {
        path,
        name,
        owner: None,
        mode: Mode::Data,
        contract: tokens.clone(),
        full: tokens,
        file: ctx.shown.clone(),
        line,
    });
}

/// Verifier attributes that make Verus trust an item instead of checking it.
fn escape_attribute(attr: &Attribute) -> Option<String> {
    let path = attr.path();
    let first = path.segments.first()?.ident.to_string();
    if first != "verifier" && first != "verus" {
        return None;
    }
    let text = attr.meta.to_token_stream().to_string().replace(' ', "");
    text.contains("external").then(|| format!("#[{text}]"))
}

fn attr_escapes(ctx: &FileCtx, attrs: &[Attribute], item: &str, specs: &mut CrateSpecs) {
    for attr in attrs {
        if let Some(what) = escape_attribute(attr) {
            specs.escapes.push(Escape {
                item: item.to_string(),
                what,
                file: ctx.shown.clone(),
                line: attr.pound_token.span.start().line,
            });
        }
    }
}

/// Finds `assume(...)` and calls to `admit()` in a function body.
struct BodyEscapes {
    found: Vec<(String, usize)>,
}

impl<'ast> Visit<'ast> for BodyEscapes {
    fn visit_assume(&mut self, node: &'ast verus_syn::Assume) {
        self.found
            .push(("assume(...)".into(), node.assume_token.span.start().line));
        verus_syn::visit::visit_assume(self, node);
    }

    fn visit_expr_call(&mut self, node: &'ast verus_syn::ExprCall) {
        if let verus_syn::Expr::Path(p) = &*node.func
            && p.path.segments.last().is_some_and(|s| s.ident == "admit")
        {
            let line = p.path.segments.last().unwrap().ident.span().start().line;
            self.found.push(("admit()".into(), line));
        }
        verus_syn::visit::visit_expr_call(self, node);
    }

    fn visit_attribute(&mut self, node: &'ast Attribute) {
        if let Some(what) = escape_attribute(node) {
            self.found.push((what, node.pound_token.span.start().line));
        }
    }
}

fn body_escapes(ctx: &FileCtx, block: &verus_syn::Block, item: &str, specs: &mut CrateSpecs) {
    let mut v = BodyEscapes { found: Vec::new() };
    v.visit_block(block);
    for (what, line) in v.found {
        specs.escapes.push(Escape {
            item: item.to_string(),
            what,
            file: ctx.shown.clone(),
            line,
        });
    }
}

impl CrateSpecs {
    /// The items whose path is `path` (several when a name is reused, as in trait impls).
    pub fn find(&self, path: &str) -> Vec<&SpecItem> {
        self.items.iter().filter(|i| i.path == path).collect()
    }

    /// Which items a spec hash for `path` covers (VERUS-2): the named function's signature and
    /// contract, then, transitively, every item reached by name from what's covered (spec
    /// functions whole, proof and exec functions by their contract, types, constants and
    /// traits whole) and every spec function in an `impl` of a type reached by name. A method
    /// reaches the type it belongs to, since `self` and `@` name it without spelling it out.
    pub fn reach(&self, path: &str) -> Result<Vec<&SpecItem>, String> {
        let start: Vec<usize> = (0..self.items.len())
            .filter(|&i| {
                self.items[i].path == path && matches!(self.items[i].mode, Mode::Proof | Mode::Exec)
            })
            .collect();
        if start.is_empty() {
            return Err(match self.find(path).first() {
                Some(_) => format!("`{path}` is not a function or lemma inside verus!"),
                None => format!("no function `{path}` inside verus!"),
            });
        }
        let mut included = vec![false; self.items.len()];
        let mut names = BTreeSet::new();
        for &i in &start {
            included[i] = true;
            names.extend(axiomata_hash::token_idents(self.items[i].contract.clone()));
            names.extend(self.items[i].owner.clone());
        }
        loop {
            let mut grew = false;
            for (i, item) in self.items.iter().enumerate() {
                if included[i] {
                    continue;
                }
                let by_name = names.contains(&item.name);
                let by_owner = item.mode == Mode::Spec
                    && item.owner.as_ref().is_some_and(|o| names.contains(o));
                if by_name || by_owner {
                    included[i] = true;
                    grew = true;
                    names.extend(axiomata_hash::token_idents(item.contract.clone()));
                    names.extend(item.owner.clone());
                }
            }
            if !grew {
                break;
            }
        }
        Ok(self
            .items
            .iter()
            .zip(&included)
            .filter(|(_, inc)| **inc)
            .map(|(item, _)| item)
            .collect())
    }

    /// The hash a Verus check for `path` is locked by (VERUS-2).
    pub fn spec_hash(&self, path: &str) -> Result<String, String> {
        let items = self.reach(path)?;
        Ok(axiomata_hash::tokens_hash(items.iter().map(|i| {
            let path = &i.path;
            let contract = &i.contract;
            quote!(#path #contract)
        })))
    }

    /// The hash of a trusted item: the whole of every item with that path, since what's
    /// trusted is that its code does what its contract says.
    pub fn trusted_hash(&self, path: &str) -> Result<String, String> {
        let items = self.find(path);
        if items.is_empty() {
            return Err(format!("no item `{path}` inside verus!"));
        }
        Ok(axiomata_hash::tokens_hash(
            items.iter().map(|i| i.full.clone()),
        ))
    }
}

/// One crate's result from Verus (VERUS-4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrateResult {
    /// Verus verified the whole crate without errors.
    pub success: bool,
    pub verified: usize,
    pub errors: usize,
    /// Every function Verus processed, by its path from the crate name.
    pub functions: BTreeSet<String>,
}

/// The result for `krate` from `cargo verus verify -- --output-json` output: one JSON
/// document per verified crate, each with `verification-results` and `func-details` keyed by
/// the functions' paths. The crate's document is the one whose functions start with
/// `<krate>::`; when several do (Verus run more than once), the last counts.
pub fn parse_output(stdout: &str, krate: &str) -> Option<CrateResult> {
    let prefix = format!("{krate}::");
    let mut found = None;
    let stream = serde_json::Deserializer::from_str(stdout).into_iter::<serde_json::Value>();
    for doc in stream {
        let Ok(doc) = doc else {
            break;
        };
        let Some(results) = doc.get("verification-results") else {
            continue;
        };
        let functions: BTreeSet<String> = doc
            .get("func-details")
            .and_then(|f| f.as_object())
            .map(|f| {
                f.keys()
                    .filter(|k| k.starts_with(&prefix))
                    .cloned()
                    .collect()
            })
            .unwrap_or_default();
        if functions.is_empty() {
            continue;
        }
        found = Some(CrateResult {
            success: results["success"].as_bool().unwrap_or(false),
            verified: results["verified"].as_u64().unwrap_or(0) as usize,
            errors: results["errors"].as_u64().unwrap_or(0) as usize,
            functions,
        });
    }
    found
}

/// Error lines from Verus's diagnostics, each with the location that follows it.
pub fn error_summary(stderr: &str, max: usize) -> String {
    let lines: Vec<&str> = stderr.lines().collect();
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        if line.starts_with("error") && !line.starts_with("error: could not compile") {
            let at = lines[i + 1..]
                .iter()
                .take(3)
                .find(|l| l.trim_start().starts_with("-->"))
                .map(|l| format!(" ({})", l.trim_start().trim_start_matches("-->").trim()))
                .unwrap_or_default();
            out.push(format!("{line}{at}"));
            if out.len() == max {
                break;
            }
        }
    }
    out.join("\n")
}

/// The release `verus --version` names on its `Version:` line, e.g. `0.2026.11.29.f823b28`
/// (VERUS-5).
pub fn installed_version(output: &str) -> Option<String> {
    output
        .lines()
        .find_map(|l| l.trim().strip_prefix("Version:"))
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
}

/// A date as year, month and day.
pub type Date = (u32, u32, u32);

fn date(year: &str, month: &str, day: &str) -> Option<Date> {
    let part = |s: &str| {
        (!s.is_empty() && s.chars().all(|c| c.is_ascii_digit()))
            .then(|| s.parse().ok())
            .flatten()
    };
    Some((part(year)?, part(month)?, part(day)?))
}

/// The date of a Verus release, from its version `0.YYYY.MM.DD.<commit>` (VERUS-5).
pub fn release_date(version: &str) -> Option<Date> {
    match version.split('.').collect::<Vec<_>>()[..] {
        ["0", y, m, d, commit] if !commit.is_empty() => date(y, m, d),
        _ => None,
    }
}

/// The date of a `vstd` version, `0.0.0-YYYY-MM-DD-<time>` (VERUS-5).
pub fn vstd_date(version: &str) -> Option<Date> {
    let rest = version.strip_prefix("0.0.0-")?;
    match rest.split('-').collect::<Vec<_>>()[..] {
        [y, m, d, time] if !time.is_empty() => date(y, m, d),
        _ => None,
    }
}

/// Every `vstd` version a `Cargo.lock` pins.
pub fn pinned_vstd(cargo_lock: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut in_vstd = false;
    for line in cargo_lock.lines().map(str::trim) {
        if line == "[[package]]" {
            in_vstd = false;
        } else if line == "name = \"vstd\"" {
            in_vstd = true;
        } else if in_vstd
            && let Some(v) = line
                .strip_prefix("version = \"")
                .and_then(|v| v.strip_suffix('"'))
        {
            found.push(v.to_string());
            in_vstd = false;
        }
    }
    found
}

/// Why the installed Verus release can't check crates that use the pinned `vstd` versions, or
/// `None` when it can (VERUS-6): it can exactly when its date is readable and every pinned
/// version, of which there is at least one, has that same date.
pub fn mismatch(installed: &str, pinned: &[String]) -> Option<String> {
    let Some(release) = release_date(installed) else {
        return Some(format!(
            "the installed Verus version `{installed}` is not a release version (0.YYYY.MM.DD.<commit>), so it can't be matched with vstd; specs were not checked"
        ));
    };
    if pinned.is_empty() {
        return Some(
            "Cargo.lock pins no vstd, so the installed Verus can't be matched with it; specs were not checked".into(),
        );
    }
    let wrong: Vec<&String> = pinned
        .iter()
        .filter(|v| vstd_date(v) != Some(release))
        .collect();
    if wrong.is_empty() {
        return None;
    }
    let (y, m, d) = release;
    let list: Vec<String> = wrong.iter().map(|v| format!("vstd {v}")).collect();
    Some(format!(
        "Verus {installed} is installed, but Cargo.lock pins {}. A Verus release only checks code against the vstd of its own date ({y}-{m:02}-{d:02}), so specs were not checked. Install the Verus release matching the pinned vstd from https://github.com/verus-lang/verus/releases, or update vstd.",
        list.join(" and ")
    ))
}

verus! {

/// A Verus check's outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Passed,
    Failed,
    NotRun,
}

/// What Verus reported about a check's crate and item, when it ran.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Report {
    /// Verus verified the crate without errors.
    pub success: bool,
    /// The named item is among the functions Verus processed.
    pub processed: bool,
    /// How many trusted escapes in the crate no locked assumption names.
    pub unapproved: usize,
}

/// A Verus check's outcome (VERUS-1): passed exactly when Verus verified the crate without
/// errors, processed the item, and the crate has no unapproved escape; not run exactly when
/// Verus didn't run.
pub open spec fn outcome_of(report: Option<Report>) -> Outcome {
    match report {
        None => Outcome::NotRun,
        Some(r) => if r.success && r.processed && r.unapproved == 0 {
            Outcome::Passed
        } else {
            Outcome::Failed
        },
    }
}

/// A Verus check's outcome, by [`outcome_of`] (VERUS-1).
pub fn judge(report: Option<Report>) -> (r: Outcome)
    ensures
        r == outcome_of(report),
{
    match report {
        None => Outcome::NotRun,
        Some(r) => if r.success && r.processed && r.unapproved == 0 {
            Outcome::Passed
        } else {
            Outcome::Failed
        },
    }
}

}

/// A Verus check's status and message, with the outcome by [`judge`] (VERUS-1). It passes
/// exactly when Verus verified the
/// crate without errors, the item is among the functions Verus processed, and the crate has no
/// escape that a locked assumption doesn't name. `result` is `None` when Verus didn't run, with
/// the reason in `not_run`.
pub fn verdict(
    result: Option<&CrateResult>,
    not_run: &str,
    key: &str,
    unapproved: &[&Escape],
    errors: &str,
) -> (&'static str, Option<String>) {
    let report = result.map(|r| Report {
        success: r.success,
        processed: r.functions.contains(key),
        unapproved: unapproved.len(),
    });
    let Some(report) = report else {
        return ("not_run", Some(not_run.to_string()));
    };
    if judge(Some(report)) == Outcome::Passed {
        return ("passed", None);
    }
    let mut reasons = Vec::new();
    if !report.success {
        let mut r = format!(
            "Verus did not verify the crate ({} error(s))",
            result.map(|r| r.errors).unwrap_or_default().max(1)
        );
        if !errors.is_empty() {
            r.push_str(":\n");
            r.push_str(errors);
        }
        reasons.push(r);
    }
    if !report.processed {
        reasons.push(format!(
            "Verus did not verify `{key}`: it is missing, or outside verus!"
        ));
    }
    if !unapproved.is_empty() {
        let list: Vec<String> = unapproved
            .iter()
            .map(|e| {
                format!(
                    "{} in `{}` ({}:{})",
                    e.what,
                    e.item,
                    e.file.display(),
                    e.line
                )
            })
            .collect();
        reasons.push(format!(
            "the crate trusts code no locked assumption names: {}",
            list.join(", ")
        ));
    }
    ("failed", Some(reasons.join("\n")))
}

/// Escapes no locked assumption names. `approved` maps a trusted path to whether the
/// assumption naming it is locked.
pub fn unapproved<'a>(escapes: &'a [Escape], approved: &BTreeMap<String, bool>) -> Vec<&'a Escape> {
    escapes
        .iter()
        .filter(|e| !approved.get(&e.item).copied().unwrap_or(false))
        .collect()
}
