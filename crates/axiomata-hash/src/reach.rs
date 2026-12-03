//! Following a check out of its own file, into the test code it reaches elsewhere in its
//! crate (HASH-3).
//!
//! [`crate::dependency_hash`] covers what a check reaches by name in its own file. This
//! module covers the rest of its crate: it resolves the paths a check and its helpers write
//! (through `use` declarations, globs, `crate`, `self`, `super` and child modules) and
//! follows them while they lead to test code: items under `#[cfg(test)]` or `#[cfg(kani)]`,
//! or in a test or bench target. Code that isn't test code is what checks judge, so the walk
//! stops there. Other crates are never followed: their test code isn't compiled into this
//! one, and their library code is code under test.

use crate::{canonical_item, digest, item_names, own_reach, root_tokens, strip_docs};
use proc_macro2::{Spacing, TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The root file of a crate that may contain checks.
#[derive(Debug, Clone, PartialEq)]
pub struct CrateRoot {
    pub file: PathBuf,
    /// The whole crate is test code: a test or bench target.
    pub test: bool,
}

/// Loads crates from source and hashes what checks reach outside their own file. Keeps
/// every crate it loads, so hashing many checks of one crate parses its files once.
pub struct Reach<'a> {
    read: &'a dyn Fn(&Path) -> Option<String>,
    modules: Vec<Module>,
    entries: Vec<Entry>,
    lookups: BTreeMap<(ModId, String), Vec<Target>>,
}

type ModId = usize;
type ItemId = usize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Target {
    Item(ItemId),
    Module(ModId),
}

struct Module {
    root: ModId,
    parent: Option<ModId>,
    /// The file the module's items are written in.
    file: PathBuf,
    /// Where `mod name;` looks for the files of child modules.
    dir: PathBuf,
    test: bool,
    items: Vec<ItemId>,
    children: BTreeMap<String, ModId>,
    /// `use` declarations: the name they bring in, and the path it stands for.
    uses: Vec<(String, Vec<String>)>,
    /// `use path::*` declarations.
    globs: Vec<Vec<String>>,
}

struct Entry {
    item: syn::Item,
    module: ModId,
    test: bool,
}

/// How deep `mod` declarations may nest, so a `#[path]` cycle ends.
const MAX_NESTING: usize = 64;

impl<'a> Reach<'a> {
    /// `read` returns a source file's text, or `None` if it can't be read.
    pub fn new(read: &'a dyn Fn(&Path) -> Option<String>) -> Self {
        Reach {
            read,
            modules: Vec::new(),
            entries: Vec::new(),
            lookups: BTreeMap::new(),
        }
    }

    /// Hash of the test code outside `check_file` that the function `check` reaches,
    /// directly or through other such code. `roots` are the crates the file may belong to:
    /// the first whose module tree includes `check_file` is used, and the file is its own
    /// crate if none does. Doc comments, comments and formatting don't change the hash.
    pub fn other_files_hash(
        &mut self,
        roots: &[CrateRoot],
        check_file: &Path,
        check: &str,
    ) -> Result<String, String> {
        let root = self.crate_containing(roots, check_file);
        let own: Vec<ItemId> = (0..self.entries.len())
            .filter(|&i| {
                let m = &self.modules[self.entries[i].module];
                m.root == root && m.file == check_file
            })
            .collect();
        let own_items: Vec<&syn::Item> = own.iter().map(|&i| &self.entries[i].item).collect();
        let (is_root, reached) = own_reach(&own_items, check)?;

        let mut seen = BTreeSet::new();
        let mut queue = Vec::new();
        for (k, &i) in own.iter().enumerate() {
            if is_root[k] || reached[k] {
                seen.insert(i);
                queue.push((i, is_root[k]));
            }
        }

        let mut outside = BTreeSet::new();
        while let Some((i, is_check)) = queue.pop() {
            for next in self.uses_of(i, is_check) {
                if seen.insert(next) && self.entries[next].test {
                    outside.insert(next);
                    queue.push((next, false));
                }
            }
        }
        Ok(digest(
            outside
                .into_iter()
                .map(|i| canonical_item(&self.entries[i].item)),
        ))
    }

    /// The items an item names, plus the `impl` blocks of a type or trait.
    fn uses_of(&mut self, i: ItemId, is_check: bool) -> Vec<ItemId> {
        let tokens = if is_check {
            root_tokens(&self.entries[i].item)
        } else {
            strip_docs(self.entries[i].item.to_token_stream())
        };
        let mut found = Vec::new();
        paths(tokens, &mut found);
        let module = self.entries[i].module;
        let mut out = Vec::new();
        for (path, is_macro) in found {
            let mut targets = self.resolve(&path, module);
            if targets.is_empty() && is_macro && path.len() == 1 {
                targets = self.macros_named(&path[0], module);
            }
            out.extend(targets.into_iter().filter_map(|t| match t {
                Target::Item(item) => Some(item),
                Target::Module(_) => None,
            }));
        }
        if matches!(
            self.entries[i].item,
            syn::Item::Struct(_)
                | syn::Item::Enum(_)
                | syn::Item::Union(_)
                | syn::Item::Type(_)
                | syn::Item::Trait(_)
        ) {
            out.extend(self.impls_of(i));
        }
        out
    }

    fn crate_containing(&mut self, roots: &[CrateRoot], file: &Path) -> ModId {
        for r in roots {
            let root = self.load_crate(&r.file, r.test);
            if self.modules[root..]
                .iter()
                .any(|m| m.root == root && m.file == file)
            {
                return root;
            }
        }
        self.load_crate(file, false)
    }

    fn load_crate(&mut self, file: &Path, test: bool) -> ModId {
        if let Some(existing) = self
            .modules
            .iter()
            .position(|m| m.parent.is_none() && m.file == file && m.test == test)
        {
            return existing;
        }
        let dir = file.parent().map(Path::to_path_buf).unwrap_or_default();
        let root = self.new_module(None, None, file.to_path_buf(), dir, test);
        if let Some(parsed) = self.parse(file) {
            self.add_items(root, parsed.items, 0);
        }
        root
    }

    fn parse(&self, file: &Path) -> Option<syn::File> {
        (self.read)(file).and_then(|src| syn::parse_file(&src).ok())
    }

    fn new_module(
        &mut self,
        root: Option<ModId>,
        parent: Option<ModId>,
        file: PathBuf,
        dir: PathBuf,
        test: bool,
    ) -> ModId {
        let id = self.modules.len();
        self.modules.push(Module {
            root: root.unwrap_or(id),
            parent,
            file,
            dir,
            test,
            items: Vec::new(),
            children: BTreeMap::new(),
            uses: Vec::new(),
            globs: Vec::new(),
        });
        id
    }

    fn add_items(&mut self, m: ModId, items: Vec<syn::Item>, depth: usize) {
        for item in items {
            match item {
                syn::Item::Mod(module) => self.add_module(m, module, depth),
                syn::Item::Use(u) => self.add_use(m, &u.tree, &mut Vec::new()),
                other => {
                    let test = self.modules[m].test || is_test_only(attrs(&other));
                    let id = self.entries.len();
                    self.entries.push(Entry {
                        item: other,
                        module: m,
                        test,
                    });
                    self.modules[m].items.push(id);
                }
            }
        }
    }

    fn add_module(&mut self, m: ModId, module: syn::ItemMod, depth: usize) {
        if depth >= MAX_NESTING {
            return;
        }
        let name = module.ident.to_string();
        let test = self.modules[m].test || is_test_only(&module.attrs);
        let root = self.modules[m].root;
        let dir = self.modules[m].dir.clone();
        if let Some((_, items)) = module.content {
            let file = self.modules[m].file.clone();
            let child = self.new_module(Some(root), Some(m), file, dir.join(&name), test);
            self.modules[m].children.insert(name, child);
            self.add_items(child, items, depth + 1);
            return;
        }
        let candidates = match path_attr(&module.attrs) {
            Some(p) => {
                let base = self.modules[m].file.parent().unwrap_or(Path::new(""));
                vec![base.join(p)]
            }
            None => vec![
                dir.join(format!("{name}.rs")),
                dir.join(&name).join("mod.rs"),
            ],
        };
        for file in candidates {
            let Some(parsed) = self.parse(&file) else {
                continue;
            };
            let child_dir = if file.file_name().is_some_and(|f| f == "mod.rs") {
                file.parent().map(Path::to_path_buf).unwrap_or_default()
            } else {
                dir.join(&name)
            };
            let child = self.new_module(Some(root), Some(m), file, child_dir, test);
            self.modules[m].children.insert(name, child);
            self.add_items(child, parsed.items, depth + 1);
            return;
        }
    }

    fn add_use(&mut self, m: ModId, tree: &syn::UseTree, prefix: &mut Vec<String>) {
        match tree {
            syn::UseTree::Path(p) => {
                prefix.push(p.ident.to_string());
                self.add_use(m, &p.tree, prefix);
                prefix.pop();
            }
            syn::UseTree::Name(n) => self.add_alias(m, prefix, &n.ident, &n.ident),
            syn::UseTree::Rename(r) => self.add_alias(m, prefix, &r.ident, &r.rename),
            syn::UseTree::Glob(_) => self.modules[m].globs.push(prefix.clone()),
            syn::UseTree::Group(g) => {
                for tree in &g.items {
                    self.add_use(m, tree, prefix);
                }
            }
        }
    }

    fn add_alias(&mut self, m: ModId, prefix: &[String], ident: &syn::Ident, alias: &syn::Ident) {
        let mut path = prefix.to_vec();
        let alias = if ident == "self" {
            match (alias == "self", prefix.last()) {
                (true, Some(last)) => last.clone(),
                (true, None) => return,
                (false, _) => alias.to_string(),
            }
        } else {
            path.push(ident.to_string());
            alias.to_string()
        };
        if alias != "_" {
            self.modules[m].uses.push((alias, path));
        }
    }

    /// What `path`, written in module `m`, can refer to. Items in other crates, and names
    /// that aren't items (locals, generics, the prelude), resolve to nothing.
    fn resolve(&mut self, path: &[String], m: ModId) -> Vec<Target> {
        let Some((first, rest)) = path.split_first() else {
            return Vec::new();
        };
        let mut targets = match first.as_str() {
            "crate" => vec![Target::Module(self.modules[m].root)],
            "self" => vec![Target::Module(m)],
            "super" => self.modules[m]
                .parent
                .map(Target::Module)
                .into_iter()
                .collect(),
            "Self" => Vec::new(),
            name => self.lookup(name, m),
        };
        for seg in rest {
            let mut next = Vec::new();
            for t in targets {
                match t {
                    Target::Module(inner) => match seg.as_str() {
                        "super" => next.extend(self.modules[inner].parent.map(Target::Module)),
                        "self" => next.push(t),
                        name => next.extend(self.lookup(name, inner)),
                    },
                    Target::Item(_) => next.push(t),
                }
            }
            next.sort();
            next.dedup();
            targets = next;
        }
        targets
    }

    /// What `name` refers to inside module `m`: its items, child modules and `use`
    /// declarations, then its glob imports if those found nothing.
    fn lookup(&mut self, name: &str, m: ModId) -> Vec<Target> {
        let key = (m, name.to_string());
        if let Some(done) = self.lookups.get(&key) {
            return done.clone();
        }
        self.lookups.insert(key.clone(), Vec::new());

        let mut found: Vec<Target> = self.modules[m]
            .items
            .iter()
            .copied()
            .filter(|&i| {
                let item = &self.entries[i].item;
                !matches!(item, syn::Item::Impl(_)) && item_names(item).iter().any(|n| n == name)
            })
            .map(Target::Item)
            .collect();
        found.extend(
            self.modules[m]
                .children
                .get(name)
                .copied()
                .map(Target::Module),
        );
        let aliased: Vec<Vec<String>> = self.modules[m]
            .uses
            .iter()
            .filter(|(alias, _)| alias == name)
            .map(|(_, path)| path.clone())
            .collect();
        for path in aliased {
            found.extend(self.resolve(&path, m));
        }
        if found.is_empty() {
            for glob in self.modules[m].globs.clone() {
                for t in self.resolve(&glob, m) {
                    if let Target::Module(inner) = t {
                        found.extend(self.lookup(name, inner));
                    }
                }
            }
        }
        found.sort();
        found.dedup();
        self.lookups.insert(key, found.clone());
        found
    }

    /// `macro_rules!` macros named `name` anywhere in `m`'s crate, for macros reached by
    /// textual scope or `#[macro_export]` rather than by path.
    fn macros_named(&self, name: &str, m: ModId) -> Vec<Target> {
        let root = self.modules[m].root;
        (0..self.entries.len())
            .filter(|&i| {
                self.modules[self.entries[i].module].root == root
                    && matches!(&self.entries[i].item, syn::Item::Macro(mac)
                        if mac.ident.as_ref().is_some_and(|id| id == name))
            })
            .map(Target::Item)
            .collect()
    }

    /// `impl` blocks, in the crate of `t`, whose self type or trait resolves to `t`.
    fn impls_of(&mut self, t: ItemId) -> Vec<ItemId> {
        let root = self.modules[self.entries[t].module].root;
        let candidates: Vec<(ItemId, Vec<Vec<String>>)> = (0..self.entries.len())
            .filter(|&i| self.modules[self.entries[i].module].root == root)
            .filter_map(|i| match &self.entries[i].item {
                syn::Item::Impl(imp) => {
                    let mut named = Vec::new();
                    named.extend(type_path(&imp.self_ty));
                    named.extend(imp.trait_.as_ref().map(|(_, p, _)| segments(p)));
                    Some((i, named))
                }
                _ => None,
            })
            .collect();
        let mut out = Vec::new();
        for (i, named) in candidates {
            let module = self.entries[i].module;
            if named
                .iter()
                .any(|p| self.resolve(p, module).contains(&Target::Item(t)))
            {
                out.push(i);
            }
        }
        out
    }
}

fn attrs(item: &syn::Item) -> &[syn::Attribute] {
    use syn::Item;
    match item {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::ForeignMod(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::TraitAlias(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Union(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// Code under these attributes is compiled only for tests: `#[cfg(test)]`, `#[cfg(kani)]`
/// and combinations that imply them, `#[test]`, and Axiomata's check attributes.
fn is_test_only(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        let last = a.path().segments.last().map(|s| s.ident.to_string());
        match last.as_deref() {
            Some("test" | "example" | "property" | "proof") => true,
            Some("cfg") if a.path().is_ident("cfg") => a
                .parse_args::<syn::Meta>()
                .is_ok_and(|meta| cfg_is_test_only(&meta)),
            _ => false,
        }
    })
}

fn cfg_is_test_only(meta: &syn::Meta) -> bool {
    match meta {
        syn::Meta::Path(p) => p.is_ident("test") || p.is_ident("kani"),
        syn::Meta::List(list) => {
            let Ok(inner) = list.parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            ) else {
                return false;
            };
            if list.path.is_ident("all") {
                inner.iter().any(cfg_is_test_only)
            } else if list.path.is_ident("any") {
                !inner.is_empty() && inner.iter().all(cfg_is_test_only)
            } else {
                false
            }
        }
        syn::Meta::NameValue(_) => false,
    }
}

fn path_attr(attrs: &[syn::Attribute]) -> Option<String> {
    attrs
        .iter()
        .find(|a| a.path().is_ident("path"))
        .and_then(|a| match &a.meta {
            syn::Meta::NameValue(nv) => match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => Some(s.value()),
                _ => None,
            },
            _ => None,
        })
}

fn segments(path: &syn::Path) -> Vec<String> {
    path.segments.iter().map(|s| s.ident.to_string()).collect()
}

fn type_path(ty: &syn::Type) -> Option<Vec<String>> {
    match ty {
        syn::Type::Path(p) if p.qself.is_none() => Some(segments(&p.path)),
        syn::Type::Reference(r) => type_path(&r.elem),
        syn::Type::Paren(p) => type_path(&p.elem),
        syn::Type::Group(g) => type_path(&g.elem),
        _ => None,
    }
}

/// The paths written in `tokens` (`a`, `a::b::c`), each with whether it names a macro.
/// Names after a `.` are fields or methods, not paths, and are skipped.
fn paths(tokens: TokenStream, out: &mut Vec<(Vec<String>, bool)>) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut i = 0;
    while i < tokens.len() {
        match &tokens[i] {
            TokenTree::Group(g) => {
                paths(g.stream(), out);
                i += 1;
            }
            TokenTree::Ident(first) => {
                let after_dot =
                    i > 0 && matches!(&tokens[i - 1], TokenTree::Punct(p) if p.as_char() == '.');
                let mut path = vec![first.to_string()];
                let mut j = i + 1;
                while is_path_separator(&tokens, j) {
                    match tokens.get(j + 2) {
                        Some(TokenTree::Ident(next)) => {
                            path.push(next.to_string());
                            j += 3;
                        }
                        _ => break,
                    }
                }
                let is_macro = matches!(tokens.get(j), Some(TokenTree::Punct(p))
                    if p.as_char() == '!' && p.spacing() == Spacing::Alone);
                if !after_dot {
                    out.push((path, is_macro));
                }
                i = j;
            }
            _ => i += 1,
        }
    }
}

fn is_path_separator(tokens: &[TokenTree], at: usize) -> bool {
    matches!(
        (tokens.get(at), tokens.get(at + 1)),
        (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b)))
            if a.as_char() == ':' && a.spacing() == Spacing::Joint && b.as_char() == ':'
    )
}
