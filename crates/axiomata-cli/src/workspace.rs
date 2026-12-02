//! Which packages a run covers, from `cargo metadata`.

use serde::Deserialize;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Clone, PartialEq)]
pub struct Package {
    pub name: String,
    /// Crate names of the package's targets (`axiomata_cli`, `axiomata`, ...).
    pub crates: Vec<String>,
    pub dir: PathBuf,
}

#[derive(Debug)]
pub struct Scope {
    /// Where `.axiomata/` is written: the package, or the workspace root.
    pub root: PathBuf,
    pub packages: Vec<Package>,
    pub workspace: bool,
    /// The workspace root, which source paths in check records are relative to.
    pub workspace_root: PathBuf,
}

impl Scope {
    pub fn label(&self) -> String {
        if self.workspace {
            "workspace".into()
        } else {
            self.packages[0].name.clone()
        }
    }

    /// The package a crate belongs to.
    pub fn package_of_crate(&self, krate: &str) -> Option<&Package> {
        self.packages
            .iter()
            .find(|p| p.crates.iter().any(|c| c == krate))
    }
}

/// The parts of `cargo metadata` output used here.
#[derive(Deserialize)]
pub struct Metadata {
    pub packages: Vec<MetaPackage>,
    pub workspace_members: Vec<String>,
    pub workspace_root: PathBuf,
}

#[derive(Deserialize)]
pub struct MetaPackage {
    pub id: String,
    pub name: String,
    pub manifest_path: PathBuf,
    pub targets: Vec<MetaTarget>,
}

#[derive(Deserialize)]
pub struct MetaTarget {
    pub name: String,
    pub kind: Vec<String>,
}

/// Works out the scope from the current directory (see [`scope_from`]).
pub fn resolve(selected: &[String], all: bool) -> Result<Scope, String> {
    let out = Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .output()
        .map_err(|e| format!("could not run cargo: {e}"))?;
    if !out.status.success() {
        return Err("not inside a Cargo project".into());
    }
    let meta: Metadata =
        serde_json::from_slice(&out.stdout).map_err(|e| format!("bad cargo metadata: {e}"))?;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    scope_from(meta, &cwd, selected, all)
}

/// The package containing `cwd`; otherwise every workspace member. Naming packages in
/// `selected`, or passing `all`, makes it a workspace run over those packages.
pub fn scope_from(
    meta: Metadata,
    cwd: &Path,
    selected: &[String],
    all: bool,
) -> Result<Scope, String> {
    let members: Vec<Package> = meta
        .packages
        .into_iter()
        .filter(|p| meta.workspace_members.contains(&p.id))
        .map(|p| Package {
            dir: p.manifest_path.parent().unwrap().to_path_buf(),
            crates: p
                .targets
                .iter()
                .filter(|t| !t.kind.iter().any(|k| k == "custom-build"))
                .map(|t| t.name.replace('-', "_"))
                .collect(),
            name: p.name,
        })
        .collect();

    let here = members
        .iter()
        .filter(|p| cwd.starts_with(&p.dir))
        .max_by_key(|p| p.dir.components().count());

    if selected.is_empty()
        && !all
        && let Some(p) = here
    {
        return Ok(Scope {
            root: p.dir.clone(),
            packages: vec![p.clone()],
            workspace: false,
            workspace_root: meta.workspace_root,
        });
    }

    let packages: Vec<Package> = if selected.is_empty() {
        members
    } else {
        let mut chosen = Vec::new();
        for name in selected {
            match members.iter().find(|p| &p.name == name) {
                Some(p) => chosen.push(p.clone()),
                None => return Err(format!("no workspace member named `{name}`")),
            }
        }
        chosen
    };
    Ok(Scope {
        root: meta.workspace_root.clone(),
        packages,
        workspace: true,
        workspace_root: meta.workspace_root,
    })
}
