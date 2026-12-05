//! Which packages a run covers, from `cargo metadata` (CORE-9).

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
    /// Every workspace member's crates and their root files, whatever the run covers, so a
    /// check's dependency hash doesn't depend on the scope.
    pub crate_roots: Vec<CrateRoot>,
}

/// A crate of a workspace member: its name, root file, and whether it is a test or bench
/// target, all of whose code is test code.
#[derive(Debug, Clone, PartialEq)]
pub struct CrateRoot {
    pub name: String,
    pub file: PathBuf,
    pub test: bool,
}

impl Scope {
    pub fn label(&self) -> String {
        if self.workspace {
            "workspace".into()
        } else {
            self.packages[0].name.clone()
        }
    }

    /// Root files of the crates named `krate` (a library and binary can share a name).
    pub fn roots_of(&self, krate: &str) -> Vec<axiomata_hash::CrateRoot> {
        self.crate_roots
            .iter()
            .filter(|r| r.name == krate)
            .map(|r| axiomata_hash::CrateRoot {
                file: r.file.clone(),
                test: r.test,
            })
            .collect()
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
    let roots = crate_roots(&out.stdout)?;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let mut scope = scope_from(meta, &cwd, selected, all)?;
    scope.crate_roots = roots;
    Ok(scope)
}

/// Root files of every workspace member's targets, from `cargo metadata` output.
pub fn crate_roots(metadata_json: &[u8]) -> Result<Vec<CrateRoot>, String> {
    #[derive(Deserialize)]
    struct Meta {
        packages: Vec<Package>,
        workspace_members: Vec<String>,
    }
    #[derive(Deserialize)]
    struct Package {
        id: String,
        targets: Vec<Target>,
    }
    #[derive(Deserialize)]
    struct Target {
        name: String,
        kind: Vec<String>,
        src_path: PathBuf,
    }
    let meta: Meta =
        serde_json::from_slice(metadata_json).map_err(|e| format!("bad cargo metadata: {e}"))?;
    Ok(meta
        .packages
        .into_iter()
        .filter(|p| meta.workspace_members.contains(&p.id))
        .flat_map(|p| p.targets)
        .filter(|t| !t.kind.iter().any(|k| k == "custom-build"))
        .map(|t| CrateRoot {
            name: t.name.replace('-', "_"),
            test: t.kind.iter().any(|k| k == "test" || k == "bench"),
            file: t.src_path,
        })
        .collect())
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
            crate_roots: Vec::new(),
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
        crate_roots: Vec::new(),
    })
}
