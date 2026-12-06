//! Which packages a run covers, from `cargo metadata` (CORE-9).

use serde::Deserialize;
use std::path::{Path, PathBuf};
use std::process::Command;
use vstd::prelude::*;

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

verus! {

/// Which workspace members a run covers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Covers {
    /// Only the member at this index: the run is in its directory.
    Package(usize),
    /// The members at these indices.
    Members(Vec<usize>),
}

/// Whether `name` is some member's name.
pub open spec fn is_member(names: Seq<String>, name: String) -> bool {
    exists|i: int| 0 <= i < names.len() && (#[trigger] names[i])@ == name@
}

/// Whether some member's directory holds the one the run is in.
pub open spec fn inside_some(contains: Seq<bool>) -> bool {
    exists|i: int| 0 <= i < contains.len() && #[trigger] contains[i]
}

/// Which members a run covers (CORE-9). With no `-p` and no `--all`, run in a member's
/// directory (the deepest, if they nest), it covers only that member. Otherwise it covers
/// every member, or exactly the members chosen with `-p`, in the order chosen, and refuses a
/// name that is no member's. `contains[i]`: member `i`'s directory holds the run's directory;
/// `depth[i]`: how deep member `i`'s directory is.
pub fn covers(
    contains: &[bool],
    depth: &[usize],
    names: &[String],
    selected: &[String],
    all: bool,
) -> (r: Result<Covers, usize>)
    requires
        contains.len() == names.len(),
        depth.len() == names.len(),
    ensures
        selected.len() == 0 && !all && inside_some(contains@) ==> (r matches Ok(
            Covers::Package(p),
        ) && p < names.len() && contains[p as int] && forall|i: int|
            0 <= i < names.len() && #[trigger] contains[i] ==> depth[i] <= depth[p as int]),
        selected.len() == 0 && (all || !inside_some(contains@)) ==> (r matches Ok(
            Covers::Members(m),
        ) && m.len() == names.len() && forall|k: int| 0 <= k < m.len() ==> #[trigger] m[k] == k),
        selected.len() > 0 ==> (r is Err <==> exists|s: int|
            0 <= s < selected.len() && !is_member(names@, #[trigger] selected[s])),
        r matches Err(s) ==> s < selected.len() && !is_member(names@, selected[s as int]),
        selected.len() > 0 ==> (r matches Ok(Covers::Members(m)) ==> m.len() == selected.len()
            && forall|k: int|
            0 <= k < m.len() ==> #[trigger] m[k] < names.len() && names[m[k] as int]@
                == selected[k]@),
        selected.len() > 0 ==> !(r matches Ok(Covers::Package(_))),
{
    let n = names.len();
    if selected.is_empty() && !all {
        let mut best: Option<usize> = None;
        let mut i: usize = 0;
        while i < n
            invariant
                n == names.len(),
                contains.len() == n,
                depth.len() == n,
                i <= n,
                best is None ==> forall|j: int| 0 <= j < i ==> !#[trigger] contains[j],
                best matches Some(b) ==> b < i && contains[b as int] && forall|j: int|
                    0 <= j < i && #[trigger] contains[j] ==> depth[j] <= depth[b as int],
            decreases n - i,
        {
            if contains[i] {
                match best {
                    Some(b) => if depth[i] >= depth[b] {
                        best = Some(i);
                    },
                    None => best = Some(i),
                }
            }
            i += 1;
        }
        if let Some(b) = best {
            return Ok(Covers::Package(b));
        }
    }
    let mut m: Vec<usize> = Vec::new();
    if selected.is_empty() {
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                m.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] m[k] == k,
            decreases n - i,
        {
            m.push(i);
            i += 1;
        }
        return Ok(Covers::Members(m));
    }
    let mut s: usize = 0;
    while s < selected.len()
        invariant
            n == names.len(),
            s <= selected.len(),
            m.len() == s,
            forall|k: int| 0 <= k < s ==> is_member(names@, #[trigger] selected[k]),
            forall|k: int|
                0 <= k < m.len() ==> #[trigger] m[k] < n && names[m[k] as int]@ == selected[k]@,
        decreases selected.len() - s,
    {
        let mut j: usize = 0;
        let mut found: Option<usize> = None;
        while j < n && found.is_none()
            invariant
                n == names.len(),
                s < selected.len(),
                j <= n,
                found is None ==> forall|k: int|
                    0 <= k < j ==> (#[trigger] names[k])@ != selected[s as int]@,
                found matches Some(f) ==> f < n && names[f as int]@ == selected[s as int]@,
            decreases n - j,
        {
            if names[j] == selected[s] {
                found = Some(j);
            }
            j += 1;
        }
        match found {
            Some(f) => {
                assert(names@[f as int]@ == selected@[s as int]@);
                m.push(f);
            },
            None => {
                assert(j == n);
                assert(!is_member(names@, selected@[s as int]));
                assert(!is_member(names@, selected[s as int]));
                return Err(s);
            },
        }
        s += 1;
    }
    Ok(Covers::Members(m))
}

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

    let contains: Vec<bool> = members.iter().map(|p| cwd.starts_with(&p.dir)).collect();
    let depth: Vec<usize> = members.iter().map(|p| p.dir.components().count()).collect();
    let names: Vec<String> = members.iter().map(|p| p.name.clone()).collect();
    let packages: Vec<Package> = match covers(&contains, &depth, &names, selected, all) {
        Ok(Covers::Package(p)) => {
            return Ok(Scope {
                root: members[p].dir.clone(),
                packages: vec![members[p].clone()],
                workspace: false,
                workspace_root: meta.workspace_root,
                crate_roots: Vec::new(),
            });
        }
        Ok(Covers::Members(m)) => m.into_iter().map(|i| members[i].clone()).collect(),
        Err(s) => return Err(format!("no workspace member named `{}`", selected[s])),
    };
    Ok(Scope {
        root: meta.workspace_root.clone(),
        packages,
        workspace: true,
        workspace_root: meta.workspace_root,
        crate_roots: Vec::new(),
    })
}
