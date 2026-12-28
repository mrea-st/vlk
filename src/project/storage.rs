use std::fs;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};

use sha2::Sha256;

use super::{Project, error, io};
use crate::error::Result;

#[must_use]
pub fn path(binary: &Path) -> PathBuf {
    member_path(binary, None, None)
}

/// The default project file of `binary`, of one member of it when it is an archive, and of
/// one slice when that is a universal Mach-O file.
#[must_use]
pub fn member_path(binary: &Path, member: Option<&str>, slice: Option<&str>) -> PathBuf {
    let mut name = binary.as_os_str().to_owned();
    if let Some(member) = member {
        name.push(".");
        name.push(
            member
                .replace('%', "%25")
                .replace('/', "%2F")
                .replace('\\', "%5C"),
        );
    }
    name.push(".vlk");
    if let Some(slice) = slice {
        name.push(".");
        name.push(slice);
    }
    name.push(".json");
    PathBuf::from(name)
}

/// The file earlier versions kept for a member and for every slice alike, where it exists
/// and `current`, the default of today, does not.
pub(crate) fn passed_over(binary: &Path, member: Option<&str>, current: &Path) -> Option<PathBuf> {
    let mut name = binary.as_os_str().to_owned();
    if let Some(member) = member {
        name.push(".");
        name.push(member.replace(['/', '\\'], "_"));
    }
    name.push(".vlk.json");
    let former = PathBuf::from(name);
    (former != current && !current.exists() && former.exists()).then_some(former)
}

fn hash(binary: &Path) -> Result<String> {
    use sha2::Digest;
    let bytes = fs::read(binary).map_err(|cause| io(binary, cause))?;
    Ok(crate::loader::hex(&Sha256::digest(&bytes)))
}

fn initialize_digest(binary: &Path, digest: &mut Option<String>) -> Result<()> {
    if digest.is_none() {
        *digest = Some(hash(binary)?);
    }
    Ok(())
}

/// A missing sidecar is an empty project. An existing, invalid sidecar is an error.
pub fn load(binary: &Path) -> Result<Option<Project>> {
    let binary = fs::canonicalize(binary).map_err(|cause| io(binary, cause))?;
    load_at(&binary, &path(&binary), &mut None)
}

pub(crate) fn load_at(
    binary: &Path,
    project_path: &Path,
    digest: &mut Option<String>,
) -> Result<Option<Project>> {
    match fs::symlink_metadata(project_path) {
        Ok(_) => {}
        Err(cause) if cause.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(cause) => return Err(io(project_path, cause)),
    }
    let bytes = match fs::read(project_path) {
        Ok(bytes) => bytes,
        Err(cause) if cause.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(cause) => return Err(io(project_path, cause)),
    };
    let project: Project =
        serde_json::from_slice(&bytes).map_err(|cause| error("project_json", cause.to_string()))?;
    project.validate()?;
    initialize_digest(binary, digest)?;
    if Some(&project.binary_sha256) != digest.as_ref() {
        return Err(error(
            "binary_mismatch",
            "project SHA-256 does not match the binary",
        ));
    }
    Ok(Some(project))
}

/// All cooperating writers lock the binary's stable inode, then read, modify, and rename.
/// Readers see either complete version; no lock file is needed beside the single sidecar.
pub fn update<T>(binary: &Path, change: impl FnOnce(&mut Project) -> Result<T>) -> Result<T> {
    let binary = fs::canonicalize(binary).map_err(|cause| io(binary, cause))?;
    update_at(&binary, &path(&binary), change)
}

pub(crate) fn update_at<T>(
    binary: &Path,
    destination: &Path,
    change: impl FnOnce(&mut Project) -> Result<T>,
) -> Result<T> {
    update_cached(binary, destination, &mut None, change)
}

pub(crate) fn update_cached<T>(
    binary: &Path,
    destination: &Path,
    digest: &mut Option<String>,
    change: impl FnOnce(&mut Project) -> Result<T>,
) -> Result<T> {
    let binary = fs::canonicalize(binary).map_err(|cause| io(binary, cause))?;
    let lock = File::open(&binary).map_err(|cause| io(&binary, cause))?;
    lock.lock().map_err(|cause| io(&binary, cause))?;
    let mut project = match load_at(&binary, destination, digest)? {
        Some(project) => project,
        None => Project {
            raw: None,
            version: 1,
            binary_sha256: {
                initialize_digest(&binary, digest)?;
                digest.clone().expect("the binary hash was initialized")
            },
            annotations: Vec::new(),
        },
    };
    let digest = project.binary_sha256.clone();
    let value = change(&mut project)?;
    if project.binary_sha256 != digest {
        return Err(error(
            "binary_mismatch",
            "imported project belongs to another binary",
        ));
    }
    project.validate()?;
    let bytes = serde_json::to_vec_pretty(&project)
        .map_err(|cause| error("project_json", cause.to_string()))?;
    crate::replace::file(destination, |file| file.write_all(&bytes), true)
        .map_err(|cause| io(destination, cause))?;
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn members_and_slices_have_files_of_their_own() {
        let name = |member, slice| {
            let path = member_path(Path::new("lib.a"), member, slice);
            path.into_os_string().into_string().unwrap()
        };
        assert_eq!(name(None, None), "lib.a.vlk.json");
        assert_eq!(name(Some("foo.o"), None), "lib.a.foo.o.vlk.json");
        assert_eq!(name(Some("x/foo.o"), None), "lib.a.x%2Ffoo.o.vlk.json");
        assert_eq!(name(Some("x%2Ffoo.o"), None), "lib.a.x%252Ffoo.o.vlk.json");
        assert_eq!(name(Some("x_foo.o"), None), "lib.a.x_foo.o.vlk.json");
        assert_eq!(name(None, Some("arm64")), "lib.a.vlk.arm64.json");
    }

    #[test]
    fn absent_project_does_not_open_the_binary() {
        let directory =
            PathBuf::from("target").join(format!("absent-project-{}", std::process::id()));
        let binary = directory.join("missing-binary");
        let mut digest = None;
        assert_eq!(load_at(&binary, &path(&binary), &mut digest).unwrap(), None);
        assert_eq!(digest, None);
    }

    #[test]
    fn session_reuses_the_binary_hash_for_reads_and_writes() {
        let directory = PathBuf::from("target").join(format!("hash-cache-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let binary = directory.join("binary");
        let destination = directory.join("annotations.json");
        fs::write(&binary, b"binary bytes").unwrap();
        let mut digest = None;
        update_cached(&binary, &destination, &mut digest, |_| Ok(())).unwrap();
        let first = load_at(&binary, &destination, &mut digest).unwrap();
        // Cached reads need no binary handle once its immutable session identity is known.
        fs::remove_file(&binary).unwrap();
        assert_eq!(load_at(&binary, &destination, &mut digest).unwrap(), first);
        fs::write(&binary, b"binary bytes").unwrap();
        update_cached(&binary, &destination, &mut digest, |_| Ok(())).unwrap();
        fs::remove_dir_all(directory).unwrap();
    }
}
