//! Files and directories made under a name of their own.

use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{ErrorKind, Result};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT: AtomicU64 = AtomicU64::new(0);

/// Makes something with `create` under a name nothing has that starts with `stem`. A run
/// that was killed may have left one of the names of this process.
pub(crate) fn unused<T>(stem: &OsStr, create: impl Fn(&Path) -> Result<T>) -> Result<(PathBuf, T)> {
    loop {
        let mut name = stem.to_owned();
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        name.push(format!(".{}.{number}.tmp", std::process::id()));
        let path = PathBuf::from(name);
        match create(&path) {
            Err(error) if error.kind() == ErrorKind::AlreadyExists => {}
            made => return made.map(|made| (path, made)),
        }
    }
}

/// Puts a file with what `write` writes at `destination` at once, so that a reader sees the one before
/// or this one. A `durable` one is on the disk when this returns. The permissions of the one
/// before and a symbolic link to it stay.
pub(crate) fn file(
    destination: &Path,
    write: impl FnOnce(&mut File) -> Result<()>,
    durable: bool,
) -> Result<()> {
    let destination = &fs::canonicalize(destination).unwrap_or_else(|_| destination.to_owned());
    let permissions = fs::metadata(destination).map(|before| before.permissions());
    let (temporary, mut file) = unused(destination.as_os_str(), |path| File::create_new(path))?;
    let written = permissions
        .map_or(Ok(()), |permissions| file.set_permissions(permissions))
        .and_then(|()| write(&mut file))
        .and_then(|()| if durable { file.sync_all() } else { Ok(()) })
        .and_then(|()| fs::rename(&temporary, destination));
    if written.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    written?;
    match destination.parent() {
        Some(parent) if durable => {
            let parent = if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            };
            File::open(parent)?.sync_all()
        }
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    #[test]
    fn a_name_a_killed_run_left_is_passed_over() {
        let directory = PathBuf::from("target").join(format!("replace-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let destination = directory.join("file");
        let next = NEXT.load(Ordering::Relaxed);
        for number in next..next + 64 {
            let left = format!("file.{}.{number}.tmp", std::process::id());
            fs::write(directory.join(left), "left").unwrap();
        }
        file(&destination, |file| file.write_all(b"new"), true).unwrap();
        assert_eq!(fs::read(&destination).unwrap(), b"new");
        fs::remove_dir_all(directory).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn permissions_and_links_stay() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let directory = PathBuf::from("target").join(format!("kept-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let (real, link) = (directory.join("real"), directory.join("link"));
        fs::write(&real, "old").unwrap();
        fs::set_permissions(&real, fs::Permissions::from_mode(0o600)).unwrap();
        symlink("real", &link).unwrap();
        file(&link, |file| file.write_all(b"new"), false).unwrap();
        assert!(fs::symlink_metadata(&link).unwrap().is_symlink());
        assert_eq!(fs::read(&real).unwrap(), b"new");
        let mode = fs::metadata(&real).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
        fs::remove_dir_all(directory).unwrap();
    }
}
