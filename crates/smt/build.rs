//! Digests the source the whole-function check is built from, so that a
//! verdict kept from an earlier run is reused only by the same check.

use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

/// This crate, the crates the check reads the IR through, and the analysis
/// files whose code the check runs to build its assumptions; the passes,
/// which only produce what is checked, are not among them.
const SOURCES: [&str; 9] = [
    "src",
    "../ir/src",
    "../arch/src",
    "../types/src",
    "../base/src",
    "../analysis/src/ssa/mod.rs",
    "../analysis/src/ssa/split.rs",
    "../analysis/src/ssa/dom.rs",
    "../../Cargo.lock",
];

/// A module built only for tests or proofs is left out, so the check does not
/// depend on it.
fn files(path: &Path, found: &mut Vec<PathBuf>) {
    if path.is_dir() {
        for entry in std::fs::read_dir(path).expect("read a source directory") {
            files(&entry.expect("a directory entry").path(), found);
        }
    } else if !test_only(path) {
        found.push(path.to_owned());
    }
}

/// Whether the Rust module `file` holds, or one around it, is declared under
/// `#[cfg(test)]` or `#[cfg(kani)]`. The declaration is in the file of the
/// module around it, or, for a module inside an inline one, further out.
fn test_only(file: &Path) -> bool {
    if file.extension().is_none_or(|extension| extension != "rs") {
        return false;
    }
    let (Some(directory), Some(stem)) = (file.parent(), file.file_stem()) else {
        return false;
    };
    let (name, directory) = match stem.to_str() {
        Some("lib" | "main" | "build") | None => return false,
        Some("mod") => match (
            directory.file_name().and_then(|name| name.to_str()),
            directory.parent(),
        ) {
            (Some(name), Some(parent)) => (name, parent),
            _ => return false,
        },
        Some(name) => (name, directory),
    };
    let declaration = format!("mod {name};");
    for around in directory.ancestors() {
        for outer in [
            around.with_extension("rs"),
            around.join("mod.rs"),
            around.join("lib.rs"),
        ] {
            let Ok(source) = std::fs::read_to_string(&outer) else {
                continue;
            };
            let mut attribute = "";
            for line in source.lines().map(str::trim) {
                if line == declaration
                    || line
                        .strip_prefix("pub")
                        .is_some_and(|rest| rest.ends_with(&format!(" {declaration}")))
                {
                    return matches!(attribute, "#[cfg(test)]" | "#[cfg(kani)]")
                        || test_only(&outer);
                }
                if !line.is_empty() {
                    attribute = line;
                }
            }
        }
    }
    false
}

fn main() {
    let mut found = Vec::new();
    // A published package holds only this crate; the version stands in for the others.
    for source in SOURCES
        .into_iter()
        .filter(|source| Path::new(source).exists())
    {
        println!("cargo::rerun-if-changed={source}");
        files(Path::new(source), &mut found);
    }
    found.sort();
    let mut digest = Sha256::new();
    digest.update(env!("CARGO_PKG_VERSION").as_bytes());
    for file in &found {
        let contents = std::fs::read(file).expect("read a source file");
        digest.update(file.to_string_lossy().as_bytes());
        digest.update((contents.len() as u64).to_le_bytes());
        digest.update(&contents);
    }
    let hex: String = digest
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    println!("cargo::rustc-env=VLK_CHECK_SOURCE={hex}");
    let listed: Vec<_> = found.iter().map(|file| file.to_string_lossy()).collect();
    println!("cargo::rustc-env=VLK_CHECK_FILES={}", listed.join(":"));
}
