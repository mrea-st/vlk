//! What a file takes from others, and what it offers to them.

use std::collections::{BTreeMap, BTreeSet};

use object::read::elf::{Dyn as _, ElfFile, FileHeader};
use object::read::{ExportTarget, File as ObjFile, NameOrOrdinal};
use object::{Object as _, ObjectKind, ObjectSection as _};
use rustc_hash::FxHashMap;

use super::load::limited_exports;

/// The library of each of `imports`, which are names by their slots, where the file tells.
pub(super) fn libraries(
    file: &ObjFile,
    imports: &BTreeMap<u64, String>,
    qualified: &FxHashMap<u64, String>,
) -> FxHashMap<u64, String> {
    if !qualified.is_empty() {
        let library =
            |(slot, name): (&u64, &String)| Some((*slot, name.split_once('!')?.0.to_owned()));
        return qualified.iter().filter_map(library).collect();
    }
    let mut needed = file
        .import_libraries()
        .into_iter()
        .flatten()
        .filter_map(|library| Some(library.ok()?.name()));
    // A symbol without a version may be of any library.
    let only = needed.next().filter(|_| needed.next().is_none());
    let mut libraries = FxHashMap::default();
    for import in file.imports().into_iter().flatten().flatten() {
        let library = Some(import.library()).filter(|library| !library.is_empty());
        if let (NameOrOrdinal::Name(name), Some(library)) = (import.name(), library.or(only)) {
            let library = library
                .rsplit(|byte| *byte == b'/')
                .next()
                .unwrap_or(library);
            libraries.insert(name, library);
        }
    }
    let library = |(slot, name): (&u64, &String)| {
        let library = libraries.get(name.as_bytes())?;
        Some((*slot, String::from_utf8_lossy(library).into_owned()))
    };
    imports.iter().filter_map(library).collect()
}

/// The addresses of what a library exports. What a program exports is no offer: a linker
/// lists there what a library may replace or the program has twice.
pub(super) fn exports(file: &ObjFile) -> BTreeSet<u64> {
    let program = match file {
        ObjFile::Elf32(elf) => elf_program(elf),
        ObjFile::Elf64(elf) => elf_program(elf),
        _ => file.kind() != ObjectKind::Dynamic,
    };
    let exports = file.exports().ok().filter(|_| !program);
    limited_exports(exports.into_iter().flatten().flatten())
        .filter_map(|export| match export.target() {
            ExportTarget::Address { address } => Some(address),
            _ => None,
        })
        .collect()
}

/// A program at any address has the type of a library. It names an interpreter, which the C
/// library may do as well, but gives itself no name.
fn elf_program<Elf: FileHeader>(file: &ElfFile<'_, Elf>) -> bool {
    let sections = file.elf_section_table();
    let named = sections
        .dynamic(file.endian(), file.data())
        .ok()
        .flatten()
        .is_some_and(|(entries, _)| {
            entries
                .iter()
                .any(|entry| entry.tag(file.endian()) == object::elf::DT_SONAME)
        });
    let interpreted = file
        .sections()
        .any(|section| section.name() == Ok(".interp"));
    file.kind() != ObjectKind::Dynamic || interpreted && !named
}
