//! Whose code each function of an image is.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::language::Language;
use super::{Function, Image, go, library, names};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Origin {
    /// The program's own, or not known to be of another origin.
    Own,
    Library,
    /// Made by the compiler or linker, or put in for the start of a program.
    Compiler,
}

/// What comes with every Rust program.
const RUST_CRATES: [&str; 9] = [
    "std",
    "core",
    "alloc",
    "compiler_builtins",
    "panic_abort",
    "panic_unwind",
    "proc_macro",
    "std_detect",
    "test",
];

const RUST_PRIMITIVES: [&str; 18] = [
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
    "i128", "isize", "f32", "f64", "fn",
];

/// Functions compilers and linkers put into a program, without the underscores before the
/// names.
const START: [&str; 14] = [
    "start",
    "init",
    "fini",
    "mainCRTStartup",
    "WinMainCRTStartup",
    "DllMainCRTStartup",
    "do_global_dtors_aux",
    "do_global_ctors_aux",
    "libc_csu_init",
    "libc_csu_fini",
    "libc_start_call_main",
    "dl_relocate_static_pie",
    "stack_chk_fail_local",
    "wasm_call_ctors",
];

/// What the names of others begin with, again without the underscores before them.
const MADE: [&str; 6] = [
    "GLOBAL__",
    "cxx_global_",
    "clang_",
    "x86.get_pc_thunk.",
    "scrt_",
    "swift_memcpy",
];

impl Image {
    /// The origin of each function, as far as signatures, names and the paths of source files
    /// in the image tell.
    #[must_use]
    pub fn origins(&self) -> BTreeMap<u64, Origin> {
        let origins = Origins {
            image: self,
            crates: library_crates(self),
            module: go::module_path(self),
        };
        let functions = self.functions.values();
        functions
            .map(|function| (function.addr, origins.of(function)))
            .collect()
    }
}

struct Origins<'a> {
    image: &'a Image,
    /// The Rust crates that were built from a package registry.
    crates: BTreeSet<String>,
    /// The path of the Go module the program was built from.
    module: Option<&'a str>,
}

impl Origins<'_> {
    fn of(&self, function: &Function) -> Origin {
        let signed = function
            .library
            .as_ref()
            .is_some_and(|evidence| evidence.certainty != library::Certainty::Unconfirmed);
        if signed || function.is_import_stub() {
            return Origin::Library;
        }
        let Some(name) = function.name.as_deref() else {
            return Origin::Own;
        };
        if made(name) {
            return Origin::Compiler;
        }
        match self.image.language_of(function.addr) {
            Some(Language::Rust) => self.of_rust(name, function.addr),
            Some(Language::Go) => self.of_go(name),
            language => {
                let scope = names::parts(name, language).scope;
                let root = scope.split("::").next();
                if matches!(root, Some("std" | "__gnu_cxx" | "__cxxabiv1")) {
                    Origin::Library
                } else {
                    Origin::Own
                }
            }
        }
    }

    fn of_rust(&self, name: &str, address: u64) -> Origin {
        if !name.contains("::") {
            // Only what is written to be called from outside has a name without a crate.
            return match name {
                _ if name.starts_with("__") => Origin::Compiler,
                _ if self.image.exports.contains(&address) => Origin::Own,
                "main" | "_main" => Origin::Compiler,
                _ => Origin::Library,
            };
        }
        let library = |name: &String| {
            RUST_CRATES.contains(&name.as_str())
                || RUST_PRIMITIVES.contains(&name.as_str())
                || self.crates.contains(name)
        };
        if names::crates(name).iter().all(library) {
            Origin::Library
        } else {
            Origin::Own
        }
    }

    fn of_go(&self, name: &str) -> Origin {
        if name.starts_with("type:") || name.starts_with("go:") {
            return Origin::Compiler;
        }
        let package = names::parts(name, Some(Language::Go)).scope;
        let own = package == "main"
            || self.module.is_some_and(|module| {
                package
                    .strip_prefix(module)
                    .is_some_and(|inside| inside.is_empty() || inside.starts_with('/'))
            });
        // The packages of the language have no domain before them.
        let domain = package
            .split('/')
            .next()
            .is_some_and(|first| first.contains('.'));
        if own || domain && self.module.is_none() {
            Origin::Own
        } else {
            Origin::Library
        }
    }
}

fn made(name: &str) -> bool {
    let bare = name.trim_start_matches('_');
    let reserved = bare.len() < name.len();
    reserved && (START.contains(&bare) || MADE.iter().any(|start| bare.starts_with(start)))
        || bare.starts_with("OUTLINED_FUNCTION_")
        || matches!(
            bare,
            "frame_dummy" | "register_tm_clones" | "deregister_tm_clones" | "call_weak_fn"
        )
        || name.contains(" thunk to ")
        || name.contains(".cold")
}

/// The crates whose source files lay in a package registry or among what the standard library
/// is built from: the messages of panics name the files.
fn library_crates(image: &Image) -> BTreeSet<String> {
    let mut crates = BTreeSet::new();
    for section in image.sections.iter().filter(|section| !section.executable) {
        let Some(bytes) = image.section_bytes(section) else {
            continue;
        };
        for (mark, index) in [("registry/src/", true), ("/rust/deps/", false)] {
            for at in memchr::memmem::find_iter(bytes, mark) {
                let path = &bytes[at + mark.len()..];
                let mut parts = path[..path.len().min(256)].split(|byte| *byte == b'/');
                let package = if index { parts.nth(1) } else { parts.next() };
                let package = package.and_then(|part| std::str::from_utf8(part).ok());
                crates.extend(package.and_then(without_version));
            }
        }
    }
    crates
}

/// The crate of the package `name-1.2.3`.
fn without_version(package: &str) -> Option<String> {
    let version =
        |(at, _): &(usize, &str)| package[at + 1..].starts_with(|sign: char| sign.is_ascii_digit());
    let (at, _) = package.match_indices('-').find(version)?;
    Some(package[..at].replace('-', "_"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::loader::{NameSource, upsert};
    use vlk_base::target::Isa;

    #[test]
    fn names_and_paths_tell_the_origin() {
        let text = b"\0/home/u/.cargo/registry/src/index-1/small-map-1.2.3/src/lib.rs\0".to_vec();
        let mut image = Image::from_code(Isa::X86_64, 0x1000, text);
        let sections: Vec<_> = image.sections.iter().cloned().collect();
        let data = |section| super::super::Section {
            executable: false,
            ..section
        };
        image.sections = sections.into_iter().map(data).collect::<Vec<_>>().into();
        image.exports.insert(0x1004);
        let mut check = |language, names: &[(&str, Origin)]| {
            image.set_language(language);
            image.functions.clear();
            for (address, (name, _)) in (0x1000..).zip(names) {
                let name = Some((*name).to_owned());
                upsert(
                    &mut image.functions,
                    address,
                    name,
                    Some(1),
                    NameSource::Symtab,
                );
            }
            let origins = image.origins();
            for (found, (name, origin)) in origins.values().zip(names) {
                assert_eq!(found, origin, "{name}");
            }
        };
        check(
            Language::Rust,
            &[
                ("app::run", Origin::Own),
                ("small_map::Map::get", Origin::Library),
                (
                    "<alloc::vec::Vec<app::T> as core::clone::Clone>::clone",
                    Origin::Library,
                ),
                ("<alloc::vec::Vec<u8> as app::Read>::read", Origin::Own),
                ("exported", Origin::Own),
                ("__rust_alloc", Origin::Compiler),
                ("memcpy", Origin::Library),
            ],
        );
        check(
            Language::Cpp,
            &[
                ("std::vector<int>::push_back(int)", Origin::Library),
                ("app::f(std::string)", Origin::Own),
                ("__GLOBAL__sub_I_a.cc", Origin::Compiler),
                ("_start", Origin::Compiler),
                ("start", Origin::Own),
            ],
        );
        check(
            Language::Go,
            &[
                ("main.main", Origin::Own),
                ("fmt.Println", Origin::Library),
                ("type:.eq.main.T", Origin::Compiler),
            ],
        );
    }
}
