//! The functions that libraries export, by name alone: more than those whose declarations are known.

use vlk_base::target::{Format, Isa};
use vlk_loader::loader::Image;

/// A library on a line of its own and its functions on the next, each library after an empty line.
const WINDOWS: &str = include_str!("windows-exports.txt");

/// The libraries of Windows with their functions, those most programs use first.
pub fn windows_libraries() -> impl Iterator<Item = (&'static str, std::str::Lines<'static>)> {
    (WINDOWS.split("\n\n")).filter_map(|library| {
        let (name, functions) = library.split_once('\n')?;
        Some((name, functions.lines()))
    })
}

/// What the library of Windows called `dll` exports, for its name in lower case.
pub fn windows_exports(dll: &str) -> impl Iterator<Item = &'static str> {
    let holder = match dll {
        "kernelbase.dll" => "kernel32.dll",
        _ if dll.starts_with("api-ms-win-crt-") => "ucrtbase.dll",
        _ => dll,
    };
    let mut libraries = windows_libraries();
    let found = libraries.find(|(name, _)| *name == holder);
    found.into_iter().flat_map(|(_, functions)| functions)
}

/// The functions of libraries that a program for the system of `image` may look up by their names.
/// Code without a file format may be for any system.
#[must_use]
pub fn known_functions(image: &Image) -> Vec<&'static str> {
    let windows = match image.format {
        Format::Pe | Format::Coff => true,
        Format::Raw => matches!(image.isa, Isa::X86_64 | Isa::I386),
        _ => false,
    };
    let windows = (windows.then(windows_libraries).into_iter().flatten())
        .flat_map(|(_, functions)| functions);
    let others = super::generated::functions(image.format);
    let mut seen = rustc_hash::FxHashSet::default();
    (windows.chain(others))
        .filter(|name| seen.insert(*name))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_library_has_functions_and_is_found_by_its_names() {
        let libraries: Vec<_> = windows_libraries().collect();
        assert_eq!(libraries.len(), 30);
        for (name, functions) in libraries {
            let functions: Vec<_> = functions.collect();
            assert!(functions.len() > 10 && functions.is_sorted(), "{name}");
            assert!(windows_exports(name).eq(functions), "{name}");
        }
        for (library, function) in [
            ("ntdll.dll", "NtCreateThreadEx"),
            ("kernelbase.dll", "VirtualAlloc"),
            ("api-ms-win-crt-stdio-l1-1-0.dll", "fopen"),
        ] {
            assert!(windows_exports(library).any(|name| name == function));
        }
        assert_eq!(windows_exports("other.dll").count(), 0);
    }
}
