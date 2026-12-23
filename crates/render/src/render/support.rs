use super::function::code_names;
use vlk_prototypes::prototypes::headers::{Declared, Platform, declared_on_both, header, needed};

/// The definition `body` of the helper `name`, for code that may already hold it.
pub(super) fn guarded(name: &str, body: &str) -> String {
    let guard = name.to_uppercase();
    format!("#ifndef {guard}\n#define {guard}\n{body}#endif\n\n")
}

pub(super) fn definitions(code: &str, platform: Platform) -> String {
    let names_in_code: rustc_hash::FxHashSet<&str> = code_names(code).collect();
    let mut definitions = super::prelude::platform_mark(platform);
    definitions.push_str("#include <stdint.h>\n\n");
    let mut included: Vec<&str> = code
        .lines()
        .filter_map(|line| line.strip_prefix("#include <")?.strip_suffix('>'))
        .chain(["stdint.h"])
        .collect();
    for (names, header) in [
        (&["bool", "true", "false"][..], "stdbool.h"),
        (&["NULL"][..], "stddef.h"),
    ] {
        if names.iter().any(|name| names_in_code.contains(name)) {
            definitions.push_str(&format!("#include <{header}>\n\n"));
            included.push(header);
        }
    }
    for name in [
        "isunordered",
        "NAN",
        "INFINITY",
        "fma",
        "fmaf",
        "sqrt",
        "sqrtf",
        "fabs",
        "fabsf",
        "trunc",
        "truncf",
        "rint",
        "rintf",
        "round",
        "roundf",
        "floor",
        "floorf",
        "ceil",
        "ceilf",
    ] {
        if names_in_code.contains(name) {
            definitions.push_str("#include <math.h>\n\n");
            break;
        }
    }
    // A library type comes from a header that declares it, as the code's
    // other declarations do; a definition of its own could conflict.
    let mut types: Vec<&str> = names_in_code
        .iter()
        .copied()
        .filter(|name| header(platform, Declared::Type, name).is_some())
        .collect();
    types.sort_unstable();
    for name in types {
        if let Some(header) = needed(platform, Declared::Type, name, included.iter().copied()) {
            definitions.push_str(&format!("#include <{header}>\n\n"));
            included.push(header);
        }
    }
    super::prelude::section(&definitions)
}

/// Whether a system header declares `name`, a function the binary imports.
/// Where the signature data cannot describe it, as with a `va_list` or
/// `long double` parameter, its declaration made from its calls gives way
/// to that header's where the code includes it, so its calls, whose
/// argument types are unknown, go through an unprototyped pointer.
pub(super) fn header_declares_import(name: &str, symbols: &super::Symbols) -> bool {
    matches!(
        symbols.target_format,
        Some(vlk_base::target::Format::Elf | vlk_base::target::Format::MachO)
    ) && header(
        Platform::of(symbols.target_format),
        Declared::Function,
        name,
    )
    .is_some()
        && (symbols
            .import_thunks
            .iter()
            .any(|address| symbols.function_name(*address) == name)
            || symbols
                .import_slots
                .values()
                .any(|slot| vlk_types::types::sanitize(slot) == name))
}

pub(super) fn prototype(
    name: &str,
    prototype: &vlk_prototypes::prototypes::Prototype,
    format: Option<vlk_base::target::Format>,
) -> String {
    // A header of one system alone would keep the code from compiling on the other.
    if let Some(header) = declaration_header(name, format)
        && declared_on_both(
            Platform::of(format),
            Declared::Function,
            name,
            [header].into_iter(),
        )
    {
        return format!("#include <{header}>\n");
    }
    let mut records = Vec::new();
    for ty in prototype.params.iter().chain([&prototype.ret]) {
        if let Some(record) = vlk_prototypes::prototypes::record_name(ty) {
            records.push(format!("{record}; "));
        }
    }
    records.sort();
    records.dedup();
    let mut params = prototype
        .params
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    if !params.is_empty() && prototype.variadic {
        params.push_str(", ...");
    } else if params.is_empty() && !prototype.variadic {
        params.push_str("void");
    }
    // Parentheses keep function-like macros in host headers from expanding declarations.
    let text = super::declaration(&prototype.ret, &format!("({name})({params})"));
    format!("{}{text};\n", records.concat())
}

/// The system header that declares the library function `name`.
pub(super) fn declaration_header(
    name: &str,
    format: Option<vlk_base::target::Format>,
) -> Option<&'static str> {
    use vlk_base::target::Format;
    if matches!(format, Some(Format::Pe | Format::Coff)) {
        return None;
    }
    header(Platform::of(format), Declared::Function, name)
}

/// Whether debug information declares a function as the library does, so that it is the
/// library's and not one of the program with its name.
pub(super) fn declared_alike(
    signature: &vlk_types::types::DeclaredSignature,
    format: Option<vlk_base::target::Format>,
    name: &str,
) -> bool {
    let macho = format == Some(vlk_base::target::Format::MachO);
    vlk_prototypes::prototypes::of(name, macho).is_some_and(|prototype| {
        prototype.params.len() == signature.params.len()
            && prototype
                .params
                .iter()
                .zip(&signature.params)
                .all(|(library, (_, debug))| {
                    library == debug
                        || library.is_pointer() && debug.is_pointer()
                        || library.integer().is_some() && library.integer() == debug.integer()
                })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn includes(code: &str) -> Vec<String> {
        definitions(code, Platform::Linux)
            .lines()
            .filter_map(|line| line.strip_prefix("#include <")?.strip_suffix('>'))
            .map(str::to_owned)
            .collect()
    }

    #[test]
    fn included_headers_declare_the_library_types_the_code_uses() {
        let preluded = super::super::prelude::section("#include <signal.h>\n#include <wchar.h>\n");
        let declared_by_prelude =
            format!("{preluded}int f(sigset_t *mask, FILE *file, size_t n);\n");
        for (code, expected) in [
            (
                "int f(fd_set *set, sigset_t *mask, pthread_cond_t *c);",
                &["stdint.h", "sys/types.h", "sys/select.h"][..],
            ),
            ("int f(DIR *directory);", &["stdint.h", "dirent.h"]),
            ("uint64_t f(size_t n);", &["stdint.h", "stddef.h"]),
            (&declared_by_prelude, &["stdint.h"]),
            (
                "uint64_t f(uint64_t open, uint64_t stat) { return open + stat; }",
                &["stdint.h"],
            ),
        ] {
            assert_eq!(includes(code), expected, "{code}");
        }
    }

    fn importing(format: vlk_base::target::Format) -> super::super::Symbols {
        super::super::Symbols {
            functions: [(0x1000, "execle".into()), (0x2000, "execlp".into())]
                .into_iter()
                .collect(),
            import_thunks: [0x1000].into_iter().collect(),
            target_format: Some(format),
            ..Default::default()
        }
    }

    #[test]
    fn only_imports_a_system_header_declares_are_called_unprototyped() {
        let symbols = importing(vlk_base::target::Format::Elf);
        assert!(header_declares_import("execle", &symbols));
        // A function of the binary itself is not the library's.
        assert!(!header_declares_import("execlp", &symbols));
        assert!(!header_declares_import("sub_1000", &symbols));
        let symbols = importing(vlk_base::target::Format::Pe);
        assert!(!header_declares_import("execle", &symbols));
    }
}
