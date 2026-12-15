//! The C library headers that declare each name when included with the
//! compiler's default feature macros, as printed code is compiled: those
//! that declare it on macOS as well as on Linux, then the rest, each
//! preferred first.

use rustc_hash::FxHashMap;

use serde::Deserialize;

/// What a header declares a name as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Declared {
    Function,
    Variable,
    Type,
    /// A structure or union, named with its `struct` or `union` keyword.
    Record,
}

#[derive(Deserialize)]
struct Declaring<'a>(#[serde(borrow)] Vec<&'a str>, #[serde(borrow)] Vec<&'a str>);

type Table<'a> = FxHashMap<&'a str, Declaring<'a>>;

#[derive(Deserialize)]
pub(super) struct Headers<'a> {
    #[serde(borrow)]
    functions: Table<'a>,
    #[serde(borrow)]
    variables: Table<'a>,
    #[serde(borrow)]
    types: Table<'a>,
    #[serde(borrow)]
    records: Table<'a>,
}

fn declaring(kind: Declared, name: &str) -> Option<&'static Declaring<'static>> {
    let headers = super::generated::linux_headers();
    match kind {
        Declared::Function => &headers.functions,
        Declared::Variable => &headers.variables,
        Declared::Type => &headers.types,
        Declared::Record => &headers.records,
    }
    .get(name)
}

/// The headers to choose from for `name`: those that declare it on either
/// system, or failing that on Linux.
fn portable(kind: Declared, name: &str) -> &'static [&'static str] {
    declaring(kind, name).map_or(
        &[],
        |Declaring(portable, other)| {
            if portable.is_empty() { other } else { portable }
        },
    )
}

/// The header that declares `name` as `kind`, if any does.
#[must_use]
pub fn header(kind: Declared, name: &str) -> Option<&'static str> {
    portable(kind, name).first().copied()
}

/// Whether one of the `included` headers declares `name` as `kind` on Linux.
#[must_use]
pub fn declared<'a>(
    kind: Declared,
    name: &str,
    mut included: impl Iterator<Item = &'a str>,
) -> bool {
    declaring(kind, name).is_some_and(|Declaring(portable, other)| {
        included.any(|header| portable.contains(&header) || other.contains(&header))
    })
}

/// Whether one of the `included` headers declares `name` as `kind` on
/// either system.
#[must_use]
pub fn declared_on_both<'a>(
    kind: Declared,
    name: &str,
    mut included: impl Iterator<Item = &'a str>,
) -> bool {
    declaring(kind, name)
        .is_some_and(|Declaring(portable, _)| included.any(|header| portable.contains(&header)))
}

/// The header to include for `name`, or `None` when no header declares it
/// or one of the `included` headers already does on either system.
#[must_use]
pub fn needed<'a>(
    kind: Declared,
    name: &str,
    mut included: impl Iterator<Item = &'a str>,
) -> Option<&'static str> {
    let headers = portable(kind, name);
    let first = headers.first()?;
    (!included.any(|header| headers.contains(&header))).then_some(*first)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn library_names_have_their_portable_headers() {
        assert_eq!(header(Declared::Record, "struct stat"), Some("sys/stat.h"));
        assert_eq!(header(Declared::Type, "size_t"), Some("stddef.h"));
        assert_eq!(header(Declared::Type, "FILE"), Some("stdio.h"));
        assert_eq!(header(Declared::Type, "pid_t"), Some("sys/types.h"));
        assert_eq!(header(Declared::Function, "execle"), Some("unistd.h"));
        assert_eq!(header(Declared::Variable, "optarg"), Some("unistd.h"));
    }

    #[test]
    fn names_only_extensions_declare_have_no_header() {
        // Declared by <errno.h> and <unistd.h> only with _GNU_SOURCE.
        assert_eq!(header(Declared::Variable, "program_invocation_name"), None);
        assert_eq!(header(Declared::Variable, "environ"), None);
        assert_eq!(header(Declared::Function, "pipe2"), None);
    }

    #[test]
    fn headers_that_declare_a_name_on_linux_only_count_as_declaring_it() {
        // <fcntl.h> defines it on Linux only.
        assert!(declared(
            Declared::Record,
            "struct stat",
            ["fcntl.h"].into_iter()
        ));
        assert_eq!(
            needed(Declared::Record, "struct stat", ["fcntl.h"].into_iter()),
            Some("sys/stat.h")
        );
        assert!(!declared_on_both(
            Declared::Record,
            "struct stat",
            ["fcntl.h"].into_iter()
        ));
        assert!(declared_on_both(
            Declared::Record,
            "struct stat",
            ["sys/stat.h"].into_iter()
        ));
        assert!(!declared(
            Declared::Record,
            "struct stat",
            ["stdio.h"].into_iter()
        ));
    }

    #[test]
    fn a_name_an_included_header_declares_needs_no_other() {
        assert_eq!(
            needed(Declared::Type, "uint64_t", ["stdint.h"].into_iter()),
            None
        );
        assert_eq!(
            needed(Declared::Type, "size_t", ["stdio.h"].into_iter()),
            None
        );
        assert_eq!(
            needed(Declared::Type, "size_t", ["stdint.h"].into_iter()),
            Some("stddef.h")
        );
        // <sys/types.h> declares it on Linux only.
        assert_eq!(
            needed(Declared::Type, "sigset_t", ["sys/types.h"].into_iter()),
            Some("sys/select.h")
        );
        assert_eq!(needed(Declared::Type, "vlk_unknown", [].into_iter()), None);
    }
}
