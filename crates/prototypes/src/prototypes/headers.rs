//! The C library headers that declare each name on a platform when
//! included with the compiler's default feature macros, as printed code is
//! compiled: those that declare it on the other platform too, then the
//! rest, each preferred first.

use serde::Deserialize;
use vlk_types::types::CType;

use super::lines::{Asked, Lines, parsed};

/// The C library whose headers printed code is compiled with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Platform {
    #[default]
    Linux,
    MacOs,
}

impl Platform {
    /// The platform a binary of `format` is compiled for: macOS for Mach-O,
    /// otherwise Linux, whose declarations other formats share.
    #[must_use]
    pub fn of(format: Option<vlk_base::target::Format>) -> Self {
        if format == Some(vlk_base::target::Format::MachO) {
            Self::MacOs
        } else {
            Self::Linux
        }
    }
}

/// The structures that the declarations of Linux name by a typedef no header makes with the
/// default feature macros.
pub const EXTENSION_TYPES: [&str; 3] = ["Dl_info", "FTS64", "glob64_t"];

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
struct Declaring<'a>(
    #[serde(borrow)] Box<[&'a str]>,
    #[serde(borrow)] Box<[&'a str]>,
);

/// The headers of one platform that declare each name, under what they declare it as.
struct Headers {
    lines: Lines,
    asked: Asked<Declaring<'static>>,
}

impl Headers {
    const fn of(text: &'static str) -> Self {
        Self {
            lines: Lines::of(text),
            asked: Asked::nothing(),
        }
    }
}

static LINUX: Headers = Headers::of(include_str!("linux-headers.json"));
static MACOS: Headers = Headers::of(include_str!("macos-headers.json"));

/// The functions of the C library of Linux whose names a header gives, with the default
/// feature macros, to other functions of the library, with that header. `<string.h>` calls
/// `__xpg_strerror_r`, which returns an `int`, and `<libgen.h>` `__xpg_basename`, which
/// changes its argument.
const GIVEN_AWAY: [(&str, &str); 2] = [("strerror_r", "string.h"), ("basename", "libgen.h")];

/// Whether one of the `included` headers means another function by `name` than the library
/// has under it.
#[must_use]
pub fn means_another<'a>(
    platform: Platform,
    name: &str,
    mut included: impl Iterator<Item = &'a str>,
) -> bool {
    let header = GIVEN_AWAY.iter().find(|(given, _)| *given == name);
    platform == Platform::Linux
        && header.is_some_and(|(_, header)| included.any(|included| included == *header))
}

fn declaring(
    platform: Platform,
    kind: Declared,
    name: &str,
) -> Option<&'static Declaring<'static>> {
    let given_away = || GIVEN_AWAY.iter().any(|(given, _)| *given == name);
    if platform == Platform::Linux && kind == Declared::Function && given_away() {
        return None;
    }
    let headers = match platform {
        Platform::Linux => &LINUX,
        Platform::MacOs => &MACOS,
    };
    let kind = match kind {
        Declared::Function => "function",
        Declared::Variable => "variable",
        Declared::Type => "type",
        Declared::Record => "record",
    };
    let found = headers.lines.get(kind, name)?;
    Some(headers.asked.get(found, parsed))
}

/// The headers to choose from for `name`: those that declare it on both
/// systems, or failing that on `platform`.
fn portable(platform: Platform, kind: Declared, name: &str) -> &'static [&'static str] {
    declaring(platform, kind, name).map_or(
        &[],
        |Declaring(portable, other)| {
            if portable.is_empty() { other } else { portable }
        },
    )
}

/// The header that declares `name` as `kind` on `platform`, if any does.
#[must_use]
pub fn header(platform: Platform, kind: Declared, name: &str) -> Option<&'static str> {
    portable(platform, kind, name).first().copied()
}

/// Whether one of the `included` headers declares `name` as `kind` on
/// `platform`.
#[must_use]
pub fn declared<'a>(
    platform: Platform,
    kind: Declared,
    name: &str,
    mut included: impl Iterator<Item = &'a str>,
) -> bool {
    declaring(platform, kind, name).is_some_and(|Declaring(portable, other)| {
        included.any(|header| portable.contains(&header) || other.contains(&header))
    })
}

/// Whether one of the `included` headers declares `name` as `kind` on
/// both systems.
#[must_use]
pub fn declared_on_both<'a>(
    platform: Platform,
    kind: Declared,
    name: &str,
    mut included: impl Iterator<Item = &'a str>,
) -> bool {
    declaring(platform, kind, name)
        .is_some_and(|Declaring(portable, _)| included.any(|header| portable.contains(&header)))
}

/// The header that declares the function `name` on both systems with types C converts to
/// and from alike: of any other a call compiles on one of them only.
#[must_use]
pub fn portable_header(platform: Platform, name: &str) -> Option<&'static str> {
    let header = declaring(platform, Declared::Function, name)?.0.first()?;
    let [linux, macos] = [false, true].map(|macho| super::of(name, macho));
    let (linux, macos) = (linux?, macos?);
    let alike = |a: &CType, b: &CType| a == b || a.integer().is_some() && b.integer().is_some();
    let params = linux.params.iter().zip(&macos.params);
    (linux.variadic == macos.variadic
        && linux.params.len() == macos.params.len()
        && alike(&linux.ret, &macos.ret)
        && params.into_iter().all(|(a, b)| alike(a, b)))
    .then_some(*header)
}

/// The header to include for `name` on `platform`, or `None` when no
/// header declares it or one of the `included` headers already does.
#[must_use]
pub fn needed<'a>(
    platform: Platform,
    kind: Declared,
    name: &str,
    mut included: impl Iterator<Item = &'a str>,
) -> Option<&'static str> {
    let headers = portable(platform, kind, name);
    let first = headers.first()?;
    (!included.any(|header| headers.contains(&header))).then_some(*first)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn library_names_have_their_portable_headers() {
        assert_eq!(
            header(Platform::Linux, Declared::Record, "struct stat"),
            Some("sys/stat.h")
        );
        assert_eq!(
            header(Platform::Linux, Declared::Type, "size_t"),
            Some("stddef.h")
        );
        assert_eq!(
            header(Platform::Linux, Declared::Type, "FILE"),
            Some("stdio.h")
        );
        assert_eq!(
            header(Platform::Linux, Declared::Type, "pid_t"),
            Some("sys/types.h")
        );
        assert_eq!(
            header(Platform::Linux, Declared::Function, "execle"),
            Some("unistd.h")
        );
        assert_eq!(
            header(Platform::Linux, Declared::Variable, "optarg"),
            Some("unistd.h")
        );
    }

    #[test]
    fn names_only_extensions_declare_have_no_header() {
        // Declared by <errno.h> and <unistd.h> only with _GNU_SOURCE.
        assert_eq!(
            header(
                Platform::Linux,
                Declared::Variable,
                "program_invocation_name"
            ),
            None
        );
        assert_eq!(header(Platform::Linux, Declared::Variable, "environ"), None);
        assert_eq!(header(Platform::Linux, Declared::Function, "pipe2"), None);
    }

    #[test]
    fn a_header_that_means_another_function_does_not_declare_it() {
        let declares = |platform| header(platform, Declared::Function, "strerror_r");
        assert_eq!(declares(Platform::Linux), None);
        assert_eq!(declares(Platform::MacOs), Some("string.h"));
        let another = |platform, name| means_another(platform, name, ["string.h"].into_iter());
        assert!(another(Platform::Linux, "strerror_r"));
        assert!(!another(Platform::Linux, "basename"));
        assert!(!another(Platform::MacOs, "strerror_r"));
    }

    #[test]
    fn headers_that_declare_a_name_on_linux_only_count_as_declaring_it() {
        // <fcntl.h> defines it on Linux only.
        assert!(declared(
            Platform::Linux,
            Declared::Record,
            "struct stat",
            ["fcntl.h"].into_iter()
        ));
        assert_eq!(
            needed(
                Platform::Linux,
                Declared::Record,
                "struct stat",
                ["fcntl.h"].into_iter()
            ),
            Some("sys/stat.h")
        );
        assert!(!declared_on_both(
            Platform::Linux,
            Declared::Record,
            "struct stat",
            ["fcntl.h"].into_iter()
        ));
        assert!(declared_on_both(
            Platform::Linux,
            Declared::Record,
            "struct stat",
            ["sys/stat.h"].into_iter()
        ));
        assert!(!declared(
            Platform::Linux,
            Declared::Record,
            "struct stat",
            ["stdio.h"].into_iter()
        ));
    }

    #[test]
    fn each_platform_has_the_headers_of_its_own_library() {
        let macos = Platform::MacOs;
        // Declared on macOS only, and on both by other headers.
        assert_eq!(
            header(macos, Declared::Function, "fflagstostr"),
            Some("unistd.h")
        );
        assert_eq!(
            header(Platform::Linux, Declared::Function, "fflagstostr"),
            None
        );
        assert!(declared(
            macos,
            Declared::Record,
            "struct tm",
            ["wchar.h"].into_iter()
        ));
        assert!(!declared(
            Platform::Linux,
            Declared::Record,
            "struct tm",
            ["wchar.h"].into_iter()
        ));
        assert_eq!(header(macos, Declared::Record, "struct tm"), Some("time.h"));
        assert_eq!(header(macos, Declared::Type, "cpu_set_t"), None);
        assert_eq!(
            Platform::of(Some(vlk_base::target::Format::MachO)),
            Platform::MacOs
        );
        assert_eq!(
            Platform::of(Some(vlk_base::target::Format::Elf)),
            Platform::Linux
        );
    }

    #[test]
    fn a_header_whose_types_differ_between_the_systems_is_not_portable() {
        for (name, header) in [
            ("execle", Some("unistd.h")),
            ("stat", Some("sys/stat.h")),
            // The offset is a `long` on one and a `long long` on the other.
            ("lseek", Some("unistd.h")),
            // The thread is an integer on one and a pointer on the other.
            ("pthread_self", None),
            ("pthread_key_create", None),
            ("fflagstostr", None),
        ] {
            for platform in [Platform::Linux, Platform::MacOs] {
                assert_eq!(portable_header(platform, name), header, "{name}");
            }
        }
    }

    #[test]
    fn a_name_an_included_header_declares_needs_no_other() {
        assert_eq!(
            needed(
                Platform::Linux,
                Declared::Type,
                "uint64_t",
                ["stdint.h"].into_iter()
            ),
            None
        );
        assert_eq!(
            needed(
                Platform::Linux,
                Declared::Type,
                "size_t",
                ["stdio.h"].into_iter()
            ),
            None
        );
        assert_eq!(
            needed(
                Platform::Linux,
                Declared::Type,
                "size_t",
                ["stdint.h"].into_iter()
            ),
            Some("stddef.h")
        );
        // <dirent.h> declares it only in later releases of macOS.
        assert_eq!(
            needed(
                Platform::MacOs,
                Declared::Type,
                "size_t",
                ["dirent.h"].into_iter()
            ),
            Some("stddef.h")
        );
        // <sys/types.h> declares it on Linux only.
        assert_eq!(
            needed(
                Platform::Linux,
                Declared::Type,
                "sigset_t",
                ["sys/types.h"].into_iter()
            ),
            Some("sys/select.h")
        );
        assert_eq!(
            needed(
                Platform::Linux,
                Declared::Type,
                "vlk_unknown",
                [].into_iter()
            ),
            None
        );
    }
}
