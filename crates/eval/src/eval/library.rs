//! Models of the C library functions, shared by concrete and symbolic
//! execution.

mod allocation;
mod arguments;
mod format;
mod integers;
pub(super) mod process;
mod scan;
pub(super) mod streams;
pub(super) mod strings;

use super::domain::Domain;
use streams::{Operation, Text};

/// A modelled function, or several that behave alike.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Hook {
    Random,
    Seed,
    Time,
    ClockGettime,
    Gettimeofday,
    Sleep,
    MicroSleep,
    NanoSleep,
    ParentProcess,
    Debugger,
    RemoteDebugger,
    Ptrace,
    GetTickCount,
    GetTickCount64,
    QueryPerformanceCounter,
    Dumpable,
    GetEnv,
    SystemCall,
    MemoryProtect,
    Signal,
    Alarm,
    Exit,
    StackCheckFail,
    Copy,
    Move,
    Set,
    Length,
    LengthN,
    MemorySearch,
    MemoryCompare,
    StringCopy,
    StringCopyEnd,
    StringCopyN,
    Append,
    AppendN,
    Character,
    ReverseCharacter,
    FindByteReverse,
    FindAny,
    FindSubstring,
    /// The length of the prefix whose bytes all lie, or all do not lie, in a
    /// set.
    Span {
        within: bool,
    },
    Duplicate,
    DuplicateN,
    Integer {
        width: Width,
        signed: bool,
        /// Whether the function takes a base and returns where the text ends.
        end: bool,
        /// Whether it reads the prefix `0b`.
        binary: bool,
    },
    Absolute(Width),
    /// Whether a character lies in one of the ranges.
    Class(&'static [(u8, u8)]),
    Upper,
    Lower,
    Compare,
    CompareN,
    CompareCase,
    CompareCaseN,
    Allocate,
    AllocateZero,
    Reallocate,
    Free,
    ErrnoLocation,
    SetLocale,
    GetResourceLimit,
    SetResourceLimit,
    Socket,
    Connect,
    Bind,
    Listen,
    Accept,
    Send,
    Receive,
    Sort,
    BinarySearch,
    Io(Operation),
}

impl Hook {
    /// The function as C23 has it: a number may have the prefix `0b`.
    fn reading_binary(mut self) -> Self {
        if let Self::Integer { binary, .. } | Self::Io(Operation::Scan { binary, .. }) = &mut self {
            *binary = true;
        }
        self
    }
}

/// An integer type of C.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Width {
    Int,
    Long,
    LongLong,
}

const fn decimal(width: Width) -> Hook {
    Hook::Integer {
        width,
        signed: true,
        end: false,
        binary: false,
    }
}

const fn integer(width: Width, signed: bool) -> Hook {
    Hook::Integer {
        width,
        signed,
        end: true,
        binary: false,
    }
}

const fn print(to: Text) -> Hook {
    Hook::Io(Operation::Print {
        to,
        list: false,
        checked: false,
    })
}

const fn print_list(to: Text) -> Hook {
    Hook::Io(Operation::Print {
        to,
        list: true,
        checked: false,
    })
}

const fn print_checked(to: Text, list: bool) -> Hook {
    Hook::Io(Operation::Print {
        to,
        list,
        checked: true,
    })
}

const fn scan(from: Text, list: bool) -> Hook {
    Hook::Io(Operation::Scan {
        from,
        list,
        binary: false,
    })
}

const LETTERS: &[(u8, u8)] = &[(b'A', b'Z'), (b'a', b'z')];
const LETTERS_AND_DIGITS: &[(u8, u8)] = &[(b'0', b'9'), (b'A', b'Z'), (b'a', b'z')];
const PUNCTUATION: &[(u8, u8)] = &[(b'!', b'/'), (b':', b'@'), (b'[', b'`'), (b'{', b'~')];

/// The names without a prefix that a compiler or a header puts before them.
const HOOKS: &[(&str, Hook)] = &[
    ("socket", Hook::Socket),
    ("connect", Hook::Connect),
    ("bind", Hook::Bind),
    ("listen", Hook::Listen),
    ("accept", Hook::Accept),
    ("send", Hook::Send),
    ("recv", Hook::Receive),
    ("qsort", Hook::Sort),
    ("bsearch", Hook::BinarySearch),
    ("sleep", Hook::Sleep),
    ("usleep", Hook::MicroSleep),
    ("nanosleep", Hook::NanoSleep),
    ("getrlimit", Hook::GetResourceLimit),
    ("setrlimit", Hook::SetResourceLimit),
    ("setlocale", Hook::SetLocale),
    ("errno", Hook::ErrnoLocation),
    ("prctl", Hook::Dumpable),
    ("open", Hook::Io(Operation::Open)),
    ("close", Hook::Io(Operation::Close)),
    ("rand", Hook::Random),
    ("srand", Hook::Seed),
    ("time", Hook::Time),
    ("clock_gettime", Hook::ClockGettime),
    ("gettimeofday", Hook::Gettimeofday),
    ("getppid", Hook::ParentProcess),
    ("IsDebuggerPresent", Hook::Debugger),
    ("CheckRemoteDebuggerPresent", Hook::RemoteDebugger),
    ("ptrace", Hook::Ptrace),
    ("GetTickCount", Hook::GetTickCount),
    ("GetTickCount64", Hook::GetTickCount64),
    ("QueryPerformanceCounter", Hook::QueryPerformanceCounter),
    ("getenv", Hook::GetEnv),
    ("syscall", Hook::SystemCall),
    ("mprotect", Hook::MemoryProtect),
    ("signal", Hook::Signal),
    ("alarm", Hook::Alarm),
    ("exit", Hook::Exit),
    ("setbuf", Hook::Io(Operation::Setbuf)),
    ("fopen", Hook::Io(Operation::Fopen)),
    ("fclose", Hook::Io(Operation::Fclose)),
    ("fflush", Hook::Io(Operation::Fflush)),
    ("setvbuf", Hook::Io(Operation::Setvbuf)),
    ("fileno", Hook::Io(Operation::Fileno)),
    ("feof", Hook::Io(Operation::Feof)),
    ("ferror", Hook::Io(Operation::Ferror)),
    ("__stack_chk_fail", Hook::StackCheckFail),
    ("__stack_chk_fail_local", Hook::StackCheckFail),
    ("printf", print(Text::Standard)),
    ("fprintf", print(Text::Stream)),
    ("sprintf", print(Text::Buffer)),
    ("snprintf", print(Text::Bounded)),
    ("puts", Hook::Io(Operation::Puts)),
    ("putchar", Hook::Io(Operation::Putchar)),
    ("fputs", Hook::Io(Operation::Fputs)),
    ("fwrite", Hook::Io(Operation::Fwrite)),
    ("write", Hook::Io(Operation::Write)),
    ("read", Hook::Io(Operation::Read)),
    ("fread", Hook::Io(Operation::Fread)),
    ("fgets", Hook::Io(Operation::Fgets)),
    ("gets", Hook::Io(Operation::Gets)),
    ("getchar", Hook::Io(Operation::Getchar)),
    ("scanf", scan(Text::Standard, false)),
    ("fscanf", scan(Text::Stream, false)),
    ("sscanf", scan(Text::Buffer, false)),
    ("vprintf", print_list(Text::Standard)),
    ("vfprintf", print_list(Text::Stream)),
    ("vsprintf", print_list(Text::Buffer)),
    ("vsnprintf", print_list(Text::Bounded)),
    ("vscanf", scan(Text::Standard, true)),
    ("vfscanf", scan(Text::Stream, true)),
    ("vsscanf", scan(Text::Buffer, true)),
    ("memcpy", Hook::Copy),
    ("memmove", Hook::Move),
    ("memset", Hook::Set),
    ("strlen", Hook::Length),
    ("strnlen", Hook::LengthN),
    ("memchr", Hook::MemorySearch),
    ("memcmp", Hook::MemoryCompare),
    ("bcmp", Hook::MemoryCompare),
    ("strncpy", Hook::StringCopyN),
    ("strchr", Hook::Character),
    ("strcspn", Hook::Span { within: false }),
    ("strrchr", Hook::ReverseCharacter),
    ("memrchr", Hook::FindByteReverse),
    ("strstr", Hook::FindSubstring),
    ("strdup", Hook::Duplicate),
    ("strndup", Hook::DuplicateN),
    ("atoi", decimal(Width::Long)),
    ("atol", decimal(Width::Long)),
    ("strtol", integer(Width::Long, true)),
    ("strtoll", integer(Width::LongLong, true)),
    ("strtoul", integer(Width::Long, false)),
    ("strtoull", integer(Width::LongLong, false)),
    ("toupper", Hook::Upper),
    ("tolower", Hook::Lower),
    ("strcmp", Hook::Compare),
    ("strncmp", Hook::CompareN),
    ("strcasecmp", Hook::CompareCase),
    ("strncasecmp", Hook::CompareCaseN),
    ("strcpy", Hook::StringCopy),
    ("malloc", Hook::Allocate),
    ("calloc", Hook::AllocateZero),
    ("realloc", Hook::Reallocate),
    ("free", Hook::Free),
    ("__error", Hook::ErrnoLocation),
    ("__errno_location", Hook::ErrnoLocation),
    ("getline", Hook::Io(Operation::Getline)),
    ("fputc", Hook::Io(Operation::Fputc)),
    ("putc", Hook::Io(Operation::Fputc)),
    ("_IO_putc", Hook::Io(Operation::Fputc)),
    ("fgetc", Hook::Io(Operation::Fgetc)),
    ("getc", Hook::Io(Operation::Fgetc)),
    ("_IO_getc", Hook::Io(Operation::Fgetc)),
    ("strcat", Hook::Append),
    ("strncat", Hook::AppendN),
    ("stpcpy", Hook::StringCopyEnd),
    ("strspn", Hook::Span { within: true }),
    ("strpbrk", Hook::FindAny),
    ("atoll", decimal(Width::LongLong)),
    ("abs", Hook::Absolute(Width::Int)),
    ("labs", Hook::Absolute(Width::Long)),
    ("llabs", Hook::Absolute(Width::LongLong)),
    ("isalpha", Hook::Class(LETTERS)),
    ("isalnum", Hook::Class(LETTERS_AND_DIGITS)),
    ("isdigit", Hook::Class(&[(b'0', b'9')])),
    (
        "isxdigit",
        Hook::Class(&[(b'0', b'9'), (b'A', b'F'), (b'a', b'f')]),
    ),
    ("isupper", Hook::Class(&[(b'A', b'Z')])),
    ("islower", Hook::Class(&[(b'a', b'z')])),
    ("isspace", Hook::Class(&[(b'\t', b'\r'), (b' ', b' ')])),
    ("isblank", Hook::Class(&[(b'\t', b'\t'), (b' ', b' ')])),
    ("iscntrl", Hook::Class(&[(0, 0x1f), (0x7f, 0x7f)])),
    ("isprint", Hook::Class(&[(b' ', b'~')])),
    ("isgraph", Hook::Class(&[(b'!', b'~')])),
    ("ispunct", Hook::Class(PUNCTUATION)),
    ("__printf_chk", print_checked(Text::Standard, false)),
    ("__vprintf_chk", print_checked(Text::Standard, true)),
    ("__fprintf_chk", print_checked(Text::Stream, false)),
    ("__vfprintf_chk", print_checked(Text::Stream, true)),
    ("__sprintf_chk", print_checked(Text::Buffer, false)),
    ("__vsprintf_chk", print_checked(Text::Buffer, true)),
    ("__snprintf_chk", print_checked(Text::Bounded, false)),
    ("__vsnprintf_chk", print_checked(Text::Bounded, true)),
];

/// Functions whose fortified form takes the size of the destination after
/// the arguments that the model reads.
const CHECKED: &[&str] = &[
    "memcpy", "memmove", "memset", "strcpy", "stpcpy", "strncpy", "strcat", "strncat", "read",
];

/// The model of the function that a symbol names.
pub(crate) fn find(symbol: &str) -> Option<Hook> {
    let symbol = symbol.split('@').next().unwrap_or(symbol);
    if symbol == "_exit" {
        return None;
    }
    let named = |name: &str| {
        HOOKS
            .iter()
            .find(|(candidate, _)| *candidate == name)
            .map(|(_, hook)| *hook)
    };
    let versioned = |name: &str| {
        if let Some(name) = name.strip_prefix("__isoc23_") {
            return named(name).map(Hook::reading_binary);
        }
        ["__isoc99_", "__sysv_"]
            .iter()
            .find_map(|prefix| name.strip_prefix(prefix))
            .or_else(|| {
                let name = name.strip_prefix("__")?.strip_suffix("_chk")?;
                CHECKED.contains(&name).then_some(name)
            })
            .and_then(named)
    };
    [Some(symbol), symbol.strip_prefix('_')]
        .into_iter()
        .flatten()
        .find_map(|name| named(name).or_else(|| versioned(name)))
}

pub(crate) fn has_exit_handlers(image: &vlk_loader::loader::Image) -> bool {
    let registration = |name: &str| {
        let name = name
            .split('@')
            .next()
            .unwrap_or(name)
            .trim_start_matches('_');
        matches!(
            name,
            "atexit" | "cxa_atexit" | "cxa_thread_atexit_impl" | "on_exit"
        )
    };
    image.imports.values().any(|name| registration(name))
        || image.functions.values().any(|function| {
            function.name.as_deref().is_some_and(registration)
                || function.aliases.iter().any(|name| registration(name))
        })
}

/// The result of the function, or `None` where its model belongs to the
/// engine.
pub(super) fn call<D: Domain>(domain: &mut D, hook: Hook) -> Result<Option<D::Value>, D::Error> {
    if let Hook::Io(operation) = hook {
        return streams::call(domain, operation).map(Some);
    }
    for model in [
        strings::call,
        integers::call,
        allocation::call,
        process::call,
    ] {
        if let Some(result) = model(domain, hook)? {
            return Ok(Some(result));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_loader::loader::Image;

    #[test]
    fn symbols_name_functions_under_their_prefixes_and_versions() {
        for (symbol, known) in [
            ("_strlen", true),
            ("strlen@GLIBC_2.2.5", true),
            ("__isoc23_strtol", true),
            ("___stack_chk_fail", true),
            ("___error", true),
            ("__memcpy_chk", true),
            ("___memcpy_chk", true),
            ("__strlen_chk", false),
            ("__strlen", false),
            ("_exit", false),
        ] {
            assert_eq!(find(symbol).is_some(), known, "{symbol}");
        }
    }

    #[test]
    fn exit_does_not_ignore_registered_handlers_or_immediate_exit() {
        let mut image = Image::from_code(Isa::X86_64, 0, vec![0xc3]);
        assert!(!has_exit_handlers(&image));
        assert!(matches!(find("exit"), Some(Hook::Exit)));
        assert!(find("_exit").is_none());
        for name in [
            "atexit",
            "__cxa_atexit@GLIBC_2.2.5",
            "__cxa_thread_atexit_impl",
            "on_exit",
        ] {
            image.imports.insert(0, name.to_owned());
            assert!(has_exit_handlers(&image), "{name}");
        }
    }
}
