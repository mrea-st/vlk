//! Models of the C library functions, shared by concrete and symbolic
//! execution.

mod allocation;
mod arguments;
mod errors;
mod floats;
mod format;
mod integers;
mod locale;
pub(super) mod process;
mod scan;
pub(super) mod streams;
pub(super) mod strings;
mod wide;

use std::sync::LazyLock;

use rustc_hash::FxHashMap;

use super::domain::Domain;
use streams::{Operation, Text};
use vlk_base::target::Format;
use wide::Wide;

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
    Process,
    ParentProcess,
    Debugger,
    RemoteDebugger,
    Ptrace,
    GetTickCount,
    GetTickCount64,
    QueryPerformanceCounter,
    Dumpable,
    GetEnv,
    /// The environment of Windows, which holds nothing.
    NoVariable,
    LastError,
    SetLastError,
    SystemCall,
    MemoryProtect,
    Signal,
    SignalAction,
    SignalMask,
    Alarm,
    Exit,
    /// An end without the handlers and the output that `exit` takes care of.
    ExitAtOnce,
    /// Moves the end of the data segment.
    Break,
    /// The message of an error number.
    ErrorText,
    PrintError,
    Wide(Wide),
    /// What the C locale calls something; only its character set is known.
    LocaleText,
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
    /// `strlcpy` and `strlcat`, which take the size of the destination.
    Fit {
        append: bool,
    },
    /// The next part of a string between separators; `strsep` also gives the empty ones.
    Separate,
    Token {
        /// Whether the caller keeps the place where the next call goes on.
        kept: bool,
    },
    CopyEnd,
    Clear,
    Character,
    /// The address of a character or of the terminator.
    CharacterOrEnd,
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
    /// A double as text; `strtod` also tells where the text ends.
    Float {
        end: bool,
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
    ReallocateArray,
    Free,
    /// The functions of Windows that take the heap and flags first.
    HeapAllocate,
    HeapReallocate,
    HeapFree,
    ErrnoLocation,
    SetLocale,
    /// The table of a property or a case of each character.
    Characters(Characters),
    /// A function that returns one of its arguments.
    Given(usize),
    /// A function that returns one of its arguments, or for zero what the program set before.
    Chosen(usize),
    /// A function that always has the same result.
    Number(u64),
    /// `ngettext`, with the place of the first of its forms.
    Plural(usize),
    /// The set of no signal, or of all.
    Signals {
        all: bool,
    },
    SignalMember(Member),
    /// A function that fails with this result where the descriptor is no terminal.
    Terminal(u64),
    Abort,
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
    ThreadCreate,
    ThreadJoin,
    ThreadSelf,
    /// A function that succeeds where threads run one after another.
    Synchronize,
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

/// What a table of the characters holds.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Characters {
    Classes,
    Lower,
    Upper,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Member {
    Add,
    Delete,
    Test,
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
    ("pthread_create", Hook::ThreadCreate),
    ("pthread_join", Hook::ThreadJoin),
    ("pthread_self", Hook::ThreadSelf),
    ("pthread_detach", Hook::Synchronize),
    ("pthread_attr_init", Hook::Synchronize),
    ("pthread_attr_destroy", Hook::Synchronize),
    ("pthread_attr_setdetachstate", Hook::Synchronize),
    ("pthread_attr_setstacksize", Hook::Synchronize),
    ("pthread_mutex_init", Hook::Synchronize),
    ("pthread_mutex_destroy", Hook::Synchronize),
    ("pthread_mutex_lock", Hook::Synchronize),
    ("pthread_mutex_unlock", Hook::Synchronize),
    ("InitializeCriticalSection", Hook::Synchronize),
    ("InitializeCriticalSectionAndSpinCount", Hook::Number(1)),
    ("InitializeCriticalSectionEx", Hook::Number(1)),
    ("EnterCriticalSection", Hook::Synchronize),
    ("TryEnterCriticalSection", Hook::Number(1)),
    ("LeaveCriticalSection", Hook::Synchronize),
    ("DeleteCriticalSection", Hook::Synchronize),
    ("InitializeSRWLock", Hook::Synchronize),
    ("AcquireSRWLockExclusive", Hook::Synchronize),
    ("AcquireSRWLockShared", Hook::Synchronize),
    ("TryAcquireSRWLockExclusive", Hook::Number(1)),
    ("TryAcquireSRWLockShared", Hook::Number(1)),
    ("ReleaseSRWLockExclusive", Hook::Synchronize),
    ("ReleaseSRWLockShared", Hook::Synchronize),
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
    ("getpid", Hook::Process),
    ("getppid", Hook::ParentProcess),
    ("IsDebuggerPresent", Hook::Debugger),
    ("CheckRemoteDebuggerPresent", Hook::RemoteDebugger),
    ("ptrace", Hook::Ptrace),
    ("GetTickCount", Hook::GetTickCount),
    ("GetTickCount64", Hook::GetTickCount64),
    ("QueryPerformanceCounter", Hook::QueryPerformanceCounter),
    ("getenv", Hook::GetEnv),
    ("GetEnvironmentVariableA", Hook::NoVariable),
    ("GetEnvironmentVariableW", Hook::NoVariable),
    ("GetLastError", Hook::LastError),
    ("SetLastError", Hook::SetLastError),
    ("syscall", Hook::SystemCall),
    ("mprotect", Hook::MemoryProtect),
    ("signal", Hook::Signal),
    ("alarm", Hook::Alarm),
    ("sigaction", Hook::SignalAction),
    ("sigprocmask", Hook::SignalMask),
    ("pthread_sigmask", Hook::SignalMask),
    ("exit", Hook::Exit),
    ("_exit", Hook::ExitAtOnce),
    ("_Exit", Hook::ExitAtOnce),
    ("sbrk", Hook::Break),
    ("strerror", Hook::ErrorText),
    ("perror", Hook::PrintError),
    ("nl_langinfo", Hook::LocaleText),
    ("textdomain", Hook::Chosen(0)),
    ("bindtextdomain", Hook::Chosen(1)),
    ("bind_textdomain_codeset", Hook::Chosen(1)),
    ("wcslen", Hook::Wide(Wide::Length)),
    ("wcscpy", Hook::Wide(Wide::Copy)),
    ("wcscmp", Hook::Wide(Wide::Compare)),
    ("wcscoll", Hook::Wide(Wide::Compare)),
    ("wcschr", Hook::Wide(Wide::Character)),
    ("mbstowcs", Hook::Wide(Wide::FromBytes)),
    ("mbrtowc", Hook::Wide(Wide::Decode)),
    ("wcrtomb", Hook::Wide(Wide::Encode)),
    ("mbsinit", Hook::Wide(Wide::Initial)),
    ("btowc", Hook::Wide(Wide::Same)),
    ("wctob", Hook::Wide(Wide::Same)),
    ("wcwidth", Hook::Wide(Wide::Columns)),
    ("iswalpha", Hook::Class(LETTERS)),
    ("iswalnum", Hook::Class(LETTERS_AND_DIGITS)),
    ("iswdigit", Hook::Class(&[(b'0', b'9')])),
    ("iswupper", Hook::Class(&[(b'A', b'Z')])),
    ("iswlower", Hook::Class(&[(b'a', b'z')])),
    ("iswspace", Hook::Class(&[(b'\t', b'\r'), (b' ', b' ')])),
    ("iswprint", Hook::Class(&[(b' ', b'~')])),
    ("iswpunct", Hook::Class(PUNCTUATION)),
    ("towupper", Hook::Upper),
    ("towlower", Hook::Lower),
    ("strtoimax", integer(Width::LongLong, true)),
    ("strtoumax", integer(Width::LongLong, false)),
    ("setbuf", Hook::Io(Operation::Setbuf)),
    ("fopen", Hook::Io(Operation::Fopen)),
    ("fclose", Hook::Io(Operation::Fclose)),
    ("fflush", Hook::Io(Operation::Fflush)),
    ("setvbuf", Hook::Io(Operation::Setvbuf)),
    ("fileno", Hook::Io(Operation::Fileno)),
    ("feof", Hook::Io(Operation::Feof)),
    ("ferror", Hook::Io(Operation::Ferror)),
    ("fseek", Hook::Io(Operation::Fseek)),
    ("ftell", Hook::Io(Operation::Ftell)),
    ("fseeko", Hook::Io(Operation::Fseek)),
    ("ftello", Hook::Io(Operation::Ftell)),
    ("rewind", Hook::Io(Operation::Rewind)),
    ("lseek", Hook::Io(Operation::Lseek)),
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
    ("asprintf", print(Text::Allocated)),
    ("vasprintf", print_list(Text::Allocated)),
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
    ("atof", Hook::Float { end: false }),
    ("strtod", Hook::Float { end: true }),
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
    ("GetProcessHeap", Hook::Number(1)),
    ("HeapAlloc", Hook::HeapAllocate),
    ("HeapReAlloc", Hook::HeapReallocate),
    ("HeapFree", Hook::HeapFree),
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
    ("__asprintf_chk", print_checked(Text::Allocated, false)),
    ("__vasprintf_chk", print_checked(Text::Allocated, true)),
    ("strlcpy", Hook::Fit { append: false }),
    ("strlcat", Hook::Fit { append: true }),
    ("strsep", Hook::Separate),
    ("strtok", Hook::Token { kept: false }),
    ("strtok_r", Hook::Token { kept: true }),
    ("strchrnul", Hook::CharacterOrEnd),
    ("strcoll", Hook::Compare),
    ("mempcpy", Hook::CopyEnd),
    ("bzero", Hook::Clear),
    ("explicit_bzero", Hook::Clear),
    ("reallocarray", Hook::ReallocateArray),
    ("abort", Hook::Abort),
    ("__assert_fail", Hook::Abort),
    ("__ctype_b_loc", Hook::Characters(Characters::Classes)),
    ("__ctype_tolower_loc", Hook::Characters(Characters::Lower)),
    ("__ctype_toupper_loc", Hook::Characters(Characters::Upper)),
    ("__ctype_get_mb_cur_max", Hook::Number(1)),
    ("getpagesize", Hook::Number(0x1000)),
    ("gettext", Hook::Given(0)),
    ("dgettext", Hook::Given(1)),
    ("dcgettext", Hook::Given(1)),
    ("ngettext", Hook::Plural(0)),
    ("dngettext", Hook::Plural(1)),
    ("dcngettext", Hook::Plural(1)),
    ("sigemptyset", Hook::Signals { all: false }),
    ("sigfillset", Hook::Signals { all: true }),
    ("sigaddset", Hook::SignalMember(Member::Add)),
    ("sigdelset", Hook::SignalMember(Member::Delete)),
    ("sigismember", Hook::SignalMember(Member::Test)),
    ("isatty", Hook::Terminal(0)),
    ("tcgetattr", Hook::Terminal(u64::MAX)),
    ("tcsetattr", Hook::Terminal(u64::MAX)),
];

/// Functions whose fortified form takes the size of the destination after
/// the arguments that the model reads.
const CHECKED: &[&str] = &[
    "memcpy",
    "memmove",
    "memset",
    "strcpy",
    "stpcpy",
    "strncpy",
    "strcat",
    "strncat",
    "read",
    "mempcpy",
    "strlcpy",
    "strlcat",
    "explicit_bzero",
    "mbstowcs",
    "wcrtomb",
    "wcscpy",
];

/// Names that end in this where offsets in files have 64 bits, or where a stream is not locked
/// while it is used.
const VARIANTS: [(&str, &[&str]); 2] = [
    ("64", &["open", "fopen", "lseek", "fseeko", "ftello"]),
    (
        "_unlocked",
        &[
            "fwrite", "fread", "fputs", "fputc", "putc", "putchar", "fgets", "fgetc", "getc",
            "getchar", "fflush", "feof", "ferror", "fileno",
        ],
    ),
];

/// The model of the function that a symbol of a file of this format names.
pub(crate) fn find(format: Format, symbol: &str) -> Option<Hook> {
    let symbol = symbol.split('@').next().unwrap_or(symbol);
    // An underscore comes before every name of C there, and `_exit` is another than `exit`.
    let symbol = match format {
        Format::MachO => symbol.strip_prefix('_').unwrap_or(symbol),
        _ => symbol,
    };
    static NAMED: LazyLock<FxHashMap<&str, Hook>> =
        LazyLock::new(|| HOOKS.iter().copied().collect());
    let named = |name: &str| NAMED.get(name).copied();
    let versioned = |name: &str| {
        if let Some(name) = name.strip_prefix("__isoc23_") {
            return named(name).map(Hook::reading_binary);
        }
        ["__isoc99_", "__sysv_"]
            .iter()
            .find_map(|prefix| name.strip_prefix(prefix))
            .or_else(|| {
                VARIANTS.iter().find_map(|(suffix, names)| {
                    let name = name.strip_suffix(suffix)?;
                    names.contains(&name).then_some(name)
                })
            })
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
        floats::call,
        allocation::call,
        locale::call,
        errors::call,
        wide::call,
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
            ("fopen64", true),
            ("strlen64", false),
            ("fwrite_unlocked", true),
            ("__strlen", false),
            ("__mbstowcs_chk", true),
        ] {
            assert_eq!(find(Format::Elf, symbol).is_some(), known, "{symbol}");
        }
    }

    #[test]
    fn exit_does_not_ignore_registered_handlers_or_immediate_exit() {
        let mut image = Image::from_code(Isa::X86_64, 0, vec![0xc3]);
        assert!(!has_exit_handlers(&image));
        assert!(matches!(find(Format::Elf, "exit"), Some(Hook::Exit)));
        assert!(matches!(find(Format::MachO, "_exit"), Some(Hook::Exit)));
        for (format, name) in [
            (Format::Elf, "_exit"),
            (Format::Elf, "_Exit"),
            (Format::MachO, "__exit"),
        ] {
            assert!(
                matches!(find(format, name), Some(Hook::ExitAtOnce)),
                "{name}"
            );
        }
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
