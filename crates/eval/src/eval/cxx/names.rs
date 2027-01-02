//! Which model a C++ function has, by the class, the name and the parameter
//! types it is declared with: the inline namespace belongs to the library.

use super::streams::{self, Input, Operation as StreamOperation, Setting, Status};
use super::strings::{Characters, Operation as StringOperation, Search};
use super::{Call, Guard, Layout, LocaleCall};
use std::borrow::Cow;

/// The model of the function that a symbol or its demangled form names.
pub(super) fn find(symbol: &str) -> Option<Call> {
    let symbol = symbol.split('@').next().unwrap_or(symbol);
    match symbol.trim_start_matches('_') {
        "cxa_guard_acquire" => return Some(Call::Guard(Guard::Acquire)),
        "cxa_guard_release" => return Some(Call::Guard(Guard::Release)),
        "cxa_guard_abort" => return Some(Call::Guard(Guard::Abort)),
        "cxa_atexit" => return Some(Call::Ignore),
        _ => {}
    }
    let mangled = symbol.starts_with("_Z") || symbol.starts_with("__Z");
    if !mangled && !symbol.contains("std::") {
        return None;
    }
    let (text, layout) = normalized(&demangled(symbol));
    Function::parse(&text)
        .and_then(|function| function.call(layout))
        .or_else(|| mangled.then_some(Call::Unsupported))
}

/// Whether a demangled name may be of a stream or a locale: one of their classes is in it.
pub(super) fn of_streams(name: &str) -> bool {
    ["stream", "ios", "locale", "ctype"]
        .iter()
        .any(|class| name.contains(class))
}

/// The demangled form of a symbol.
fn demangled(symbol: &str) -> String {
    if symbol.starts_with("_Z") || symbol.starts_with("__Z") {
        vlk_loader::loader::demangle_name(&without_tags(symbol))
    } else {
        symbol.to_owned()
    }
}

fn without_tags(symbol: &str) -> String {
    let mut output = String::new();
    let mut position = 0;
    let bytes = symbol.as_bytes();
    while position < bytes.len() {
        if bytes[position] == b'B' {
            let mut end = position + 1;
            while bytes.get(end).is_some_and(u8::is_ascii_digit) {
                end += 1;
            }
            if end > position + 1
                && let Ok(length) = symbol[position + 1..end].parse::<usize>()
                && let Some(next) = end
                    .checked_add(length)
                    .filter(|next| *next <= bytes.len() && symbol.is_char_boundary(*next))
            {
                position = next;
                continue;
            }
        }
        let Some(character) = symbol[position..].chars().next() else {
            break;
        };
        output.push(character);
        position += character.len_utf8();
    }
    output
}

/// The standard stream that a data symbol names.
pub(super) fn stream(symbol: &str) -> Option<(streams::Standard, Layout)> {
    let symbol = symbol.split('@').next().unwrap_or(symbol);
    if !["cin", "cout", "cerr", "clog"]
        .iter()
        .any(|name| symbol.contains(name))
    {
        return None;
    }
    let (text, layout) = normalized(&demangled(symbol));
    let standard = match text.as_str() {
        "std::cin" => streams::Standard::Input,
        "std::cout" => streams::Standard::Output,
        "std::cerr" => streams::Standard::Error,
        "std::clog" => streams::Standard::Log,
        _ => return None,
    };
    Some((standard, layout))
}

/// The storage that every empty string without characters of its own shares
/// in the old GNU layout: its length, capacity and count of owners are zero.
pub(super) fn is_empty_string(symbol: &str) -> bool {
    symbol == "_ZNSs4_Rep20_S_empty_rep_storageE"
}

/// Whether a data symbol names the identity of the `ctype<char>` facet.
pub(super) fn is_ctype_id(symbol: &str) -> bool {
    symbol.contains("ctype") && normalized(&demangled(symbol)).0 == "std::ctype<char>::id"
}

/// The text without ABI tags and inline namespaces and with the short names
/// of the classes of `char`, and the library its namespace belongs to.
fn normalized(text: &str) -> (String, Layout) {
    let mut output = String::new();
    let mut layout = Layout::GnuCow;
    let mut rest = text;
    while let Some(character) = rest.chars().next() {
        if let Some(tag) = rest.strip_prefix("[abi:")
            && let Some((_, after)) = tag.split_once(']')
        {
            rest = after;
            continue;
        }
        if let Some(after) = rest.strip_prefix("std::") {
            output.push_str("std::");
            rest = after;
            if let Some((space, after)) = after.split_once("::")
                && space.starts_with("__")
                && space != "__detail"
                && space
                    .bytes()
                    .all(|byte| byte == b'_' || byte.is_ascii_alphanumeric())
            {
                layout = if space == "__cxx11" {
                    Layout::Gnu
                } else {
                    Layout::Llvm
                };
                rest = after;
            }
            continue;
        }
        if !rest.starts_with(" >") {
            output.push(character);
        }
        rest = &rest[character.len_utf8()..];
    }
    for (long, short) in [
        (
            "basic_string<char, std::char_traits<char>, std::allocator<char>>",
            "string",
        ),
        ("basic_ostream<char, std::char_traits<char>>", "ostream"),
        ("basic_istream<char, std::char_traits<char>>", "istream"),
        ("basic_ios<char, std::char_traits<char>>", "ios"),
    ] {
        output = output.replace(long, short);
    }
    (output, layout)
}

/// A function of the standard library: names stand without `std::`.
#[derive(Debug, PartialEq, Eq)]
struct Function<'text> {
    class: &'text str,
    name: Cow<'text, str>,
    parameters: Vec<String>,
}

const OPERATORS: &[&str] = &["<<", ">>", "==", "+=", "[]", "=", "!"];

impl<'text> Function<'text> {
    fn parse(text: &'text str) -> Option<Self> {
        let text = text.strip_suffix(" const").unwrap_or(text);
        let open = opening(text, b'(', b')')?;
        let parameters = list(&text[open + 1..text.len() - 1])
            .into_iter()
            .map(|parameter| parameter.replace("std::", ""))
            .collect();
        let head = &text[..open];
        let (scope, name) = match head.find("operator") {
            Some(at) if head[..at].is_empty() || head[..at].ends_with([':', ' ']) => {
                let symbol = &head[at + "operator".len()..];
                let name = if symbol.starts_with(' ') {
                    Cow::Borrowed(&head[at..])
                } else {
                    let symbol = OPERATORS
                        .iter()
                        .find(|operator| symbol.starts_with(**operator))?;
                    Cow::Owned(format!("operator{symbol}"))
                };
                (&head[..at], name)
            }
            _ => {
                let (head, arguments) = match opening(head, b'<', b'>') {
                    Some(open) => (&head[..open], Some(&head[open..])),
                    None => (head, None),
                };
                let start = head
                    .rfind("::")
                    .map(|at| at + 2)
                    .or_else(|| head.rfind(' ').map(|at| at + 1))
                    .unwrap_or(0);
                let name = &head[start..];
                // The argument of LLVM's constructor from a pointer, which only enables it.
                let types = arguments.is_some_and(|arguments| arguments != "<0>");
                if types && matches!(name, "string" | "basic_string") {
                    return None;
                }
                (&head[..start], Cow::Borrowed(name))
            }
        };
        let scope = &scope[last_space(scope)..];
        let class = match scope.strip_prefix("std::") {
            Some(class) => class.strip_suffix("::").unwrap_or(class),
            None if scope.is_empty()
                && matches!(
                    &*name,
                    "operator new" | "operator new[]" | "operator delete" | "operator delete[]"
                ) =>
            {
                ""
            }
            None => return None,
        };
        Some(Self {
            class,
            name,
            parameters,
        })
    }

    fn call(&self, layout: Layout) -> Option<Call> {
        let parameters: Vec<&str> = self.parameters.iter().map(String::as_str).collect();
        let name = &*self.name;
        Some(match self.class {
            "" => return free_function(name, &parameters, layout),
            "string" => {
                let parameters = match parameters.as_slice() {
                    [rest @ .., "allocator<char> const&"] => rest,
                    all => all,
                };
                if matches!(name, "~string" | "~basic_string" | "_M_dispose") {
                    return Some(Call::Ignore);
                }
                Call::String(layout, string_operation(name, parameters)?)
            }
            "string::_Alloc_hider" if parameters.first() == Some(&"char*") => {
                Call::String(layout, StringOperation::SetPointer)
            }
            "string::_Rep" => match name {
                "_S_create" => Call::String(layout, StringOperation::CreateShared),
                "_M_refdata" => Call::String(layout, StringOperation::SharedData),
                "_M_set_length_and_sharable" => {
                    Call::String(layout, StringOperation::SetSharedLength)
                }
                "_M_destroy" | "_M_dispose" => Call::Ignore,
                _ => return None,
            },
            "allocator<char>" if matches!(name, "allocator" | "~allocator") => Call::Ignore,
            "ios_base::Init" => Call::Ignore,
            "ostream" => Call::Stream(output(name, &parameters)?),
            "istream" => Call::Stream(input(name, &parameters)?),
            "ios" | "ios_base" => match (name, parameters.as_slice()) {
                ("getloc", []) => Call::Locale(LocaleCall::Get),
                ("good", []) => Call::Stream(StreamOperation::Status(Status::Good)),
                ("eof", []) => Call::Stream(StreamOperation::Status(Status::Eof)),
                ("fail" | "operator!", []) => Call::Stream(StreamOperation::Status(Status::Fail)),
                ("bad", []) => Call::Stream(StreamOperation::Status(Status::Bad)),
                ("operator bool", []) => Call::Stream(StreamOperation::Status(Status::Usable)),
                ("rdstate", []) => Call::Stream(StreamOperation::Status(Status::All)),
                ("clear", [_]) => Call::Stream(StreamOperation::SetState { layout, add: false }),
                ("setstate", [_]) => Call::Stream(StreamOperation::SetState { layout, add: true }),
                ("fill", []) => Call::Stream(StreamOperation::Fill { layout, set: false }),
                ("fill", ["char"]) => Call::Stream(StreamOperation::Fill { layout, set: true }),
                ("widen", ["char"]) => Call::Locale(LocaleCall::Widen),
                _ => return None,
            },
            "locale" => match name {
                "use_facet" => Call::Locale(LocaleCall::Facet),
                "~locale" => Call::Locale(LocaleCall::Release),
                _ => return None,
            },
            "ctype<char>" => match (name, parameters.as_slice()) {
                ("do_widen", ["char"]) => Call::Locale(LocaleCall::Widen),
                ("do_narrow", ["char", "char"]) => Call::Locale(LocaleCall::Narrow),
                _ => return None,
            },
            _ => return None,
        })
    }
}

/// Where the bracket opens that the text ends with.
fn opening(text: &str, open: u8, close: u8) -> Option<usize> {
    if text.as_bytes().last() != Some(&close) {
        return None;
    }
    let mut depth = 0;
    text.bytes().rposition(|byte| {
        depth += i32::from(byte == close) - i32::from(byte == open);
        depth == 0
    })
}

fn depth_change(byte: u8) -> i32 {
    match byte {
        b'<' | b'(' | b'[' => 1,
        b'>' | b')' | b']' => -1,
        _ => 0,
    }
}

/// The parts between the commas outside brackets.
fn list(text: &str) -> Vec<&str> {
    let mut depth = 0;
    let parts = text.split(|character: char| {
        depth += u8::try_from(character).map_or(0, depth_change);
        character == ',' && depth == 0
    });
    parts
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .collect()
}

/// Where the text after the last space outside brackets begins.
fn last_space(text: &str) -> usize {
    let mut depth = 0;
    let mut start = 0;
    for (index, byte) in text.bytes().enumerate() {
        depth += depth_change(byte);
        if byte == b' ' && depth == 0 {
            start = index + 1;
        }
    }
    start
}

fn free_function(name: &str, parameters: &[&str], layout: Layout) -> Option<Call> {
    use StreamOperation as Stream;
    let operation = match (name, parameters) {
        ("operator new" | "operator new[]", ["unsigned long"]) => return Some(Call::Allocate),
        ("operator delete" | "operator delete[]", _) | ("ios_base_library_init", []) => {
            return Some(Call::Ignore);
        }
        ("operator==", ["string const&", pattern]) => {
            let pattern = characters(&[pattern])?;
            return Some(Call::String(layout, StringOperation::Equal(pattern)));
        }
        ("operator<<", ["ostream&", "string const&"]) => Stream::String(layout),
        ("operator<<", ["ostream&", manipulator]) | ("operator>>", ["istream&", manipulator])
            if let Some(setting) = setting(manipulator) =>
        {
            Stream::Set(setting)
        }
        ("operator<<", ["ostream&", text]) if is_text(text, " const*") => Stream::Text,
        ("operator<<", ["ostream&", character]) if is_text(character, "") => Stream::Character,
        ("__ostream_insert", ["ostream&", "char const*", "long"])
        | ("__put_character_sequence", ["ostream&", "char const*", "unsigned long"]) => {
            Stream::Insert
        }
        ("endl", ["ostream&"]) => Stream::Endl,
        ("flush", ["ostream&"]) => Stream::Flush,
        ("operator>>", ["istream&", "string&"]) => Stream::Read(layout, Input::Word),
        ("getline", ["istream&", "string&"]) => Stream::Read(layout, Input::Line),
        ("getline", ["istream&", "string&", "char"]) => Stream::Read(layout, Input::Delimited),
        ("operator>>", ["istream&", character]) if is_text(character, "&") => Stream::ReadCharacter,
        ("operator>>", ["istream&", text]) if is_text(text, "*") => Stream::ReadText(false),
        ("__istream_extract", ["istream&", "char*", "long"])
        | ("__input_c_string", ["istream&", "char*", "unsigned long"]) => Stream::ReadText(true),
        (_, ["ios_base&"]) => {
            let (set, clear) = streams::format_change(name)?;
            Stream::Format { layout, set, clear }
        }
        _ => return None,
    };
    Some(Call::Stream(operation))
}

/// What the types of the GNU library's manipulators with an argument set.
fn setting(parameter: &str) -> Option<Setting> {
    Some(match parameter {
        "_Setw" => Setting::Width,
        "_Setfill<char>" => Setting::Fill,
        "_Setbase" => Setting::Base,
        "_Setiosflags" => Setting::Flags,
        "_Resetiosflags" => Setting::ClearedFlags,
        _ => return None,
    })
}

/// Whether the type is one of the three character types and then `suffix`.
fn is_text(parameter: &str, suffix: &str) -> bool {
    parameter
        .strip_suffix(suffix)
        .is_some_and(|character| matches!(character, "char" | "signed char" | "unsigned char"))
}

/// Whether an integer type is signed, and its size in bits where pointers
/// have 64.
fn integer(parameter: &str) -> Option<(bool, u8)> {
    Some(match parameter {
        "bool" => (false, 8),
        "short" => (true, 16),
        "unsigned short" => (false, 16),
        "int" => (true, 32),
        "unsigned int" => (false, 32),
        "long" | "long long" => (true, 64),
        "unsigned long" | "unsigned long long" => (false, 64),
        _ => return None,
    })
}

fn output(name: &str, parameters: &[&str]) -> Option<StreamOperation> {
    Some(match (name, parameters) {
        (
            "operator<<",
            ["ostream& (*)(ostream&)" | "ios_base& (*)(ios_base&)" | "ios& (*)(ios&)"],
        ) => StreamOperation::Manipulator,
        ("operator<<" | "_M_insert", ["bool"]) => StreamOperation::Truth,
        ("operator<<" | "_M_insert", [number]) => {
            let (signed, bits) = integer(number)?;
            StreamOperation::Integer { signed, bits }
        }
        ("put", ["char"]) => StreamOperation::Put,
        ("write", ["char const*", "long"]) => StreamOperation::Write,
        ("flush", []) => StreamOperation::Flush,
        _ => return None,
    })
}

fn input(name: &str, parameters: &[&str]) -> Option<StreamOperation> {
    Some(match (name, parameters) {
        ("operator>>", [text]) if is_text(text, "*") => StreamOperation::ReadText(false),
        ("operator>>" | "_M_extract", [number]) => {
            let (signed, bits) =
                integer(number.strip_suffix('&')?).filter(|_| *number != "bool&")?;
            StreamOperation::ReadInteger { signed, bits }
        }
        ("get", []) => StreamOperation::Get,
        ("get", ["char&"]) => StreamOperation::ReadRaw,
        _ => return None,
    })
}

/// How parameters give characters.
fn characters(parameters: &[&str]) -> Option<Characters> {
    Some(match parameters {
        ["char const*"] => Characters::Text,
        ["char const*", "unsigned long"] => Characters::Counted,
        ["string const&"] => Characters::String,
        ["string const&", "unsigned long"] => Characters::Tail,
        ["string const&", "unsigned long", "unsigned long"] => Characters::Part,
        ["unsigned long", "char"] => Characters::Repeated,
        ["char"] => Characters::One,
        _ => return None,
    })
}

fn string_operation(name: &str, parameters: &[&str]) -> Option<StringOperation> {
    use StringOperation as Operation;
    Some(match (name, parameters) {
        ("string" | "basic_string", []) => Operation::Construct(None),
        ("string" | "basic_string", ["string&&"]) => Operation::ConstructMove,
        ("string" | "basic_string" | "__init" | "__init_copy_ctor_external", _) => {
            Operation::Construct(Some(characters(parameters)?))
        }
        ("size" | "length", []) => Operation::Size,
        ("empty", []) => Operation::Empty,
        ("capacity", []) => Operation::Capacity,
        ("data" | "c_str" | "begin", []) => Operation::Data,
        ("end", []) => Operation::End,
        ("operator[]", ["unsigned long"]) => Operation::Index,
        ("at", ["unsigned long"]) => Operation::At,
        ("front", []) => Operation::Front,
        ("back", []) => Operation::Back,
        ("substr", ["unsigned long", "unsigned long"]) => Operation::Substring,
        ("clear", []) => Operation::Clear,
        ("reserve" | "shrink_to_fit", []) => Operation::Keep,
        ("reserve", ["unsigned long"]) => Operation::Reserve,
        ("resize", ["unsigned long"]) => Operation::Resize(false),
        ("resize", ["unsigned long", "char"]) => Operation::Resize(true),
        ("push_back", ["char"]) => Operation::Append(Characters::One),
        ("pop_back", []) => Operation::PopBack,
        ("erase", ["unsigned long", "unsigned long"])
        | ("_M_erase", ["unsigned long", "unsigned long"]) => Operation::Erase,
        ("operator=" | "assign", ["string&&"]) => Operation::AssignMove,
        ("operator=" | "assign" | "_M_assign", _) => Operation::Assign(characters(parameters)?),
        ("append" | "operator+=" | "_M_append", _) => Operation::Append(characters(parameters)?),
        ("insert", ["unsigned long", rest @ ..]) => Operation::Insert(characters(rest)?),
        ("replace" | "_M_replace", ["unsigned long", "unsigned long", rest @ ..]) => {
            Operation::Replace(characters(rest)?)
        }
        ("_M_replace_aux", ["unsigned long", "unsigned long", "unsigned long", "char"]) => {
            Operation::Replace(Characters::Repeated)
        }
        (
            "_M_mutate",
            [
                "unsigned long",
                "unsigned long",
                "char const*",
                "unsigned long",
            ],
        ) => Operation::Mutate,
        ("_M_mutate", ["unsigned long", "unsigned long", "unsigned long"]) => Operation::OpenGap,
        ("compare", ["unsigned long", "unsigned long", rest @ ..]) => Operation::Compare {
            part: true,
            with: characters(rest)?,
        },
        ("compare", _) => Operation::Compare {
            part: false,
            with: characters(parameters)?,
        },
        (
            "find" | "rfind" | "find_first_of" | "find_last_of" | "find_first_not_of"
            | "find_last_not_of",
            [pattern, "unsigned long", count @ ..],
        ) => {
            let search = match name {
                "find" => Search::First,
                "rfind" => Search::Last,
                _ => Search::Set {
                    within: !name.contains("_not_"),
                    last: name.starts_with("find_last"),
                },
            };
            Operation::Find(search, characters(&[&[*pattern], count].concat())?)
        }
        ("_M_create", _) => Operation::Create,
        ("_M_local_data", []) => Operation::LocalData,
        ("_M_data", []) => Operation::StoredPointer,
        ("_M_data", ["char*"]) => Operation::SetPointer,
        ("_M_set_length", ["unsigned long"]) => Operation::SetLength,
        ("_M_capacity", ["unsigned long"]) => Operation::SetCapacity,
        ("_S_copy_chars", ["char*", "char const*" | "char*", "char const*" | "char*"]) => {
            Operation::CopyCharacters
        }
        ("_M_leak_hard", []) => Operation::Leak,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_is_found_under_every_spelling_of_its_library() {
        let text = Characters::Text;
        for (symbol, call) in [
            (
                "_ZNSolsEi@GLIBCXX_3.4",
                Call::Stream(StreamOperation::Integer {
                    signed: true,
                    bits: 32,
                }),
            ),
            (
                "_ZNSo9_M_insertIbEERSoT_",
                Call::Stream(StreamOperation::Truth),
            ),
            (
                "_ZNSolsEPFRSoS_E",
                Call::Stream(StreamOperation::Manipulator),
            ),
            (
                "_ZNSolsEPFRSt8ios_baseS0_E",
                Call::Stream(StreamOperation::Manipulator),
            ),
            (
                "__ZNSt3__1lsB8ne190107INS_11char_traitsIcEEEERNS_13basic_ostreamIcT_EES6_PKc",
                Call::Stream(StreamOperation::Text),
            ),
            (
                "_ZStlsISt11char_traitsIcEERSt13basic_ostreamIcT_ES5_PKc",
                Call::Stream(StreamOperation::Text),
            ),
            (
                "_ZNSt6__ndk112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_mmRKS4_",
                Call::String(
                    Layout::Llvm,
                    StringOperation::Construct(Some(Characters::Part)),
                ),
            ),
            (
                "__ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1B9nqe230104ILi0EEEPKcRKS4_",
                Call::String(Layout::Llvm, StringOperation::Construct(Some(text))),
            ),
            (
                "_ZNSs9_M_mutateEmmm",
                Call::String(Layout::GnuCow, StringOperation::OpenGap),
            ),
            (
                "_ZStlsIcSt11char_traitsIcEERSt13basic_ostreamIT_T0_ES6_St5_Setw",
                Call::Stream(StreamOperation::Set(Setting::Width)),
            ),
            (
                "_ZStrsIcSt11char_traitsIcEERSt13basic_istreamIT_T0_ES6_St5_Setw",
                Call::Stream(StreamOperation::Set(Setting::Width)),
            ),
            (
                "_ZStlsIcSt11char_traitsIcEERSt13basic_ostreamIT_T0_ES6_St8_SetfillIS3_E",
                Call::Stream(StreamOperation::Set(Setting::Fill)),
            ),
            (
                "_ZStlsIcSt11char_traitsIcEERSt13basic_ostreamIT_T0_ES6_St14_Resetiosflags",
                Call::Stream(StreamOperation::Set(Setting::ClearedFlags)),
            ),
            (
                "_ZNSs6appendEPKc",
                Call::String(Layout::GnuCow, StringOperation::Append(text)),
            ),
            (
                "_ZNKSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE5rfindEPKcmm",
                Call::String(
                    Layout::Gnu,
                    StringOperation::Find(Search::Last, Characters::Counted),
                ),
            ),
            (
                "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC2EPKcRKS3_",
                Call::String(Layout::Gnu, StringOperation::Construct(Some(text))),
            ),
            (
                "_ZNSt3__1rsIcNS_11char_traitsIcEEEERNS_13basic_istreamIT_T0_EES7_RS4_",
                Call::Stream(StreamOperation::ReadCharacter),
            ),
            (
                "_ZNSt3__116__input_c_stringIcNS_11char_traitsIcEEEERNS_13basic_istreamIT_T0_EES7_PS4_m",
                Call::Stream(StreamOperation::ReadText(true)),
            ),
            (
                "_ZNSt3__113basic_istreamIcNS_11char_traitsIcEEE3getEv",
                Call::Stream(StreamOperation::Get),
            ),
            (
                "_ZNKSt9basic_iosIcSt11char_traitsIcEEcvbEv",
                Call::Stream(StreamOperation::Status(Status::Usable)),
            ),
            ("_Znwm", Call::Allocate),
            ("_ZdlPvm", Call::Ignore),
            ("___cxa_guard_acquire", Call::Guard(Guard::Acquire)),
        ] {
            assert_eq!(find(symbol), Some(call), "{symbol}");
        }
    }

    #[test]
    fn functions_of_other_types_and_namespaces_are_not_modeled() {
        for symbol in [
            "_ZNSolsEd",
            "_ZSt4endlIwSt11char_traitsIwEERSt13basic_ostreamIT_T0_ES6_",
            "_ZN4mine7getlineERSiRSs",
            "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC1IPKcvEET_S8_RKS3_",
        ] {
            assert_eq!(find(symbol), Some(Call::Unsupported), "{symbol}");
        }
        assert_eq!(find("printf"), None);
        assert_eq!(find("getline(std::istream&, std::string&)"), None);
        assert_eq!(find("_ZB18446744073709551616x"), Some(Call::Unsupported));
        assert_eq!(without_tags("_ZB2é"), "_Z");
    }

    #[test]
    fn the_standard_streams_are_known_in_each_library() {
        for (symbol, standard, layout) in [
            ("_ZSt3cin", streams::Standard::Input, Layout::GnuCow),
            ("_ZNSt3__14coutE", streams::Standard::Output, Layout::Llvm),
            ("_ZNSt6__ndk14cerrE", streams::Standard::Error, Layout::Llvm),
            ("_ZSt4clog", streams::Standard::Log, Layout::GnuCow),
        ] {
            assert_eq!(stream(symbol), Some((standard, layout)), "{symbol}");
        }
        assert_eq!(stream("_ZN4mine4coutE"), None);
    }
}
