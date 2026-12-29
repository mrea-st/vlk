//! The parts of a demangled name. They are read from its text, since some files hold their
//! names demangled.

use std::ops::Range;

use serde::Serialize;

use super::language::Language;

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct NameParts {
    /// The namespaces, modules and types the function is in, without their arguments.
    pub scope: String,
    pub own: String,
    /// The parameters of a C++ function; the type arguments of a Rust one and the trait it
    /// belongs to.
    pub rest: String,
}

/// The parts of `name`, which code in `language` has.
#[must_use]
pub fn parts(name: &str, language: Option<Language>) -> NameParts {
    let method = name.starts_with("-[") || name.starts_with("+[");
    if method && let Some((class, selector)) = name[2..].trim_end_matches(']').split_once(' ') {
        return NameParts {
            scope: class.to_owned(),
            own: format!("{}{selector}", &name[..1]),
            rest: String::new(),
        };
    }
    match language {
        Some(Language::Rust) => rust(name),
        Some(Language::Go) => go(name),
        _ => cpp(name),
    }
}

/// The crates a Rust function belongs to: that of its type or module, and that of the trait
/// it implements.
#[must_use]
pub fn crates(name: &str) -> Vec<String> {
    let name = without_hashes(name);
    let path = RustPath::of(&name);
    let owner = path.names.first().map_or("", String::as_str);
    [owner, &path.implemented]
        .into_iter()
        .filter_map(|path| {
            let path = path.trim_start_matches(['&', '(', '[']);
            let end = path
                .find(|c: char| !c.is_alphanumeric() && c != '_')
                .unwrap_or(path.len());
            (end > 0).then(|| path[..end].to_owned())
        })
        .collect()
}

/// A text with where its brackets open and close. An operator's name and an arrow have none.
struct Bracketed<'a> {
    text: &'a str,
    /// By byte: 1 where a bracket opens, -1 where one closes.
    turns: Vec<i8>,
}

impl<'a> Bracketed<'a> {
    fn new(text: &'a str) -> Self {
        const OPERATORS: [&str; 13] = [
            "()", "[]", "<<=", ">>=", "<=>", "->*", "<<", ">>", "<=", ">=", "->", "<", ">",
        ];
        let bytes = text.as_bytes();
        let mut turns = vec![0; bytes.len()];
        let mut at = 0;
        while at < bytes.len() {
            if bytes[at..].starts_with(b"operator")
                && !bytes[..at]
                    .last()
                    .is_some_and(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
            {
                at += "operator".len();
                let symbol = OPERATORS
                    .iter()
                    .find(|symbol| bytes[at..].starts_with(symbol.as_bytes()));
                at += symbol.map_or(0, |symbol| symbol.len());
                continue;
            }
            if bytes[at..].starts_with(b"->") {
                at += 2;
                continue;
            }
            turns[at] = match bytes[at] {
                b'<' | b'(' | b'[' | b'{' => 1,
                b'>' | b')' | b']' | b'}' => -1,
                _ => 0,
            };
            at += 1;
        }
        Self { text, turns }
    }

    /// The parts of `range` between the separators outside all brackets.
    fn split(&self, range: Range<usize>, separator: &str) -> Vec<Range<usize>> {
        let mut parts = Vec::new();
        let (mut start, mut at, mut depth) = (range.start, range.start, 0);
        while at < range.end {
            depth += i32::from(self.turns[at]);
            if depth == 0 && self.text.as_bytes()[at..range.end].starts_with(separator.as_bytes()) {
                parts.push(start..at);
                at += separator.len();
                start = at;
            } else {
                at += 1;
            }
        }
        parts.push(start..range.end);
        parts
    }

    /// Where the bracket that opens at `start` is closed.
    fn closing(&self, start: usize) -> Option<usize> {
        let mut depth = 0;
        (start..self.turns.len()).find(|at| {
            depth += i32::from(self.turns[*at]);
            depth == 0
        })
    }

    /// Where the bracket that closes at `end` was opened.
    fn opening(&self, end: usize) -> Option<usize> {
        let mut depth = 0;
        (0..=end).rev().find(|at| {
            depth += i32::from(self.turns[*at]);
            depth == 0
        })
    }

    /// The text of `range` without arguments.
    fn without_arguments(&self, range: Range<usize>) -> String {
        let mut kept = String::new();
        let mut depth = 0;
        for (at, sign) in self.text[range.clone()].char_indices() {
            let turn = self.turns[range.start + at];
            let argument = matches!(sign, '<' | '(' | '>' | ')') && turn != 0;
            if argument && turn > 0 {
                depth += 1;
            }
            if depth == 0 {
                kept.push(sign);
            }
            if argument && turn < 0 {
                depth -= 1;
            }
        }
        kept
    }
}

fn cpp(name: &str) -> NameParts {
    let mut name = simpler(name);
    let mut cold = String::new();
    name = without_marks(&name, " [clone ", |copy| {
        if copy.starts_with(".cold") {
            cold = copy.to_owned();
        }
    });
    if let Some(at) = name.find(".cold") {
        cold = name.split_off(at);
    }
    let name = name.as_str();
    let thunk = [
        "non-virtual thunk to ",
        "virtual thunk to ",
        "covariant return thunk to ",
    ]
    .iter()
    .find_map(|thunk| name.strip_prefix(thunk));
    let mut text = thunk.unwrap_or(name);
    if text.starts_with("decltype") {
        text = after_decltype(text);
    }
    while let Some(shorter) = [" const", " volatile", "&"]
        .iter()
        .find_map(|qualifier| text.strip_suffix(qualifier))
    {
        text = shorter.trim_end();
    }
    let bracketed = Bracketed::new(text);
    let mut end = text.len();
    if text.ends_with(')')
        && bracketed.turns[end - 1] < 0
        && let Some(start) = bracketed.opening(end - 1)
    {
        end = start;
    }
    // The type a template returns comes before its name, that of a conversion after it.
    let words = bracketed.split(0..end, " ");
    let conversion = words.iter().find(|word| {
        let word = &text[(*word).clone()];
        word == "operator" || word.ends_with("::operator")
    });
    let start = conversion.or(words.last()).map_or(0, |word| word.start);
    let mut path: Vec<String> = bracketed
        .split(start..end, "::")
        .into_iter()
        .map(|part| bracketed.without_arguments(part))
        .collect();
    let own = format!("{}{cold}", path.pop().unwrap_or_default());
    NameParts {
        scope: path.join("::"),
        own: if thunk.is_some() {
            format!("thunk to {own}")
        } else {
            own
        },
        rest: text[end..].to_owned(),
    }
}

/// A comparison in a `decltype` has a bracket that nothing closes.
fn after_decltype(text: &str) -> &str {
    let mut depth = 0;
    for (at, sign) in text.char_indices() {
        depth += i32::from(sign == '(') - i32::from(sign == ')');
        if sign == ')' && depth == 0 {
            return text[at + 1..].trim_start();
        }
    }
    text
}

/// `name` without the parts from `mark` to the bracket after it, each of which `seen` is given.
fn without_marks(name: &str, mark: &str, mut seen: impl FnMut(&str)) -> String {
    let mut parts = name.split(mark);
    let mut kept = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let (inside, after) = part.split_once(']').unwrap_or((part, ""));
        seen(inside);
        kept.push_str(after);
    }
    kept
}

/// A C++ name with the standard library's own as the source has them.
fn simpler(name: &str) -> String {
    let mut name = name
        .replace("(anonymous namespace)", "{anon}")
        .replace("std::__1::", "std::")
        .replace("std::__cxx11::", "std::");
    name = without_marks(&name, "[abi:", |_| {});
    for space in ["", " "] {
        let long =
            format!("std::basic_string<char, std::char_traits<char>, std::allocator<char>{space}>");
        name = name.replace(&long, "std::string");
    }
    name
}

/// The package, which has dots only in its directories, and what is in it.
fn go(name: &str) -> NameParts {
    let arguments = name.find('[').unwrap_or(name.len());
    let last = name[..arguments].rfind('/').map_or(0, |at| at + 1);
    let (scope, own) = match name[last..arguments].find('.') {
        Some(at) => (&name[..last + at], &name[last + at + 1..arguments]),
        None => ("", &name[..arguments]),
    };
    NameParts {
        scope: scope.to_owned(),
        own: own.to_owned(),
        rest: name[arguments..].to_owned(),
    }
}

fn rust(name: &str) -> NameParts {
    let name = without_hashes(name);
    // What tells functions of one name in a WebAssembly module apart.
    let copy = name
        .strip_suffix(']')
        .and_then(|name| name.rsplit_once('['));
    let copy = copy.filter(|(_, number)| number.parse::<u32>().is_ok());
    let (name, copy) = copy.map_or((name.as_str(), None), |(name, copy)| (name, Some(copy)));
    let RustPath {
        mut names,
        arguments,
        implemented,
    } = RustPath::of(name);
    let mut own = names.pop().unwrap_or_default();
    // A closure has only a number.
    if own.starts_with('{')
        && names.len() > 1
        && let Some(around) = names.pop()
    {
        own = format!("{around}::{own}");
    }
    let mut scope = names.join("::");
    if scope.starts_with(['(', '[']) {
        scope = without_modules(&scope);
    }
    let mut rest = arguments;
    if !implemented.is_empty() {
        rest = format!("{rest} as {implemented}");
    }
    if let Some(copy) = copy {
        rest = format!("{rest} [{copy}]");
    }
    NameParts {
        scope,
        own,
        rest: without_modules(&rest),
    }
}

/// A Rust name without the hashes that tell crates and copies of a function apart.
fn without_hashes(name: &str) -> String {
    const DIGITS: usize = 16;
    let hash = |text: &str| {
        text.len() == DIGITS
            && text
                .bytes()
                .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
    };
    let mut kept = String::with_capacity(name.len());
    let mut left = name;
    while let Some(at) = left.find('[') {
        let (before, after) = left.split_at(at);
        kept.push_str(before);
        if after.get(1..=DIGITS).is_some_and(hash) && after[DIGITS + 1..].starts_with(']') {
            left = &after[DIGITS + 2..];
        } else {
            kept.push('[');
            left = &after[1..];
        }
    }
    kept.push_str(left);
    if let Some((path, last)) = kept.rsplit_once("::h")
        && hash(last)
    {
        kept.truncate(path.len());
    }
    kept
}

/// `types` with each named by its own name alone.
fn without_modules(types: &str) -> String {
    let mut kept = String::with_capacity(types.len());
    let mut word = 0;
    let mut left = types.char_indices().peekable();
    while let Some((at, sign)) = left.next() {
        let after = &types[at + sign.len_utf8()..];
        if sign == ':'
            && kept.len() > word
            && let Some(after) = after.strip_prefix(':')
            && after.starts_with(|c: char| c.is_alphanumeric() || c == '_')
        {
            kept.truncate(word);
            left.next();
            continue;
        }
        kept.push(sign);
        if !sign.is_alphanumeric() && sign != '_' {
            word = kept.len();
        }
    }
    kept
}

#[derive(Default)]
struct RustPath {
    names: Vec<String>,
    /// The type arguments on the way.
    arguments: String,
    /// The trait of `<Type as Trait>`.
    implemented: String,
}

impl RustPath {
    /// The types within types that are taken apart; a file may nest any number.
    const NESTED: usize = 64;

    fn of(name: &str) -> Self {
        Self::within(name, Self::NESTED)
    }

    fn within(name: &str, left: usize) -> Self {
        let bracketed = Bracketed::new(name);
        let mut path = Self::default();
        let mut start = 0;
        if name.starts_with('<')
            && let Some(end) = bracketed.closing(0)
        {
            let parts = bracketed.split(1..end, " as ");
            let mut owner = &name[parts[0].clone()];
            while let Some(pointed) = ["&", "mut ", "*const ", "*mut ", "dyn "]
                .iter()
                .find_map(|pointer| owner.strip_prefix(pointer))
            {
                owner = pointed;
            }
            if left == 0 || owner.starts_with(['(', '[']) {
                path.names.push(owner.to_owned());
            } else {
                path = Self::within(owner, left - 1);
            }
            path.implemented = parts
                .get(1)
                .map_or_else(String::new, |part| name[part.clone()].to_owned());
            start = end + 1;
            if name[start..].starts_with("::") {
                start += 2;
            }
        }
        for part in bracketed.split(start..name.len(), "::") {
            let part = &name[part];
            let end = part.find('<').unwrap_or(part.len());
            path.arguments.push_str(&part[end..]);
            if end > 0 {
                path.names.push(part[..end].to_owned());
            }
        }
        path
    }
}

#[cfg(test)]
mod tests {
    use super::{Language, crates, parts};

    fn of(name: &str, language: Language) -> [String; 3] {
        let parts = parts(name, Some(language));
        [parts.scope, parts.own, parts.rest]
    }

    #[test]
    fn a_name_nested_without_end_is_taken_apart() {
        let depth = 20_000;
        let name = format!("{}a{}::own", "<".repeat(depth), ">".repeat(depth));
        assert_eq!(of(&name, Language::Rust)[1], "own");
        assert_eq!(
            crates("<<<a::B as c::D>::E as f::G>::H as i::J>::own"),
            ["a", "i"]
        );
        let name = format!("own{}", "[abi:x]".repeat(depth));
        assert_eq!(of(&name, Language::Cpp)[1], "own");
    }

    #[test]
    fn a_cpp_name_is_taken_apart_outside_its_arguments() {
        for (name, scope, own, rest) in [
            ("main", "", "main", ""),
            (
                "a::Command::onFailure(a::Exception const&)",
                "a::Command",
                "onFailure",
                "(a::Exception const&)",
            ),
            (
                "void a::send<int, b::C>(std::__1::vector<int> const&) const",
                "a",
                "send",
                "(std::vector<int> const&)",
            ),
            (
                "a::B<(a::E)1>::operator<<(int)",
                "a::B",
                "operator<<",
                "(int)",
            ),
            ("a::B::operator()(int) const", "a::B", "operator()", "(int)"),
            ("a::B::operator bool() const", "a::B", "operator bool", "()"),
            (
                "(anonymous namespace)::f(void (*)(int))",
                "{anon}",
                "f",
                "(void (*)(int))",
            ),
            (
                "non-virtual thunk to a::B::~B()",
                "a::B",
                "thunk to ~B",
                "()",
            ),
            ("a::f(int) [clone .cold.1]", "a", "f.cold.1", "(int)"),
            ("-[Shape areaOf:]", "Shape", "-areaOf:", ""),
        ] {
            assert_eq!(of(name, Language::Cpp), [scope, own, rest], "{name}");
        }
    }

    #[test]
    fn a_rust_name_is_that_of_its_type_and_tells_the_trait() {
        for (name, scope, own, rest) in [
            ("core::fmt::write", "core::fmt", "write", ""),
            (
                "<alloc::vec::Vec<a::b::Field> as core::ops::drop::Drop>::drop",
                "alloc::vec::Vec",
                "drop",
                "<Field> as Drop",
            ),
            (
                "a[0123456789abcdef]::list::sort::<u8, fn(u8) -> a::Key>",
                "a::list",
                "sort",
                "<u8, fn(u8) -> Key>",
            ),
            (
                "<a::Reader>::next::{closure#0}",
                "a::Reader",
                "next::{closure#0}",
                "",
            ),
            ("<[a::b::T]>::sort", "[T]", "sort", ""),
            ("<a::T as a::Copy>::copy[2]", "a::T", "copy", " as Copy [2]"),
            ("a::main::h0123456789abcdef", "a", "main", ""),
        ] {
            assert_eq!(of(name, Language::Rust), [scope, own, rest], "{name}");
        }
        let name = "<alloc::vec::Vec<u8> as a::Read>::read";
        assert_eq!(crates(name), ["alloc", "a"]);
    }

    #[test]
    fn a_go_name_is_in_its_package() {
        assert_eq!(
            of("example.com/a/b.(*T).Get[go.shape.int]", Language::Go),
            ["example.com/a/b", "(*T).Get", "[go.shape.int]"]
        );
        assert_eq!(of("main.main", Language::Go), ["main", "main", ""]);
    }
}
