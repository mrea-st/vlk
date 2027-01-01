//! A printed function line by line, with what each word of it is.

use std::collections::HashMap;
use std::ops::Range;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_prototypes::prototypes::headers::{Declared, Platform, header};
use vlk_types::types::is_numbered_member;

use super::Symbols;
use super::unit::{Alone, Unit, Variable};
use super::written::Written;

/// The code of a function without the comments that only repeat what the lines or their
/// marks tell, and without those of a project.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Listing {
    pub lines: Vec<Line>,
    /// The lines that declare what the function needs.
    pub declarations: Range<usize>,
    /// Those of comments before the function.
    pub comments: Range<usize>,
    /// The line that the function begins with.
    pub heading: usize,
    /// Those that declare its variables, with the blank one after them.
    pub variables: Range<usize>,
    /// What the names of its variables stand for; several registers can have one name.
    pub names: Vec<(String, Variable)>,
    /// Which of them its writes are of.
    pub written: Written,
    /// The entries of a project it does not follow, by their numbers, each with the reason.
    pub unapplied: Vec<(usize, String)>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Line {
    pub indent: usize,
    pub tokens: Vec<Token>,
    /// The instruction the line is read from.
    pub origin: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: Kind,
    pub text: String,
    /// What a name or a text in quotes stands for.
    pub target: Option<Target>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Keyword,
    Type,
    Function,
    /// A string, a character or the name of a header.
    Text,
    Number,
    /// Of a variable, a datum or a member.
    Name,
    Comment,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    Address(u64),
    /// A variable of the function.
    Variable,
    /// A member of a record that has a name of its own.
    Member,
}

const KEYWORDS: [&str; 24] = [
    "_Noreturn",
    "break",
    "case",
    "const",
    "continue",
    "default",
    "do",
    "else",
    "enum",
    "extern",
    "for",
    "goto",
    "if",
    "inline",
    "return",
    "static",
    "struct",
    "switch",
    "typedef",
    "union",
    "volatile",
    "while",
    "_Atomic",
    "restrict",
];

const TYPES: [&str; 14] = [
    "void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "_Bool",
    "bool", "va_list", "__int128", "_Complex",
];

/// Words that are neither a type nor a name.
const PLAIN: [&str; 12] = [
    "sizeof",
    "_Alignas",
    "_Alignof",
    "alignas",
    "alignof",
    "register",
    "_Static_assert",
    "defined",
    "NULL",
    "true",
    "false",
    "nullptr",
];

/// Which of `instructions` each line is read from, by the `origins` of all lines: those after
/// the last one of the line before it in the program, up to its own.
#[must_use]
pub fn reads(origins: &[Option<u64>], instructions: &[u64]) -> Vec<Option<Range<usize>>> {
    let mut ends: Vec<u64> = origins.iter().flatten().copied().collect();
    ends.sort_unstable();
    let after = |end: u64| instructions.partition_point(|at| *at <= end);
    let read = |origin: u64| {
        let before = ends[..ends.partition_point(|end| *end < origin)].last();
        before.map_or(0, |end| after(*end))..after(origin)
    };
    origins.iter().map(|origin| origin.map(read)).collect()
}

impl Unit {
    /// The function as [`Unit::code`] prints it, with the names of `symbols`, which it was
    /// printed with, and the address of each of `texts`.
    #[must_use]
    pub fn listing(&self, symbols: &Symbols, texts: HashMap<String, u64>) -> Listing {
        let Alone {
            declarations,
            code,
            data,
        } = self.alone();
        let texts = texts
            .into_iter()
            .map(|(text, address)| (super::expr::quoted(&text), address))
            .collect();
        let mut words = Words {
            symbols,
            platform: self.platform,
            own: self.prototype.as_ref().map(|(name, _)| &**name),
            data,
            texts,
            variables: self.variables.iter().map(|(name, _)| &**name).collect(),
            types: FxHashSet::default(),
            functions: FxHashSet::default(),
        };
        words.declare(&declarations);

        let mut listing = Listing {
            names: self.variables.clone(),
            written: self.written.clone(),
            unapplied: self.unapplied.clone(),
            ..Listing::default()
        };
        let mut reader = Reader::default();
        for line in declarations.lines() {
            let mut line = reader.line(line, &words);
            for token in &mut line.tokens {
                token.target.take_if(|target| *target == Target::Variable);
            }
            listing.lines.push(line);
        }
        listing.declarations = 0..listing.lines.len();
        let repeats =
            |line: &&str| !line.starts_with("/* vlk pseudo-C") && !line.starts_with("/* ref:");
        for line in self.before.lines().filter(repeats) {
            listing.lines.push(reader.line(line, &words));
        }
        listing.comments = listing.declarations.end..listing.lines.len();
        listing.heading = listing.lines.len();
        // The body and its closing brace come last.
        let origins = self.origins.as_deref().unwrap_or_default();
        let first = (code.lines().count()).saturating_sub(1 + origins.len());
        for (at, line) in code.lines().enumerate() {
            let mut line = reader.line(line, &words);
            line.origin = at
                .checked_sub(first)
                .and_then(|at| origins.get(at).copied().flatten());
            listing.lines.push(line);
        }
        let start = listing.heading + 1;
        let blank = listing.lines[start.min(listing.lines.len())..]
            .iter()
            .position(|line| line.tokens.is_empty() || line.origin.is_some());
        listing.variables = match blank {
            Some(count) if listing.lines[start + count].tokens.is_empty() => {
                start..start + count + 1
            }
            _ => start..start,
        };
        for line in self.after.lines() {
            listing.lines.push(reader.line(line, &words));
        }
        listing
    }
}

/// What the words of the code stand for.
struct Words<'a> {
    symbols: &'a Symbols,
    platform: Platform,
    /// The function itself.
    own: Option<&'a str>,
    /// The declared data.
    data: FxHashMap<String, u64>,
    /// The address of each text as it is printed.
    texts: HashMap<String, u64>,
    /// The variables the printer gave their names.
    variables: FxHashSet<&'a str>,
    /// What the declarations define.
    types: FxHashSet<String>,
    functions: FxHashSet<String>,
}

impl Words<'_> {
    /// Takes in the types and functions that `declarations` declare.
    fn declare(&mut self, declarations: &str) {
        let mut depth = 0;
        let mut defines = false;
        let mut last = "";
        let mut before = "";
        for (kind, text) in declarations
            .lines()
            .flat_map(|line| Pieces::new(line, false))
        {
            match kind {
                Piece::Word if depth == 0 => {
                    defines |= text == "typedef";
                    if matches!(before, "struct" | "union" | "enum") {
                        self.types.insert(text.to_owned());
                    }
                    (before, last) = (text, text);
                }
                Piece::Sign => {
                    match text {
                        "(" if depth == 0 && !defines && !PLAIN.contains(&last) => {
                            self.functions.insert(last.to_owned());
                        }
                        ";" if depth == 0 => {
                            if defines {
                                self.types.insert(last.to_owned());
                            }
                            (defines, last) = (false, "");
                        }
                        "(" | "{" => depth += 1,
                        ")" | "}" => depth -= 1,
                        _ => {}
                    }
                    if text == "(" && depth == 0 {
                        depth += 1;
                    }
                    before = "";
                }
                _ => {}
            }
        }
    }

    fn token(&self, word: &str, before: &str, called: bool) -> (Kind, Option<Target>) {
        if KEYWORDS.contains(&word) {
            return (Kind::Keyword, None);
        }
        if PLAIN.contains(&word) {
            return (Kind::Other, None);
        }
        if matches!(before, "." | "->") {
            return if is_numbered_member(word) {
                (Kind::Other, None)
            } else {
                (Kind::Name, Some(Target::Member))
            };
        }
        let named = matches!(before, "struct" | "union" | "enum");
        if named
            || TYPES.contains(&word)
            || self.types.contains(word)
            || header(self.platform, Declared::Type, word).is_some()
        {
            return (Kind::Type, None);
        }
        if let Some(address) = self.data.get(word) {
            return (Kind::Name, Some(Target::Address(*address)));
        }
        if let [address, ..] = self.symbols.addresses(word).as_slice() {
            return (Kind::Function, Some(Target::Address(*address)));
        }
        if self.variables.contains(word) {
            return (Kind::Name, Some(Target::Variable));
        }
        // Two underscores begin the names that the compiler keeps for itself.
        let is_kept = word.starts_with("__");
        let function = self.own == Some(word)
            || self.functions.contains(word)
            || called && (is_kept || header(self.platform, Declared::Function, word).is_some());
        if function {
            return (Kind::Function, None);
        }
        if is_kept {
            return (Kind::Other, None);
        }
        if word.starts_with("L_") || before == "goto" {
            return (Kind::Other, None);
        }
        (Kind::Name, Some(Target::Variable))
    }
}

/// Whether what comes after `struct` or `union` is a tag at most and then the members.
fn opens_record(after: &str) -> bool {
    let after = after.trim_start();
    let after = after[attribute(after)..].trim_start();
    let tag = |sign: char| sign.is_alphanumeric() || sign == '_';
    let members = after.trim_start_matches(tag).trim_start();
    members.starts_with('{')
}

/// How long the attribute is that `text` begins with, 0 where it begins with none.
fn attribute(text: &str) -> usize {
    let mut open = 0;
    if text.starts_with("__attribute__") {
        for (at, sign) in text.char_indices() {
            open += i32::from(sign == '(') - i32::from(sign == ')');
            if sign == ')' && open == 0 {
                return at + 1;
            }
        }
    }
    0
}

#[derive(Default)]
struct Reader {
    /// The line begins within a comment.
    in_comment: bool,
    /// The braces open from that of a record on, whose names are members.
    record: usize,
}

impl Reader {
    fn line(&mut self, line: &str, words: &Words<'_>) -> Line {
        let text = line.trim_start_matches(' ');
        let mut read = Line {
            indent: line.len() - text.len(),
            ..Line::default()
        };
        if text.starts_with('#') {
            read.tokens = directive(text);
            return read;
        }
        let mut pieces = Pieces::new(text, self.in_comment);
        let mut before = "";
        let mut opens = false;
        while let Some((piece, text)) = pieces.next() {
            let (kind, target) = match piece {
                Piece::Comment => (Kind::Comment, None),
                Piece::Text => (
                    Kind::Text,
                    words
                        .texts
                        .get(text)
                        .map(|address| Target::Address(*address)),
                ),
                Piece::Number => (Kind::Number, None),
                Piece::Word => {
                    let called = pieces.left.starts_with('(');
                    words.token(text, before, called)
                }
                Piece::Space | Piece::Sign => (Kind::Other, None),
            };
            let of_record = target == Some(Target::Variable) && self.record > 0;
            let (kind, target) = match is_numbered_member(text) {
                _ if !of_record => (kind, target),
                true if text.starts_with("gap_") => (Kind::Other, None),
                true => (Kind::Name, None),
                false => (kind, Some(Target::Member)),
            };
            match text {
                "struct" | "union" => opens = opens_record(pieces.left),
                "{" if self.record > 0 || opens => {
                    self.record += 1;
                    opens = false;
                }
                "}" => self.record = self.record.saturating_sub(1),
                _ => {}
            }
            if piece != Piece::Space {
                before = text;
            }
            match read.tokens.last_mut() {
                Some(last) if last.kind == Kind::Other && kind == Kind::Other => {
                    last.text.push_str(text);
                }
                _ => read.tokens.push(Token {
                    kind,
                    text: text.to_owned(),
                    target,
                }),
            }
        }
        self.in_comment = pieces.in_comment;
        read
    }
}

/// An `#include` as its word and its header, any other line of the preprocessor whole.
fn directive(line: &str) -> Vec<Token> {
    let token = |kind, text: &str| Token {
        kind,
        text: text.to_owned(),
        target: None,
    };
    match line.split_once(' ') {
        Some(("#include", name)) => vec![
            token(Kind::Keyword, "#include"),
            token(Kind::Other, " "),
            token(Kind::Text, name),
        ],
        _ => vec![token(Kind::Other, line)],
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Piece {
    Word,
    Number,
    Text,
    Comment,
    Space,
    Sign,
}

/// The pieces of a line of C, which together are the line.
struct Pieces<'a> {
    left: &'a str,
    in_comment: bool,
}

impl<'a> Pieces<'a> {
    fn new(line: &'a str, in_comment: bool) -> Self {
        Self {
            left: line,
            in_comment,
        }
    }

    fn take(&mut self, piece: Piece, length: usize) -> Option<(Piece, &'a str)> {
        let (text, left) = self.left.split_at(length);
        self.left = left;
        Some((piece, text))
    }

    /// How long what begins the rest is, where all of it fits `test`.
    fn run(&self, test: impl Fn(char) -> bool) -> usize {
        self.left
            .find(|sign| !test(sign))
            .unwrap_or(self.left.len())
    }
}

impl<'a> Iterator for Pieces<'a> {
    type Item = (Piece, &'a str);

    fn next(&mut self) -> Option<Self::Item> {
        let first = self.left.chars().next()?;
        if self.in_comment || self.left.starts_with("/*") {
            let from = if self.in_comment { 0 } else { 2 };
            let end = self.left[from..].find("*/").map(|at| from + at + 2);
            self.in_comment = end.is_none();
            return self.take(Piece::Comment, end.unwrap_or(self.left.len()));
        }
        if first.is_whitespace() {
            return self.take(Piece::Space, self.run(char::is_whitespace));
        }
        let word = |sign: char| sign.is_alphanumeric() || sign == '_';
        if first.is_ascii_digit() {
            let mut before = ' ';
            let hexadecimal = self.left.starts_with("0x");
            let length = self
                .left
                .find(|sign: char| {
                    let exponent = if hexadecimal { ['p', 'P'] } else { ['e', 'E'] };
                    let signed = matches!(sign, '+' | '-') && exponent.contains(&before);
                    before = sign;
                    !(word(sign) || sign == '.' || signed)
                })
                .unwrap_or(self.left.len());
            return self.take(Piece::Number, length);
        }
        let prefix = if word(first) { self.run(word) } else { 0 };
        if matches!(&self.left[..prefix], "" | "L" | "u" | "U" | "u8")
            && let Some(quote) = self.left[prefix..].chars().next()
            && matches!(quote, '"' | '\'')
        {
            let mut escaped = false;
            let end = self.left[prefix + 1..].find(|sign| {
                let ends = sign == quote && !escaped;
                escaped = sign == '\\' && !escaped;
                ends
            });
            let length = end.map_or(self.left.len(), |end| prefix + 1 + end + 1);
            return self.take(Piece::Text, length);
        }
        let attribute = attribute(self.left);
        if attribute > 0 {
            return self.take(Piece::Sign, attribute);
        }
        if prefix > 0 {
            return self.take(Piece::Word, prefix);
        }
        let length = if self.left.starts_with("->") {
            2
        } else {
            first.len_utf8()
        };
        self.take(Piece::Sign, length)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pieces(line: &str) -> Vec<&str> {
        let pieces: Vec<_> = Pieces::new(line, false).collect();
        let whole: String = pieces.iter().map(|(_, text)| *text).collect();
        assert_eq!(whole, line);
        pieces
            .into_iter()
            .filter(|(piece, _)| *piece != Piece::Space)
            .map(|(_, text)| text)
            .collect()
    }

    #[test]
    fn a_line_is_read_piece_by_piece() {
        assert_eq!(
            pieces(r#"v1->f_8 = L"a\"b" + '\'' - 1.5e-3 + 0x1e-2; /* a * b */"#),
            [
                "v1",
                "->",
                "f_8",
                "=",
                r#"L"a\"b""#,
                "+",
                r"'\''",
                "-",
                "1.5e-3",
                "+",
                "0x1e",
                "-",
                "2",
                ";",
                "/* a * b */",
            ]
        );
        let mut open = Pieces::new("x /* a", false);
        assert_eq!(open.by_ref().count(), 3);
        assert!(open.in_comment);
        let rest: Vec<_> = Pieces::new("b */ y", true).map(|(_, text)| text).collect();
        assert_eq!(rest, ["b */", " ", "y"]);
    }

    #[test]
    fn words_are_what_the_declarations_and_symbols_say() {
        let symbols = Symbols {
            functions: [(0x1000, "area".to_owned())].into_iter().collect(),
            ..Symbols::default()
        };
        let mut words = Words {
            symbols: &symbols,
            platform: Platform::Linux,
            own: Some("own"),
            data: [("g_20".to_owned(), 0x20)].into_iter().collect(),
            texts: [("\"hi\"".to_owned(), 0x30)].into_iter().collect(),
            variables: ["v1", "__first"].into_iter().collect(),
            types: FxHashSet::default(),
            functions: FxHashSet::default(),
        };
        words.declare(
            "struct shape;\ntypedef struct {\n    int width;\n} Pair;\nint helper(int count);",
        );
        let read = |line: &str| {
            let line = Reader::default().line(line, &words);
            let named = line
                .tokens
                .into_iter()
                .filter(|token| token.kind != Kind::Other);
            named
                .map(|token| (token.text, token.kind, token.target))
                .collect::<Vec<_>>()
        };
        let token = |text: &str, kind, target| (text.to_owned(), kind, target);
        let variable = Some(Target::Variable);
        assert_eq!(
            read("struct shape *own(Pair v1) {"),
            [
                token("struct", Kind::Keyword, None),
                token("shape", Kind::Type, None),
                token("own", Kind::Function, None),
                token("Pair", Kind::Type, None),
                token("v1", Kind::Name, variable.clone()),
            ]
        );
        assert_eq!(
            read("v1.width = area(g_20, \"hi\") + helper(count);"),
            [
                token("v1", Kind::Name, variable.clone()),
                token("width", Kind::Name, Some(Target::Member)),
                token("area", Kind::Function, Some(Target::Address(0x1000))),
                token("g_20", Kind::Name, Some(Target::Address(0x20))),
                token("\"hi\"", Kind::Text, Some(Target::Address(0x30))),
                token("helper", Kind::Function, None),
                token("count", Kind::Name, variable.clone()),
            ]
        );
        assert_eq!(
            read("__first = __sync_add(v1, __ORDER);"),
            [
                token("__first", Kind::Name, variable.clone()),
                token("__sync_add", Kind::Function, None),
                token("v1", Kind::Name, variable.clone()),
            ]
        );
        assert_eq!(
            read("union __attribute__((aligned(16))) { int f_0; int whole; } v2;"),
            [
                token("union", Kind::Keyword, None),
                token("int", Kind::Type, None),
                token("f_0", Kind::Name, None),
                token("int", Kind::Type, None),
                token("whole", Kind::Name, Some(Target::Member)),
                token("v2", Kind::Name, variable),
            ]
        );
    }
}
