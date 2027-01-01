//! The tags of the structures that no debug information declares.

use std::fmt::Display;

/// Where the code shows a recovered structure. Its tag tells the first of these places,
/// in this order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Origin {
    /// The parameter at a position of the function at an address points to it.
    Parameter(u64, usize),
    /// The function at an address returns a pointer to it.
    Result(u64),
    /// A variable of the function at an address points to it, by its number among those
    /// that point to structures.
    Variable(u64, usize),
    /// Only the data at an address show it.
    Data(u64),
}

impl Origin {
    /// The tag with the address of the function, as it is before the function has a name.
    #[must_use]
    pub fn tag(self) -> String {
        self.tag_in(format_args!("{:x}", self.address()))
    }

    fn tag_in(self, function: impl Display) -> String {
        match self {
            Self::Parameter(_, position) => format!("S_{function}_a{position}"),
            Self::Result(_) => format!("S_{function}_r"),
            Self::Variable(_, number) => format!("S_{function}_s{number}"),
            Self::Data(addr) => format!("S_{addr:x}"),
        }
    }

    /// Where the function or the data are.
    #[must_use]
    pub fn address(self) -> u64 {
        match self {
            Self::Parameter(addr, _) | Self::Result(addr) | Self::Variable(addr, _) => addr,
            Self::Data(addr) => addr,
        }
    }

    /// The place that a tag with the address of the function tells, and what the tag has
    /// after it.
    #[must_use]
    pub fn read(tag: &str) -> Option<(Self, &str)> {
        let rest = tag.strip_prefix("S_")?;
        let (addr, rest) = rest.split_once('_').unwrap_or((rest, ""));
        let addr = u64::from_str_radix(addr, 16).ok()?;
        let end = rest.find('_').unwrap_or(rest.len());
        let origin = match place(&rest[..end]) {
            Some(Place::Parameter(position)) => Self::Parameter(addr, position),
            Some(Place::Result) => Self::Result(addr),
            Some(Place::Variable(number)) => Self::Variable(addr, number),
            None => Self::Data(addr),
        };
        let rest = tag.strip_prefix(&origin.tag())?;
        (rest.is_empty() || rest.starts_with('_')).then_some((origin, rest))
    }

    /// `tag`, which has the address of a function, with the name that `named` gives that.
    #[must_use]
    pub fn named<'n>(tag: &str, named: impl Fn(u64) -> Option<&'n str>) -> Option<String> {
        let (origin, rest) = Self::read(tag)?;
        let is_data = matches!(origin, Self::Data(_));
        let name = (!is_data).then(|| named(origin.address())).flatten()?;
        Some(format!("{}{rest}", origin.tag_in(name)))
    }
}

/// The tag of a structure that `tag` begins with, and what tells the element of one of its
/// arrays.
#[must_use]
pub fn split_element(tag: &str) -> (&str, &str) {
    let element = tag.rfind("_e").filter(|at| is_hex(&tag[at + 2..]));
    tag.split_at(element.unwrap_or(tag.len()))
}

/// Whether `name` is that of a member or a gap without a name of its own, by its offset.
#[must_use]
pub fn is_numbered_member(name: &str) -> bool {
    let offset = name.strip_prefix("gap_0x");
    offset
        .or_else(|| name.strip_prefix("f_"))
        .is_some_and(is_hex)
}

fn is_hex(text: &str) -> bool {
    let digit = |byte: u8| byte.is_ascii_digit() || matches!(byte, b'a'..=b'f');
    !text.is_empty() && text.bytes().all(digit)
}

enum Place {
    Parameter(usize),
    Result,
    Variable(usize),
}

fn place(text: &str) -> Option<Place> {
    if text == "r" {
        return Some(Place::Result);
    }
    let digits = text.get(1..)?;
    let number = (digits.bytes().all(|byte| byte.is_ascii_digit()))
        .then(|| digits.parse().ok())
        .flatten()?;
    match text.as_bytes()[0] {
        b'a' => Some(Place::Parameter(number)),
        b's' => Some(Place::Variable(number)),
        _ => None,
    }
}

/// Whether `tag` has the form of those given to recovered structures and to the elements
/// of their arrays.
#[must_use]
pub fn is_recovered_tag(tag: &str) -> bool {
    let Some(rest) = tag.strip_prefix("S_") else {
        return false;
    };
    let shown = |text: &str| {
        let (function, last) = text.rsplit_once('_').unwrap_or(("", text));
        is_hex(text) || !function.is_empty() && place(last).is_some()
    };
    // A tag that is taken has a number after it.
    let numbered = |text: &str| {
        let number = |last: &str| last.bytes().all(|byte| byte.is_ascii_digit());
        shown(text)
            || (text.rsplit_once('_')).is_some_and(|(rest, last)| number(last) && shown(rest))
    };
    numbered(rest) || numbered(split_element(rest).0)
}
