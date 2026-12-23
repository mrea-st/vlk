//! The standard streams, whose objects hold their format and state as the
//! library that the program is built for lays them out.

use super::strings::{assign, string};
use super::{Call, Layout, Library, address, character, character_result, int_result};
use crate::eval::domain::{Domain, digits, exceeds};
use vlk_ir::ir::{BinOp, Cond};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Input {
    Word,
    Line,
    Delimited,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Status {
    Good,
    Eof,
    Fail,
    Bad,
    Usable,
    /// The flags themselves.
    All,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Operation {
    Text,
    String(Layout),
    Character,
    /// Characters whose number is given, in the format of the stream.
    Insert,
    Integer {
        signed: bool,
        bits: u8,
    },
    Truth,
    Put,
    Write,
    Endl,
    Flush,
    Manipulator,
    Format {
        layout: Layout,
        set: u32,
        clear: u32,
    },
    /// What a manipulator with an argument sets, for any operation after it.
    Set(Setting),
    Read(Layout, Input),
    ReadInteger {
        signed: bool,
        bits: u8,
    },
    ReadCharacter,
    /// A word for an array of characters, whose size may be given.
    ReadText(bool),
    ReadRaw,
    Get,
    Status(Status),
    SetState {
        layout: Layout,
        add: bool,
    },
    /// Returns the fill character and may set another.
    Fill {
        layout: Layout,
        set: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Setting {
    Width,
    Fill,
    Base,
    Flags,
    ClearedFlags,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Standard {
    Input,
    Output,
    Error,
    Log,
}

impl Standard {
    fn descriptor(self) -> usize {
        match self {
            Self::Input => 0,
            Self::Output => 1,
            Self::Error | Self::Log => 2,
        }
    }
}

const BOOLALPHA: u32 = 1;
const DECIMAL: u32 = 1 << 1;
const HEXADECIMAL: u32 = 1 << 3;
const INTERNAL: u32 = 1 << 4;
const LEFT: u32 = 1 << 5;
const OCTAL: u32 = 1 << 6;
const RIGHT: u32 = 1 << 7;
const SHOW_BASE: u32 = 1 << 9;
const SHOW_POSITIVE: u32 = 1 << 11;
const SKIP_SPACE: u32 = 1 << 12;
const UNIT_BUFFER: u32 = 1 << 13;
const UPPERCASE: u32 = 1 << 14;
const BASE: u32 = DECIMAL | HEXADECIMAL | OCTAL;
const ADJUSTMENT: u32 = INTERNAL | LEFT | RIGHT;

const BAD: u32 = 1;
const EOF: u32 = 2;
const FAIL: u32 = 4;

/// The format flags that a manipulator sets, and those it clears.
pub(super) fn format_change(name: &str) -> Option<(u32, u32)> {
    let (name, clears) = match name.strip_prefix("no") {
        Some(name) => (name, true),
        None => (name, false),
    };
    let flag = match name {
        "hex" if !clears => return Some((HEXADECIMAL, BASE)),
        "dec" if !clears => return Some((DECIMAL, BASE)),
        "oct" if !clears => return Some((OCTAL, BASE)),
        "left" if !clears => return Some((LEFT, ADJUSTMENT)),
        "right" if !clears => return Some((RIGHT, ADJUSTMENT)),
        "internal" if !clears => return Some((INTERNAL, ADJUSTMENT)),
        "boolalpha" => BOOLALPHA,
        "showbase" => SHOW_BASE,
        "showpos" => SHOW_POSITIVE,
        "skipws" => SKIP_SPACE,
        "unitbuf" => UNIT_BUFFER,
        "uppercase" => UPPERCASE,
        _ => return None,
    };
    Some(if clears { (0, flag) } else { (flag, 0) })
}

/// Where `std::ios_base` and `std::basic_ios` keep their fields.
struct Fields {
    flags: u64,
    width: u64,
    exceptions: u64,
    fill: u64,
}

const STATE: u64 = 32;

fn fields(layout: Layout) -> Fields {
    match layout {
        Layout::Gnu | Layout::GnuCow => Fields {
            flags: 24,
            width: 16,
            exceptions: 28,
            fill: 224,
        },
        Layout::Llvm | Layout::LlvmAlternate => Fields {
            flags: 8,
            width: 24,
            exceptions: 36,
            fill: 144,
        },
    }
}

/// A standard stream of the program.
#[derive(Clone, Copy)]
pub(super) struct Stream {
    standard: Standard,
    layout: Layout,
    /// The address of its `std::basic_ios`, a virtual base.
    state: u64,
}

fn half<D: Domain>(domain: &mut D, object: u64, offset: u64) -> Result<u32, D::Error> {
    let value = domain.load(address(domain, object, offset)?, 4)?;
    Ok(domain.resolve(&value)? as u32)
}

fn set_half<D: Domain>(
    domain: &mut D,
    object: u64,
    offset: u64,
    value: u32,
) -> Result<(), D::Error> {
    let value = domain.constant(value.into());
    domain.store(address(domain, object, offset)?, &value, 4)
}

fn set_state<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
    state: u32,
) -> Result<(), D::Error> {
    if state & half(domain, object, fields(layout).exceptions)? != 0 {
        return Err(domain.error("unsupported C++ stream exception"));
    }
    set_half(domain, object, STATE, state)
}

fn fill<D: Domain>(domain: &mut D, object: u64, layout: Layout) -> Result<D::Value, D::Error> {
    let field = address(domain, object, fields(layout).fill)?;
    if !matches!(layout, Layout::Llvm) {
        return domain.load(field, 1);
    }
    let fill = domain.load(field, 4)?;
    // No character is chosen yet.
    if domain.equal(&fill, u32::MAX.into())? {
        return Ok(domain.constant(b' '.into()));
    }
    domain.low(&fill, 8)
}

fn set_fill<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
    byte: &D::Value,
) -> Result<(), D::Error> {
    let width = if matches!(layout, Layout::Llvm) { 4 } else { 1 };
    domain.store(address(domain, object, fields(layout).fill)?, byte, width)
}

impl Stream {
    fn flags<D: Domain>(self, domain: &mut D) -> Result<u32, D::Error> {
        half(domain, self.state, fields(self.layout).flags)
    }

    fn set<D: Domain>(self, domain: &mut D, setting: Setting) -> Result<(), D::Error> {
        if setting == Setting::Fill {
            let byte = character(domain, 1)?;
            return set_fill(domain, self.state, self.layout, &byte);
        }
        let value = domain.parameter(1, 32)?;
        let value = domain.resolve(&value)? as u32;
        let change = match setting {
            Setting::Width => {
                let field = address(domain, self.state, fields(self.layout).width)?;
                return domain.store_word(field, i64::from(value as i32) as u64);
            }
            Setting::Flags => (value, 0),
            Setting::ClearedFlags => (0, value),
            Setting::Base | Setting::Fill => {
                let base = match value {
                    8 => OCTAL,
                    10 => DECIMAL,
                    16 => HEXADECIMAL,
                    _ => 0,
                };
                (base, BASE)
            }
        };
        change_format(domain, self.state, self.layout, change)
    }

    /// The width that the next formatted operation takes, once.
    fn take_width<D: Domain>(self, domain: &mut D) -> Result<usize, D::Error> {
        let field = address(domain, self.state, fields(self.layout).width)?;
        let width = domain.word(field)? as i64;
        if width == 0 {
            return Ok(0);
        }
        domain.store_word(field, 0)?;
        match usize::try_from(width) {
            Ok(width) if width > domain.bound() => {
                Err(domain.error("C++ stream width exceeds model bound"))
            }
            Ok(width) => Ok(width),
            Err(_) => Ok(0),
        }
    }

    fn mark<D: Domain>(self, domain: &mut D, state: u32) -> Result<(), D::Error> {
        let state = half(domain, self.state, STATE)? | state;
        set_state(domain, self.state, self.layout, state)
    }

    /// Whether an operation may begin.
    fn ready<D: Domain>(self, domain: &mut D) -> Result<bool, D::Error> {
        let ready = half(domain, self.state, STATE)? == 0;
        if !ready && matches!(self.standard, Standard::Input) {
            self.mark(domain, FAIL)?;
        }
        Ok(ready)
    }

    /// Writes text in the width of the stream; the fill goes after the
    /// first `prefix` characters where the format says so.
    fn insert<D: Domain>(
        self,
        domain: &mut D,
        mut text: Vec<D::Value>,
        prefix: usize,
    ) -> Result<(), D::Error> {
        let width = self.take_width(domain)?;
        if width > text.len() {
            let at = match self.flags(domain)? & ADJUSTMENT {
                LEFT => text.len(),
                INTERNAL => prefix,
                _ => 0,
            };
            let fill = fill(domain, self.state, self.layout)?;
            text.splice(at..at, std::iter::repeat_n(fill, width - text.len()));
        }
        domain.output(self.standard.descriptor(), text)
    }

    fn insert_integer<D: Domain>(
        self,
        domain: &mut D,
        signed: bool,
        bits: u8,
    ) -> Result<(), D::Error> {
        let flags = self.flags(domain)?;
        let bits = u32::from(bits);
        let mut value = domain.parameter(1, bits)?;
        let mut text = Vec::new();
        let base = match flags & BASE {
            HEXADECIMAL => 16,
            OCTAL => 8,
            _ => 10,
        };
        if base == 10 && signed {
            let sign = domain.constant(1 << (bits - 1));
            if domain.decide((Cond::Cs, &value, &sign), false)? {
                text.push(domain.constant(u64::from(b'-')));
                let zero = domain.constant(0);
                value = domain.binary(BinOp::Sub, &zero, &value)?;
                value = domain.low(&value, bits)?;
            } else if flags & SHOW_POSITIVE != 0 {
                text.push(domain.constant(u64::from(b'+')));
            }
        }
        let uppercase = flags & UPPERCASE != 0;
        if flags & SHOW_BASE != 0 && base != 10 && !domain.equal(&value, 0)? {
            text.push(domain.constant(u64::from(b'0')));
            if base == 16 {
                let letter = if uppercase { b'X' } else { b'x' };
                text.push(domain.constant(letter.into()));
            }
        }
        // The zero of an octal number counts as a digit.
        let prefix = if base == 8 { 0 } else { text.len() };
        text.extend(digits(domain, &value, base, uppercase)?);
        self.insert(domain, text, prefix)
    }

    fn skip_whitespace<D: Domain>(self, domain: &mut D) -> Result<(), D::Error> {
        if self.flags(domain)? & SKIP_SPACE == 0 {
            return Ok(());
        }
        while let Some(byte) = domain.input(false)? {
            if !domain.is_space(&byte)? {
                break;
            }
            domain.input(true)?;
        }
        Ok(())
    }

    /// Reads up to `most` characters before white space. Marks the stream
    /// failed where there is none.
    fn word<D: Domain>(
        self,
        domain: &mut D,
        most: usize,
    ) -> Result<Option<Vec<D::Value>>, D::Error> {
        self.skip_whitespace(domain)?;
        if domain.input(false)?.is_none() {
            self.mark(domain, EOF | FAIL)?;
            return Ok(None);
        }
        let mut bytes = Vec::new();
        while bytes.len() < most {
            let Some(byte) = domain.input(false)? else {
                self.mark(domain, EOF)?;
                break;
            };
            if domain.is_space(&byte)? {
                break;
            }
            domain.input(true)?;
            bytes.push(byte);
        }
        if bytes.is_empty() {
            self.mark(domain, FAIL)?;
        }
        Ok(Some(bytes))
    }

    fn read_string<D: Domain>(
        self,
        domain: &mut D,
        layout: Layout,
        kind: Input,
    ) -> Result<(), D::Error> {
        let destination = domain.argument(1)?;
        if matches!(kind, Input::Word) {
            let most = match self.take_width(domain)? {
                0 => domain.bound() + 1,
                width => width,
            };
            return match self.word(domain, most)? {
                Some(bytes) => assign(domain, destination, layout, bytes),
                None => Ok(()),
            };
        }
        let delimiter = if matches!(kind, Input::Delimited) {
            character(domain, 2)?
        } else {
            domain.constant(b'\n'.into())
        };
        let mut bytes = Vec::new();
        if domain.input(false)?.is_none() {
            self.mark(domain, EOF | FAIL)?;
            return assign(domain, destination, layout, bytes);
        }
        loop {
            let Some(byte) = domain.input(true)? else {
                self.mark(domain, EOF)?;
                break;
            };
            if domain.same(&byte, &delimiter)? {
                break;
            }
            bytes.push(byte);
            if bytes.len() > domain.bound() {
                return Err(domain.error("C++ input exceeds model bound"));
            }
        }
        assign(domain, destination, layout, bytes)
    }

    fn read_text<D: Domain>(self, domain: &mut D, sized: bool) -> Result<(), D::Error> {
        let destination = domain.argument(1)?;
        let mut most = domain.bound() as u64;
        if sized {
            most = most.min(domain.argument(2)?.saturating_sub(1));
        }
        match self.take_width(domain)? {
            0 => {}
            width => most = most.min(width as u64 - 1),
        }
        if let Some(mut bytes) = self.word(domain, most as usize)? {
            // GNU's looks at the next character after the last that fits.
            if !matches!(self.layout, Layout::Llvm)
                && !bytes.is_empty()
                && domain.input(false)?.is_none()
            {
                self.mark(domain, EOF)?;
            }
            bytes.push(domain.constant(0));
            domain.write(destination, &bytes)?;
        }
        Ok(())
    }

    /// Reads a decimal integer of `bits` bits, and marks the stream failed
    /// when none is there or it does not fit.
    fn read_integer<D: Domain>(
        self,
        domain: &mut D,
        signed: bool,
        bits: u8,
    ) -> Result<(), D::Error> {
        if self.flags(domain)? & BASE != DECIMAL {
            return Err(domain.error("unsupported base of a C++ input stream"));
        }
        let destination = domain.argument(1)?;
        self.skip_whitespace(domain)?;
        let Some(first) = domain.input(false)? else {
            return self.mark(domain, EOF | FAIL);
        };
        let negative = domain.equal(&first, u64::from(b'-'))?;
        if negative || domain.equal(&first, u64::from(b'+'))? {
            domain.input(true)?;
        }
        let limit = if signed {
            (1u64 << (bits - 1)) - u64::from(!negative)
        } else {
            u64::MAX >> (64 - bits)
        };
        let (ten, zero) = (domain.constant(10), domain.constant(u64::from(b'0')));
        let mut value = domain.constant(0);
        let mut digits = 0;
        let mut overflow = false;
        while let Some(byte) = domain.input(false)? {
            let digit = domain.within(&byte, u64::from(b'0'), u64::from(b'9'))?;
            if !domain.holds(&digit, false)? {
                break;
            }
            if !overflow {
                let digit = domain.binary(BinOp::Sub, &byte, &zero)?;
                let exceeds = exceeds(domain, &value, &digit, 10, limit)?;
                overflow = domain.holds(&exceeds, false)?;
                value = domain.binary(BinOp::Mul, &value, &ten)?;
                value = domain.binary(BinOp::Add, &value, &digit)?;
            }
            domain.input(true)?;
            digits += 1;
        }
        if overflow {
            value = domain.constant(limit);
        }
        if overflow || digits == 0 {
            self.mark(domain, FAIL)?;
        }
        if negative && (signed || !overflow) {
            let zero = domain.constant(0);
            value = domain.binary(BinOp::Sub, &zero, &value)?;
        }
        domain.store(destination, &value, bits / 8)?;
        if domain.input(false)?.is_none() {
            self.mark(domain, EOF)?;
        }
        Ok(())
    }
}

pub(super) fn execute<D: Domain>(
    domain: &mut D,
    library: &Library,
    operation: Operation,
    object: u64,
) -> Result<D::Value, D::Error> {
    match operation {
        // These take the state itself, which any stream has.
        Operation::Status(status) => {
            let state = half(domain, object, STATE)?;
            if status == Status::All {
                return Ok(domain.constant(state.into()));
            }
            let holds = match status {
                Status::Good => state == 0,
                Status::Eof => state & EOF != 0,
                Status::Fail => state & (BAD | FAIL) != 0,
                Status::Bad => state & BAD != 0,
                Status::Usable => state & (BAD | FAIL) == 0,
                Status::All => unreachable!(),
            };
            return Ok(domain.constant(holds.into()));
        }
        Operation::SetState { layout, add } => {
            let state = domain.parameter(1, 32)?;
            let mut state = domain.resolve(&state)? as u32;
            if add {
                state |= half(domain, object, STATE)?;
            }
            set_state(domain, object, layout, state)?;
            return Ok(domain.constant(0));
        }
        Operation::Fill { layout, set } => {
            let previous = fill(domain, object, layout)?;
            if set {
                let byte = character(domain, 1)?;
                set_fill(domain, object, layout, &byte)?;
            }
            return character_result(domain, &previous);
        }
        Operation::Format { layout, set, clear } => {
            change_format(domain, object, layout, (set, clear))?;
            return Ok(domain.constant(object));
        }
        Operation::Set(setting) => {
            let Some(&stream) = library.streams.get(&object) else {
                return Err(domain.error("unsupported C++ stream: expected a standard one"));
            };
            stream.set(domain, setting)?;
            return Ok(domain.constant(object));
        }
        _ => {}
    }
    let reads = matches!(
        operation,
        Operation::Read(..)
            | Operation::ReadInteger { .. }
            | Operation::ReadCharacter
            | Operation::ReadText(_)
            | Operation::ReadRaw
            | Operation::Get
    );
    let Some(stream) = library
        .streams
        .get(&object)
        .filter(|stream| (stream.standard == Standard::Input) == reads)
        .copied()
    else {
        return Err(domain.error("unsupported C++ stream: expected a standard one"));
    };
    let operation = if matches!(operation, Operation::Manipulator) {
        let pointer = domain.argument(1)?;
        match library.manipulator(domain.image(), pointer) {
            Some(Call::Stream(Operation::Format { layout, set, clear })) => {
                change_format(domain, stream.state, layout, (set, clear))?;
                return Ok(domain.constant(object));
            }
            Some(Call::Stream(operation @ (Operation::Endl | Operation::Flush))) => operation,
            _ => return Err(domain.error("unsupported C++ stream manipulator")),
        }
    } else {
        operation
    };
    let none = domain.constant(u32::MAX.into());
    let none = int_result(domain, &none)?;
    if !stream.ready(domain)? {
        return Ok(if matches!(operation, Operation::Get) {
            none
        } else {
            domain.constant(object)
        });
    }
    let descriptor = stream.standard.descriptor();
    match operation {
        Operation::Text => {
            let pointer = domain.argument(1)?;
            let text = crate::eval::library::strings::string(domain, pointer, None)?;
            stream.insert(domain, text, 0)?;
        }
        Operation::String(layout) => {
            let source = domain.argument(1)?;
            let text = string(domain, source, layout)?;
            stream.insert(domain, text, 0)?;
        }
        Operation::Character => {
            let byte = character(domain, 1)?;
            stream.insert(domain, vec![byte], 0)?;
        }
        Operation::Insert | Operation::Write => {
            let (pointer, length) = (domain.argument(1)?, domain.argument(2)?);
            if length > domain.bound() as u64 {
                return Err(domain.error("C++ output exceeds model bound"));
            }
            let text = domain.read(pointer, length as usize)?;
            if matches!(operation, Operation::Insert) {
                stream.insert(domain, text, 0)?;
            } else {
                domain.output(descriptor, text)?;
            }
        }
        Operation::Integer { signed, bits } => stream.insert_integer(domain, signed, bits)?,
        Operation::Truth => {
            let value = domain.parameter(1, 8)?;
            if stream.flags(domain)? & BOOLALPHA == 0 {
                // GNU's facet inserts a `long`, the other one an unsigned number.
                let signed = matches!(stream.layout, Layout::Gnu | Layout::GnuCow);
                stream.insert_integer(domain, signed, 8)?;
            } else {
                let name = if domain.holds(&value, true)? {
                    "true"
                } else {
                    "false"
                };
                let text = name
                    .bytes()
                    .map(|byte| domain.constant(byte.into()))
                    .collect();
                stream.insert(domain, text, 0)?;
            }
        }
        Operation::Put => {
            let byte = character(domain, 1)?;
            domain.output(descriptor, vec![byte])?;
        }
        Operation::Endl => domain.output(descriptor, vec![domain.constant(b'\n'.into())])?,
        Operation::Flush => {}
        Operation::Read(layout, kind) => stream.read_string(domain, layout, kind)?,
        Operation::ReadInteger { signed, bits } => stream.read_integer(domain, signed, bits)?,
        Operation::ReadText(sized) => stream.read_text(domain, sized)?,
        Operation::ReadCharacter | Operation::ReadRaw | Operation::Get => {
            if matches!(operation, Operation::ReadCharacter) {
                stream.skip_whitespace(domain)?;
            }
            let Some(byte) = domain.input(true)? else {
                stream.mark(domain, EOF | FAIL)?;
                return Ok(if matches!(operation, Operation::Get) {
                    none
                } else {
                    domain.constant(object)
                });
            };
            if matches!(operation, Operation::Get) {
                return Ok(byte);
            }
            let destination = domain.argument(1)?;
            domain.write(destination, &[byte])?;
        }
        Operation::Manipulator
        | Operation::Format { .. }
        | Operation::Status(_)
        | Operation::SetState { .. }
        | Operation::Fill { .. }
        | Operation::Set(_) => unreachable!(),
    }
    Ok(domain.constant(object))
}

fn change_format<D: Domain>(
    domain: &mut D,
    state: u64,
    layout: Layout,
    (set, clear): (u32, u32),
) -> Result<(), D::Error> {
    let field = fields(layout).flags;
    let flags = half(domain, state, field)? & !clear | set;
    set_half(domain, state, field, flags)
}

/// Gives a stream object its virtual table, state and format. Inlined code
/// reads them.
pub(super) fn initialize<D: Domain>(
    domain: &mut D,
    object: u64,
    standard: Standard,
    layout: Layout,
) -> Result<Stream, D::Error> {
    let base = if standard == Standard::Input { 16 } else { 8 };
    let vtable = domain.allocate(64)?;
    domain.store_word(vtable, base)?;
    let functions = address(domain, vtable, 24)?;
    domain.store_word(object, functions)?;
    let state = address(domain, object, base)?;
    let fields = fields(layout);
    super::set_field(
        domain,
        state,
        if matches!(layout, Layout::Llvm) {
            16
        } else {
            8
        },
        6,
    )?;
    super::set_field(domain, state, fields.width, 0)?;
    let buffered = if standard == Standard::Error {
        UNIT_BUFFER
    } else {
        0
    };
    set_half(domain, state, fields.flags, DECIMAL | SKIP_SPACE | buffered)?;
    set_half(domain, state, fields.exceptions, 0)?;
    set_half(domain, state, STATE, 0)?;
    if matches!(layout, Layout::Llvm) {
        set_half(domain, state, fields.fill, u32::MAX)?;
    } else {
        let fill = address(domain, state, fields.fill)?;
        domain.write(fill, &[domain.constant(b' '.into()), domain.constant(1)])?;
        initialize_gnu(domain, state, standard)?;
    }
    Ok(Stream {
        standard,
        layout,
        state,
    })
}

/// The stream buffer and the character classification of a GNU stream.
fn initialize_gnu<D: Domain>(
    domain: &mut D,
    state: u64,
    standard: Standard,
) -> Result<(), D::Error> {
    if standard == Standard::Input {
        // The inlined end of an extraction looks at the characters the
        // buffer holds, so it holds one.
        let buffer = domain.allocate(40)?;
        super::set_field(domain, state, 232, buffer)?;
        super::set_field(domain, buffer, 16, buffer + 32)?;
        super::set_field(domain, buffer, 24, buffer + 33)?;
    }
    let facet = domain.allocate(320)?;
    super::set_field(domain, state, 240, facet)?;
    let mut widened = vec![domain.constant(1)];
    widened.extend((0..=255).map(|byte| domain.constant(byte)));
    let table = address(domain, facet, 56)?;
    domain.write(table, &widened)
}
