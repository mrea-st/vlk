//! `std::string` in the layouts of the libraries.

use super::{
    Layout, address, character, field, indirect_result_argument_offset, int_result, set_field,
};
use crate::eval::domain::Domain;
use vlk_ir::ir::{BinOp, Cond};

/// How parameters give characters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Characters {
    /// A pointer to text that a zero ends.
    Text,
    /// A pointer and a count.
    Counted,
    String,
    /// A string and where the part begins that is meant.
    Tail,
    /// A string, where the part begins and its length.
    Part,
    /// A count and a character.
    Repeated,
    One,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Search {
    First,
    Last,
    /// A character that is, or is not, one of the pattern's.
    Set {
        within: bool,
        last: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::eval) enum Operation {
    Construct(Option<Characters>),
    ConstructMove,
    Substring,
    Size,
    Empty,
    Capacity,
    Data,
    End,
    Index,
    At,
    Front,
    Back,
    Clear,
    /// A request that the library may ignore.
    Keep,
    Reserve,
    /// Whether the character to fill with is given.
    Resize(bool),
    PopBack,
    Erase,
    Assign(Characters),
    AssignMove,
    Append(Characters),
    Insert(Characters),
    Replace(Characters),
    Mutate,
    Find(Search, Characters),
    Compare {
        part: bool,
        with: Characters,
    },
    Equal(Characters),
    Create,
    LocalData,
    StoredPointer,
    SetPointer,
    SetLength,
    SetCapacity,
    CopyCharacters,
    CreateShared,
    Leak,
    SharedData,
    SetSharedLength,
}

fn string_equal<D: Domain>(
    domain: &mut D,
    left: &[D::Value],
    right: &[D::Value],
) -> Result<D::Value, D::Error> {
    let zero = domain.constant(0);
    if left.len() != right.len() {
        return Ok(zero);
    }
    let mut equal = domain.constant(1);
    for (left, right) in left.iter().zip(right) {
        equal = domain.choose((Cond::Eq, left, right), &equal, &zero)?;
    }
    Ok(equal)
}

fn compare<D: Domain>(
    domain: &mut D,
    left: &[D::Value],
    right: &[D::Value],
    layout: Layout,
) -> Result<D::Value, D::Error> {
    for (left, right) in left.iter().zip(right) {
        if !domain.same(left, right)? {
            let difference = domain.binary(BinOp::Sub, left, right)?;
            return domain.low(&difference, 32);
        }
    }
    let difference = left.len() as i32 - right.len() as i32;
    let difference = if matches!(layout, Layout::Gnu | Layout::GnuCow) {
        difference
    } else {
        difference.signum()
    };
    Ok(domain.constant(u64::from(difference as u32)))
}

pub(super) fn text<D: Domain>(domain: &mut D, pointer: u64) -> Result<Vec<D::Value>, D::Error> {
    let mut bytes = Vec::new();
    for offset in 0..domain.bound() {
        let location = address(domain, pointer, offset as u64)?;
        let byte = domain.load(location, 1)?;
        if domain.equal(&byte, 0)? {
            return Ok(bytes);
        }
        bytes.push(byte);
    }
    Err(domain.error("C++ string exceeds model bound"))
}

fn object_layout<D: Domain>(domain: &D, layout: Layout) -> Layout {
    if matches!(layout, Layout::Llvm) && super::follows_apple(domain.image()) {
        Layout::LlvmAlternate
    } else {
        layout
    }
}

fn string_parts<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
) -> Result<(u64, usize), D::Error> {
    let layout = object_layout(domain, layout);
    let (pointer, length) = match layout {
        Layout::Gnu => {
            let data_pointer = domain.word(object)?;
            let string_length = field(domain, object, 8)?;
            (data_pointer, string_length)
        }
        Layout::GnuCow => {
            let pointer = domain.word(object)?;
            let Some(header) = pointer.checked_sub(24) else {
                return Err(domain.error("invalid old GNU string pointer"));
            };
            let string_length = domain.word(header)?;
            (pointer, string_length)
        }
        Layout::LlvmAlternate => {
            let header_address = address(domain, object, 23)?;
            let header = domain.byte(header_address)?;
            if header & 128 == 0 {
                if header > 22 {
                    return Err(domain.error("invalid libc++ short string size"));
                }
                (object, header)
            } else {
                let data_pointer = domain.word(object)?;
                let string_length = field(domain, object, 8)?;
                (data_pointer, string_length)
            }
        }
        Layout::Llvm => {
            let header = domain.byte(object)?;
            if header & 1 == 0 {
                if header >> 1 > 22 {
                    return Err(domain.error("invalid libc++ short string size"));
                }
                let inline_data = address(domain, object, 1)?;
                (inline_data, header >> 1)
            } else {
                let data_pointer = field(domain, object, 16)?;
                let length = field(domain, object, 8)?;
                (data_pointer, length)
            }
        }
    };
    if length > domain.bound() as u64 {
        return Err(domain.error("C++ string exceeds model bound"));
    }
    Ok((pointer, length as usize))
}

pub(super) fn string<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
) -> Result<Vec<D::Value>, D::Error> {
    let (pointer, length) = string_parts(domain, object, layout)?;
    domain.read(pointer, length)
}

/// Makes a string of memory that holds none, with room for `capacity`
/// characters.
/// Makes a string of memory that holds none, with room for `capacity`
/// characters.
fn construct<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
    mut bytes: Vec<D::Value>,
    capacity: usize,
) -> Result<(), D::Error> {
    let length = bytes.len();
    if length > domain.bound() {
        return Err(domain.error("C++ input exceeds model bound"));
    }
    bytes.push(domain.constant(0));
    let capacity = capacity.max(length);
    let pointer = match object_layout(domain, layout) {
        Layout::Gnu => {
            let field = address(domain, object, 16)?;
            let pointer = if capacity <= 15 {
                field
            } else {
                let pointer = domain.allocate(capacity as u64 + 1)?;
                domain.store_word(field, capacity as u64)?;
                pointer
            };
            domain.store_word(object, pointer)?;
            set_field(domain, object, 8, length as u64)?;
            pointer
        }
        Layout::GnuCow => {
            let allocation = domain.allocate(capacity as u64 + 25)?;
            let pointer = address(domain, allocation, 24)?;
            domain.store_word(allocation, length as u64)?;
            set_field(domain, allocation, 8, capacity as u64)?;
            set_field(domain, allocation, 16, 0)?;
            domain.store_word(object, pointer)?;
            pointer
        }
        Layout::LlvmAlternate if capacity <= 22 => {
            domain.write(
                address(domain, object, 23)?,
                &[domain.constant(length as u64)],
            )?;
            object
        }
        Layout::LlvmAlternate => {
            let size = (capacity + 1).next_multiple_of(16);
            let pointer = domain.allocate(size as u64)?;
            domain.store_word(object, pointer)?;
            set_field(domain, object, 8, length as u64)?;
            set_field(domain, object, 16, size as u64 | (1 << 63))?;
            pointer
        }
        Layout::Llvm if capacity <= 22 => {
            domain.write(object, &[domain.constant((length * 2) as u64)])?;
            address(domain, object, 1)?
        }
        Layout::Llvm => {
            let size = (capacity + 1).next_multiple_of(16);
            let pointer = domain.allocate(size as u64)?;
            domain.store_word(object, size as u64 | 1)?;
            set_field(domain, object, 8, length as u64)?;
            set_field(domain, object, 16, pointer)?;
            pointer
        }
    };
    domain.write(pointer, &bytes)
}

/// Gives a string new characters, in the storage it has where they fit.
/// Gives a string new characters, in the storage it has where they fit.
pub(super) fn assign<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
    bytes: Vec<D::Value>,
) -> Result<(), D::Error> {
    end_with(domain, object, layout, 0, bytes)
}

/// Gives a string new characters from `start` on, in the storage it has where
/// they fit.
fn end_with<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
    start: usize,
    mut bytes: Vec<D::Value>,
) -> Result<(), D::Error> {
    let length = start + bytes.len();
    if length > domain.bound() {
        return Err(domain.error("C++ string exceeds model bound"));
    }
    let (pointer, _) = string_parts(domain, object, layout)?;
    let capacity = string_capacity(domain, object, layout, pointer)?;
    if length as u64 > capacity {
        let doubled = capacity.saturating_mul(2).min(domain.bound() as u64);
        let mut all = domain.read(pointer, start)?;
        all.append(&mut bytes);
        return construct(domain, object, layout, all, doubled as usize);
    }
    match object_layout(domain, layout) {
        Layout::GnuCow => domain.store_word(pointer - 24, length as u64)?,
        Layout::LlvmAlternate if pointer == object => domain.write(
            address(domain, object, 23)?,
            &[domain.constant(length as u64)],
        )?,
        Layout::Llvm if pointer == object + 1 => {
            domain.write(object, &[domain.constant((length * 2) as u64)])?;
        }
        Layout::Gnu | Layout::LlvmAlternate | Layout::Llvm => {
            set_field(domain, object, 8, length as u64)?;
        }
    }
    bytes.push(domain.constant(0));
    let end = address(domain, pointer, start as u64)?;
    domain.write(end, &bytes)
}

fn slice<'bytes, D: Domain>(
    domain: &D,
    bytes: &'bytes [D::Value],
    position: u64,
    count: u64,
) -> Result<&'bytes [D::Value], D::Error> {
    if position > bytes.len() as u64 {
        return Err(domain.error("C++ string position out of range"));
    }
    let start = position as usize;
    let length = count.min((bytes.len() - start) as u64) as usize;
    Ok(&bytes[start..start + length])
}

/// The number of characters a string can hold where it is. The storage that
/// old GNU strings share holds none.
/// The number of characters a string can hold where it is. The storage that
/// old GNU strings share holds none.
fn string_capacity<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
    pointer: u64,
) -> Result<u64, D::Error> {
    let size = match object_layout(domain, layout) {
        Layout::Gnu => {
            let field = address(domain, object, 16)?;
            return if pointer == field {
                Ok(15)
            } else {
                domain.word(field)
            };
        }
        Layout::GnuCow => {
            let header = pointer
                .checked_sub(24)
                .ok_or_else(|| domain.error("invalid old GNU string pointer"))?;
            let shared = field(domain, header, 16)? as i32 > 0;
            return if shared {
                Ok(0)
            } else {
                field(domain, header, 8)
            };
        }
        Layout::LlvmAlternate if pointer == object => return Ok(22),
        Layout::LlvmAlternate => field(domain, object, 16)? & !(1 << 63),
        Layout::Llvm if pointer == address(domain, object, 1)? => return Ok(22),
        Layout::Llvm => domain.word(object)? & !1,
    };
    size.checked_sub(1)
        .ok_or_else(|| domain.error("invalid libc++ string capacity"))
}

/// Replaces up to `removed` characters from `position` on.
fn splice<D: Domain>(
    domain: &mut D,
    object: u64,
    layout: Layout,
    (position, removed): (u64, u64),
    mut added: Vec<D::Value>,
) -> Result<(), D::Error> {
    let (pointer, length) = string_parts(domain, object, layout)?;
    let Some(after) = (length as u64).checked_sub(position) else {
        return Err(domain.error("C++ string position out of range"));
    };
    let kept = after - removed.min(after);
    let rest = address(domain, pointer, length as u64 - kept)?;
    added.append(&mut domain.read(rest, kept as usize)?);
    end_with(domain, object, layout, position as usize, added)
}

fn bounded<D: Domain>(domain: &D, count: u64) -> Result<usize, D::Error> {
    if count > domain.bound() as u64 {
        return Err(domain.error("C++ string exceeds model bound"));
    }
    Ok(count as usize)
}

/// The characters that the parameters from `index` on give.
fn characters<D: Domain>(
    domain: &mut D,
    layout: Layout,
    kind: Characters,
    index: usize,
) -> Result<Vec<D::Value>, D::Error> {
    if matches!(kind, Characters::One) {
        return Ok(vec![character(domain, index)?]);
    }
    let first = domain.argument(index)?;
    match kind {
        Characters::Text => text(domain, first),
        Characters::Counted => {
            let count = domain.argument(index + 1)?;
            let count = bounded(domain, count)?;
            domain.read(first, count)
        }
        Characters::String => string(domain, first, layout),
        Characters::Tail | Characters::Part => {
            let bytes = string(domain, first, layout)?;
            let position = domain.argument(index + 1)?;
            let count = match kind {
                Characters::Part => domain.argument(index + 2)?,
                _ => u64::MAX,
            };
            Ok(slice(domain, &bytes, position, count)?.to_vec())
        }
        Characters::Repeated => {
            let byte = character(domain, index + 1)?;
            Ok(vec![byte; bounded(domain, first)?])
        }
        Characters::One => unreachable!(),
    }
}

/// Finds a pattern that begins at `position` or after it, or for a search
/// from the end at `position` or before it.
fn find<D: Domain>(
    domain: &mut D,
    haystack: &[D::Value],
    pattern: &[D::Value],
    position: u64,
    search: Search,
) -> Result<u64, D::Error> {
    let width = match search {
        Search::Set { .. } => 1,
        Search::First | Search::Last => pattern.len(),
    };
    let Some(last) = haystack.len().checked_sub(width) else {
        return Ok(u64::MAX);
    };
    let backwards = matches!(search, Search::Last | Search::Set { last: true, .. });
    let mut starts = if backwards {
        0..position.min(last as u64) as usize + 1
    } else {
        position.min(last as u64 + 1) as usize..last + 1
    };
    while let Some(start) = if backwards {
        starts.next_back()
    } else {
        starts.next()
    } {
        domain.tick()?;
        let found = match search {
            Search::First | Search::Last => {
                let mut matched = true;
                for (left, right) in haystack[start..].iter().zip(pattern) {
                    if !domain.same(left, right)? {
                        matched = false;
                        break;
                    }
                }
                matched
            }
            Search::Set { within, .. } => {
                let mut member = false;
                for candidate in pattern {
                    if domain.same(&haystack[start], candidate)? {
                        member = true;
                        break;
                    }
                }
                member == within
            }
        };
        if found {
            return Ok(start as u64);
        }
    }
    Ok(u64::MAX)
}

pub(super) fn execute<D: Domain>(
    domain: &mut D,
    layout: Layout,
    operation: Operation,
    object: u64,
) -> Result<D::Value, D::Error> {
    let result = match operation {
        Operation::Construct(kind) => {
            let bytes = match kind {
                Some(kind) => characters(domain, layout, kind, 1)?,
                None => Vec::new(),
            };
            construct(domain, object, layout, bytes, 0)?;
            object
        }
        Operation::ConstructMove => {
            let source = domain.argument(1)?;
            let bytes = string(domain, source, layout)?;
            construct(domain, object, layout, bytes, 0)?;
            assign(domain, source, layout, Vec::new())?;
            object
        }
        Operation::Substring => {
            let destination = domain.indirect_result()?;
            let first = indirect_result_argument_offset(domain);
            let bytes = characters(domain, layout, Characters::Part, first)?;
            construct(domain, destination, layout, bytes, 0)?;
            destination
        }
        Operation::Size => string_parts(domain, object, layout)?.1 as u64,
        Operation::Empty => u64::from(string_parts(domain, object, layout)?.1 == 0),
        Operation::Capacity => {
            let (pointer, _) = string_parts(domain, object, layout)?;
            string_capacity(domain, object, layout, pointer)?
        }
        Operation::Data
        | Operation::End
        | Operation::Index
        | Operation::At
        | Operation::Front
        | Operation::Back => {
            let (pointer, length) = string_parts(domain, object, layout)?;
            let length = length as u64;
            // An index may name the zero after the last character.
            let (position, end) = match operation {
                Operation::Index => (domain.argument(1)?, length + 1),
                Operation::At => (domain.argument(1)?, length),
                Operation::Front => (0, length),
                Operation::Back => (length.wrapping_sub(1), length),
                Operation::End => (length, length + 1),
                _ => (0, length + 1),
            };
            if position >= end {
                return Err(domain.error("C++ string index out of range"));
            }
            address(domain, pointer, position)?
        }
        Operation::Clear => {
            assign(domain, object, layout, Vec::new())?;
            0
        }
        Operation::Keep => 0,
        Operation::Reserve => {
            let requested = domain.argument(1)?;
            let requested = bounded(domain, requested)?;
            let (pointer, length) = string_parts(domain, object, layout)?;
            if requested as u64 > string_capacity(domain, object, layout, pointer)? {
                let bytes = domain.read(pointer, length)?;
                construct(domain, object, layout, bytes, requested)?;
            }
            0
        }
        Operation::Resize(filled) => {
            let length = domain.argument(1)?;
            let length = bounded(domain, length)?;
            let fill = if filled {
                character(domain, 2)?
            } else {
                domain.constant(0)
            };
            let mut bytes = string(domain, object, layout)?;
            bytes.resize(length, fill);
            assign(domain, object, layout, bytes)?;
            0
        }
        Operation::PopBack => {
            let (_, length) = string_parts(domain, object, layout)?;
            let Some(last) = length.checked_sub(1) else {
                return Err(domain.error("C++ string index out of range"));
            };
            end_with(domain, object, layout, last, Vec::new())?;
            0
        }
        Operation::Erase => {
            let (position, count) = (domain.argument(1)?, domain.argument(2)?);
            splice(domain, object, layout, (position, count), Vec::new())?;
            object
        }
        Operation::Assign(kind) => {
            let bytes = characters(domain, layout, kind, 1)?;
            assign(domain, object, layout, bytes)?;
            object
        }
        Operation::AssignMove => {
            let source = domain.argument(1)?;
            let bytes = string(domain, source, layout)?;
            assign(domain, object, layout, bytes)?;
            if source != object {
                assign(domain, source, layout, Vec::new())?;
            }
            object
        }
        Operation::Append(kind) => {
            let added = characters(domain, layout, kind, 1)?;
            let (_, length) = string_parts(domain, object, layout)?;
            splice(domain, object, layout, (length as u64, 0), added)?;
            object
        }
        Operation::Insert(kind) => {
            let position = domain.argument(1)?;
            let added = characters(domain, layout, kind, 2)?;
            splice(domain, object, layout, (position, 0), added)?;
            object
        }
        Operation::Replace(kind) => {
            let (position, count) = (domain.argument(1)?, domain.argument(2)?);
            let added = characters(domain, layout, kind, 3)?;
            splice(domain, object, layout, (position, count), added)?;
            object
        }
        // Without a source the caller writes the new characters itself.
        Operation::Mutate => {
            let (position, count) = (domain.argument(1)?, domain.argument(2)?);
            let added = if domain.argument(3)? == 0 {
                let length = domain.argument(4)?;
                vec![domain.constant(0); bounded(domain, length)?]
            } else {
                characters(domain, layout, Characters::Counted, 3)?
            };
            splice(domain, object, layout, (position, count), added)?;
            object
        }
        Operation::Find(search, kind) => {
            let haystack = string(domain, object, layout)?;
            let position = domain.argument(2)?;
            let pattern = if matches!(kind, Characters::Counted) {
                let (start, count) = (domain.argument(1)?, domain.argument(3)?);
                let count = bounded(domain, count)?;
                domain.read(start, count)?
            } else {
                characters(domain, layout, kind, 1)?
            };
            find(domain, &haystack, &pattern, position, search)?
        }
        Operation::Compare { part, with } => {
            let mut left = string(domain, object, layout)?;
            if part {
                let (position, count) = (domain.argument(1)?, domain.argument(2)?);
                left = slice(domain, &left, position, count)?.to_vec();
            }
            let right = characters(domain, layout, with, if part { 3 } else { 1 })?;
            let order = compare(domain, &left, &right, layout)?;
            return int_result(domain, &order);
        }
        Operation::Equal(kind) => {
            let left = string(domain, object, layout)?;
            let right = characters(domain, layout, kind, 1)?;
            return string_equal(domain, &left, &right);
        }
        Operation::Create => create(domain)?,
        // A short string keeps its characters in the object, after the
        // pointer and the length; an allocated one its capacity there.
        Operation::LocalData => address(domain, object, 16)?,
        Operation::SetCapacity => {
            let capacity = domain.argument(1)?;
            set_field(domain, object, 16, capacity)?;
            0
        }
        Operation::StoredPointer => domain.word(object)?,
        Operation::SetPointer => {
            let characters = domain.argument(1)?;
            domain.store_word(object, characters)?;
            0
        }
        Operation::SetLength => {
            let length = domain.argument(1)?;
            let data = domain.word(object)?;
            set_field(domain, object, 8, length)?;
            let terminator = address(domain, data, length)?;
            domain.write(terminator, &[domain.constant(0)])?;
            0
        }
        Operation::CopyCharacters => {
            let (start, end) = (domain.argument(1)?, domain.argument(2)?);
            let Some(count) = end.checked_sub(start) else {
                return Err(domain.error("invalid GNU string range"));
            };
            let count = bounded(domain, count)?;
            let bytes = domain.read(start, count)?;
            domain.write(object, &bytes)?;
            0
        }
        Operation::CreateShared => create_shared(domain, object)?,
        Operation::Leak => {
            let pointer = domain.word(object)?;
            let header = pointer
                .checked_sub(24)
                .ok_or_else(|| domain.error("invalid old GNU string pointer"))?;
            set_field(domain, header, 16, u64::MAX)?;
            pointer
        }
        // The characters follow the 24-byte header the string points past.
        Operation::SharedData => address(domain, object, 24)?,
        Operation::SetSharedLength => {
            let length = domain.argument(1)?;
            let data = address(domain, object, 24)?;
            domain.store_word(object, length)?;
            set_field(domain, object, 16, 0)?;
            let terminator = address(domain, data, length)?;
            domain.write(terminator, &[domain.constant(0)])?;
            0
        }
    };
    Ok(domain.constant(result))
}

/// Allocates character storage for a string, growing the requested capacity
/// the way the library does, and stores the capacity actually used.
/// Allocates character storage for a string, growing the requested capacity
/// the way the library does, and stores the capacity actually used.
fn create<D: Domain>(domain: &mut D) -> Result<u64, D::Error> {
    let capacity_pointer = domain.argument(1)?;
    let capacity = domain.word(capacity_pointer)?;
    let old_capacity = domain.argument(2)?;
    let Some(double) = old_capacity.checked_mul(2) else {
        return Err(domain.error("C++ string capacity overflows"));
    };
    let capacity = if capacity > old_capacity && capacity < double {
        double
    } else {
        capacity
    };
    if capacity > domain.bound() as u64 {
        return Err(domain.error("C++ string capacity exceeds model bound"));
    }
    domain.store_word(capacity_pointer, capacity)?;
    domain.allocate(capacity + 1)
}

fn create_shared<D: Domain>(domain: &mut D, requested: u64) -> Result<u64, D::Error> {
    let old_capacity = domain.argument(1)?;
    let capacity = requested.max(old_capacity);
    if capacity > domain.bound() as u64 {
        return Err(domain.error("C++ string capacity exceeds model bound"));
    }
    let Some(allocation_size) = capacity.checked_add(25) else {
        return Err(domain.error("C++ string allocation size overflows"));
    };
    let allocation = domain.allocate(allocation_size)?;
    domain.store_word(allocation, 0)?;
    set_field(domain, allocation, 8, capacity)?;
    set_field(domain, allocation, 16, 0)?;
    Ok(allocation)
}
