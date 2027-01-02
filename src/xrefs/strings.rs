use super::{Encoding, Kind, StringLiteral, Xref};
use crate::loader::Image;
use object::Endianness;
use rustc_hash::FxHashSet;
use std::collections::BTreeSet;
use vlk_base::text::reads_as_wide;

/// The fewest characters of a text that is listed.
const SHORTEST: usize = 4;

pub(super) fn strings(image: &Image, xrefs: &[Xref]) -> Vec<StringLiteral> {
    let mut result = Vec::new();
    for section in image
        .sections
        .iter()
        .filter(|s| s.loaded && (!s.executable || image.format == crate::target::Format::Raw))
    {
        let Some(bytes) = image.bytes_from(section.vaddr, section.size) else {
            continue;
        };
        extract(
            bytes,
            section.vaddr,
            &section.name,
            image.byte_order().unwrap_or(Endianness::Little),
            &mut result,
        );
    }
    result.sort_by_key(|literal| literal.addr);
    let bounds = bounds(image, xrefs, &result);
    if bounds.is_empty() {
        return result;
    }
    result
        .into_iter()
        .flat_map(|literal| pieces(literal, &bounds))
        .collect()
}

/// Where the literals of Rust and Go begin and end, which have no zero byte between them: at what
/// their code and the pointers in data refer to, and at the ends of those with a length beside
/// the pointer.
fn bounds(image: &Image, xrefs: &[Xref], literals: &[StringLiteral]) -> BTreeSet<u64> {
    let sized = |function: u64| {
        image
            .language_of(function)
            .is_some_and(crate::loader::language::Language::sized_strings)
    };
    let used: BTreeSet<u64> = xrefs
        .iter()
        .filter(|xref| xref.kind == Kind::Address && sized(xref.function))
        .map(|xref| xref.target)
        .collect();
    if used.is_empty() {
        return used;
    }
    let holding = |address: u64| {
        let after = literals.partition_point(|literal| literal.addr <= address);
        let near = literals[..after].iter().rev().take(2);
        near.map(StringLiteral::range)
            .find(|range| range.contains(&address))
    };
    let mut bounds = BTreeSet::new();
    let word = u64::from(crate::arch::pointer_bytes(image.isa));
    let read = |address: u64, size: u64| Some(image.value(image.read_vaddr(address, size)?));
    for section in &image.sections {
        if !section.loaded || section.executable {
            continue;
        }
        let end = section
            .vaddr
            .saturating_add(section.size.min(section.file_size));
        for slot in (section.vaddr.next_multiple_of(word)..end).step_by(word as usize) {
            let Some(target) = read(slot, word) else {
                continue;
            };
            if image.relocated.complete && !image.relocated.pointed.contains(&target) {
                continue;
            }
            let Some(text) = holding(target) else {
                continue;
            };
            let next = read(slot.saturating_add(word), word);
            let length = next.filter(|length| (1..=text.end - target).contains(length));
            // Without relocations, a number that stands alone may look like a pointer.
            if length.is_some()
                || image.relocated.complete
                || next.is_some_and(|next| holding(next).is_some())
            {
                bounds.extend([target, target + length.unwrap_or(0)]);
            }
        }
    }
    // A table of distances from itself, which a choice between literals reads.
    for &table in &used {
        let mut targets = (0..).map_while(|entry| {
            let distance = read(table.checked_add(entry * 4)?, 4)? as u32 as i32;
            let target = table.checked_add_signed(distance.into())?;
            holding(target).is_some().then_some(target)
        });
        if let (Some(first), Some(second)) = (targets.next(), targets.next()) {
            bounds.extend([first, second]);
            bounds.extend(targets);
        }
    }
    bounds.extend(used);
    bounds
}

/// The parts of `literal` between the bounds in it.
fn pieces(literal: StringLiteral, bounds: &BTreeSet<u64>) -> impl Iterator<Item = StringLiteral> {
    let range = literal.range();
    let narrow = matches!(literal.encoding, Encoding::Ascii | Encoding::Utf8);
    let inside = (narrow && literal.bytes > 1).then(|| bounds.range(range.start + 1..range.end));
    let mut ends: Vec<usize> = inside
        .into_iter()
        .flatten()
        .map(|bound| (bound - range.start) as usize)
        .filter(|end| literal.text.is_char_boundary(*end))
        .collect();
    ends.push(literal.bytes);
    let whole = ends.len() == 1;
    let mut start = 0;
    ends.into_iter().filter_map(move |end| {
        let piece = std::mem::replace(&mut start, end)..end;
        if whole {
            return Some(literal.clone());
        }
        let text = &literal.text[piece.clone()];
        (text.chars().count() >= SHORTEST).then(|| StringLiteral {
            addr: literal.addr + piece.start as u64,
            section: literal.section.clone(),
            encoding: narrow_encoding(text),
            text: text.to_owned(),
            bytes: piece.len(),
        })
    })
}

fn narrow_encoding(text: &str) -> Encoding {
    if text.is_ascii() {
        Encoding::Ascii
    } else {
        Encoding::Utf8
    }
}

pub(super) fn at(image: &Image, address: u64) -> Option<String> {
    let section = image.sections.iter().find(|section| {
        section.loaded
            && (!section.executable || image.format == crate::target::Format::Raw)
            && address >= section.vaddr
            && address < section.vaddr.saturating_add(section.size)
    })?;
    let bytes = image.bytes_from(section.vaddr, section.size)?;
    at_bytes(
        bytes,
        section.vaddr,
        address,
        &section.name,
        image.byte_order().unwrap_or(Endianness::Little),
    )
}

/// The text that begins at `address`, whole unless it is very long.
pub(crate) fn whole_at(image: &Image, address: u64) -> Option<String> {
    const LONGEST: u64 = 4096;
    let section = image
        .section_at(address)
        .filter(|section| !section.executable)?;
    let before = address
        .checked_sub(1)
        .filter(|before| *before >= section.vaddr);
    let before = before.and_then(|before| image.read_vaddr(before, 1));
    if before.is_some_and(|before| textual(before[0])) {
        return None;
    }
    let left = section.vaddr.saturating_add(section.size) - address;
    let bytes = image.bytes_from(address, left.min(LONGEST))?;
    let end = bytes.iter().position(|byte| !textual(*byte));
    let bytes = match end {
        Some(end) if end >= SHORTEST => &bytes[..end],
        Some(1) if bytes.get(1) == Some(&0) => bytes,
        None => bytes,
        _ => return None,
    };
    let order = image.byte_order().unwrap_or(Endianness::Little);
    let mut literals = Vec::new();
    extract(bytes, address, &section.name, order, &mut literals);
    let literal = literals
        .into_iter()
        .find(|literal| literal.addr == address)?;
    Some(literal.text)
}

fn textual(byte: u8) -> bool {
    byte >= 0x20 || matches!(byte, b'\n' | b'\r' | b'\t')
}

pub(super) fn at_bytes(
    bytes: &[u8],
    base: u64,
    address: u64,
    section: &str,
    order: Endianness,
) -> Option<String> {
    const WINDOW: usize = 200;

    let relative = address.checked_sub(base)?;
    let offset = usize::try_from(relative).ok()?;
    if offset >= bytes.len() {
        return None;
    }
    if offset != 0 && bytes.get(offset - 1).is_some_and(|byte| textual(*byte)) {
        return None;
    }
    let end = offset.saturating_add(WINDOW).min(bytes.len());
    let bytes = bytes.get(offset..end)?;
    let mut literals = Vec::new();
    extract(bytes, address, section, order, &mut literals);
    literals
        .into_iter()
        .find(|literal| literal.addr == address)
        .map(|literal| literal.text)
}

pub(super) fn extract(
    bytes: &[u8],
    base: u64,
    section: &str,
    order: Endianness,
    result: &mut Vec<StringLiteral>,
) {
    let (wide, unit_at): (_, fn([u8; 2]) -> u16) = match order {
        Endianness::Little => (Encoding::Utf16le, u16::from_le_bytes),
        Endianness::Big => (Encoding::Utf16be, u16::from_be_bytes),
    };
    let first = result.len();
    let mut add = |start: usize, end: usize, encoding: Encoding, text: String| {
        if text.chars().count() < SHORTEST
            || !text
                .chars()
                .all(|c| !c.is_control() || matches!(c, '\n' | '\r' | '\t'))
            || encoding == wide
                && (!reads_as_wide(&text)
                    || packs_narrow_strings(&bytes[start..end])
                    || start % 2 == 1 && !text.contains(|c: char| c.is_ascii_graphic()))
        {
            return;
        }
        let Some(addr) = base.checked_add(start as u64) else {
            return;
        };
        result.push(StringLiteral {
            addr,
            section: section.to_owned(),
            encoding,
            text,
            bytes: end - start,
        });
    };
    let mut utf8 = |mut start: usize, end: usize| {
        while start < end {
            match std::str::from_utf8(&bytes[start..end]) {
                Ok(text) => {
                    add(start, end, narrow_encoding(text), text.to_owned());
                    break;
                }
                Err(error) => {
                    let valid_end = start.saturating_add(error.valid_up_to());
                    if valid_end > start
                        && let Ok(text) = std::str::from_utf8(&bytes[start..valid_end])
                    {
                        add(start, valid_end, narrow_encoding(text), text.to_owned());
                    }
                    start = valid_end.saturating_add(error.error_len().unwrap_or(1));
                }
            }
        }
    };
    let mut start = 0;
    for (at, byte) in bytes.iter().enumerate() {
        if textual(*byte) {
            continue;
        }
        utf8(start, at);
        start = at + 1;
    }
    utf8(start, bytes.len());
    // Both alignments are needed for packed data.
    for alignment in 0..2 {
        let mut start = alignment;
        let mut units = Vec::new();
        for at in (alignment..bytes.len().saturating_sub(1)).step_by(2) {
            let unit = unit_at([bytes[at], bytes[at + 1]]);
            if unit != 0 && !(unit < 0x20 && !matches!(unit, 9 | 10 | 13)) {
                units.push(unit);
                continue;
            }
            if unit == 0
                && let Ok(text) = String::from_utf16(&units)
            {
                add(start, at, wide, text);
            }
            units.clear();
            start = at + 2;
        }
        if let Ok(text) = String::from_utf16(&units) {
            add(
                start,
                start.saturating_add(units.len().saturating_mul(2)),
                wide,
                text,
            );
        }
    }
    let found = &result[first..];
    let (narrow, others) = found.split_at(found.partition_point(|text| text.encoding != wide));
    // Each alignment is in the order of the addresses.
    let (even, odd) =
        others.split_at(others.partition_point(|text| (text.addr - base).is_multiple_of(2)));
    let mistaken: FxHashSet<u64> = even
        .iter()
        .map(|text| (text, odd))
        .chain(odd.iter().map(|text| (text, even)))
        .filter(|(text, shifted)| {
            let covers = |other: &StringLiteral| {
                let end = other.range().end;
                let shared = end.min(text.range().end) - other.addr.max(text.addr);
                // A narrow text ended by a NUL holds no start of a wide one.
                let starts = text.addr >= other.addr && shared >= 2;
                starts && bytes.get((end - base) as usize) == Some(&0)
                    || shared * 2 > text.bytes as u64
            };
            let latin = |text: &StringLiteral| text.text.chars().filter(char::is_ascii).count();
            overlapping(narrow, text).any(covers)
                || overlapping(shifted, text).any(|other| latin(other) > latin(text))
        })
        .map(|(text, _)| text.addr)
        .collect();
    let mut at = 0;
    result.retain(|literal| {
        at += 1;
        at <= first || literal.encoding != wide || !mistaken.contains(&literal.addr)
    });
}

/// The texts of `sorted` that share bytes with `text`.
fn overlapping<'a>(
    sorted: &'a [StringLiteral],
    text: &StringLiteral,
) -> impl Iterator<Item = &'a StringLiteral> {
    let range = text.range();
    let first = sorted.partition_point(|other| other.range().end <= range.start);
    sorted[first..]
        .iter()
        .take_while(move |other| other.addr < range.end)
}

/// Whether `bytes`, taken for wide text, are ASCII strings one after the other, each ended by a
/// NUL. The last may be cut off. Wide text in ASCII has a NUL beside every character.
fn packs_narrow_strings(bytes: &[u8]) -> bool {
    let ascii = |byte: &u8| matches!(byte, 0 | b'\t' | b'\n' | b'\r' | b' '..=b'~');
    let mut texts = bytes.split(|byte| *byte == 0);
    texts.next_back();
    bytes.contains(&0) && bytes.iter().all(ascii) && texts.all(|text| text.len() != 1)
}
