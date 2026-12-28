use super::{Encoding, StringLiteral};
use crate::loader::Image;
use object::Endianness;

pub(super) fn strings(image: &Image) -> Vec<StringLiteral> {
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
    result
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
    const SHORTEST: usize = 4;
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
    let narrow_encoding = |text: &str| {
        if text.is_ascii() {
            Encoding::Ascii
        } else {
            Encoding::Utf8
        }
    };
    let first = result.len();
    let mut add = |start: usize, end: usize, encoding: Encoding, text: String| {
        if text.chars().count() < 4
            || !text
                .chars()
                .all(|c| !c.is_control() || matches!(c, '\n' | '\r' | '\t'))
            || encoding == wide && packs_narrow_strings(&bytes[start..end])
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
            if let Ok(text) = String::from_utf16(&units) {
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
    // Bytes that a narrow string ended by a NUL holds are not the first unit of a wide one.
    let narrow: Vec<(u64, u64)> = result[first..]
        .iter()
        .filter(|literal| {
            literal.encoding != wide
                && usize::try_from(literal.addr - base)
                    .ok()
                    .and_then(|start| bytes.get(start + literal.bytes))
                    == Some(&0)
        })
        .map(|literal| {
            (
                literal.addr,
                literal.addr.saturating_add(literal.bytes as u64),
            )
        })
        .collect();
    let inside = |addr: u64| {
        let after = narrow.partition_point(|(start, _)| *start <= addr);
        after
            .checked_sub(1)
            .is_some_and(|last| addr.saturating_add(1) < narrow[last].1)
    };
    let mut at = 0;
    result.retain(|literal| {
        at += 1;
        at <= first || literal.encoding != wide || !inside(literal.addr)
    });
}

/// Whether `bytes`, taken for wide text, are ASCII strings one after the other, each ended by a
/// NUL. The last may be cut off. Wide text in ASCII has a NUL beside every character.
fn packs_narrow_strings(bytes: &[u8]) -> bool {
    let ascii = |byte: &u8| matches!(byte, 0 | b'\t' | b'\n' | b'\r' | b' '..=b'~');
    let mut texts = bytes.split(|byte| *byte == 0);
    texts.next_back();
    bytes.contains(&0) && bytes.iter().all(ascii) && texts.all(|text| text.len() != 1)
}
