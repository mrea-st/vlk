//! Swift type metadata: the nominal type descriptors the `__swift5_types`
//! section lists, which name each type with its module, its metadata
//! accessor and its field descriptor. The names follow the text the
//! runtime's own demangling gives the symbols of those entities, so a
//! stripped binary reads as one with its symbols.

use vlk_base::target::Format;

use super::{Image, NameSource, upsert};

/// Context descriptor kinds.
const MODULE: u32 = 0;
const CLASS: u32 = 16;
const ENUM: u32 = 18;

/// How far a chain of parents may go: deeper nesting is malformed.
const MAX_DEPTH: usize = 16;

/// How many types one image may list.
const MAX_TYPES: u64 = 1 << 20;

pub(crate) fn read(image: &mut Image) {
    let section_name = match image.format {
        Format::MachO => "__swift5_types",
        Format::Elf | Format::Pe | Format::Coff => "swift5_types",
        _ => return,
    };
    let Some((base, size)) = image
        .sections
        .iter()
        .find(|section| section.name == section_name)
        .map(|section| (section.vaddr, section.size))
    else {
        return;
    };
    let mut functions = Vec::new();
    let mut data = Vec::new();
    for slot in (0..(size / 4).min(MAX_TYPES)).map(|index| base + index * 4) {
        let Some(entry) = relative(image, slot) else {
            continue;
        };
        // The low bits say whether the entry points at the descriptor or
        // at a pointer to it.
        let descriptor = match entry & 3 {
            0 => entry,
            1 => match pointer(image, entry & !3) {
                Some(descriptor) => descriptor,
                None => continue,
            },
            _ => continue,
        };
        let Some(name) = qualified_name(image, descriptor, 0) else {
            continue;
        };
        data.push((descriptor, format!("nominal type descriptor for {name}")));
        if let Some(accessor) = relative(image, descriptor + 12).filter(|address| *address != 0) {
            functions.push((accessor, format!("type metadata accessor for {name}")));
        }
        if let Some(fields) = relative(image, descriptor + 16).filter(|address| *address != 0) {
            data.push((
                fields,
                format!("reflection metadata field descriptor {name}"),
            ));
        }
    }
    for (address, name) in functions {
        if image
            .section_at(address)
            .is_some_and(|section| section.executable)
        {
            upsert(
                &mut image.functions,
                address,
                Some(name),
                None,
                NameSource::Swift,
            );
        }
    }
    for (address, name) in data {
        image.data_symbols.entry(address).or_insert(name);
    }
}

/// The name of the type the descriptor at `address` describes, after the
/// names of the types and module it is nested in.
fn qualified_name(image: &Image, address: u64, depth: usize) -> Option<String> {
    if depth > MAX_DEPTH {
        return None;
    }
    let flags = word(image, address)?;
    let kind = flags & 0x1f;
    if !(kind == MODULE || (CLASS..=ENUM).contains(&kind)) {
        return None;
    }
    let name = string(image, relative(image, address + 8)?)?;
    if kind == MODULE {
        return Some(name);
    }
    let parent = indirectable(image, address + 4)?;
    let parent = qualified_name(image, parent, depth + 1)?;
    Some(format!("{parent}.{name}"))
}

/// The address a relative pointer at `address` holds: its 32-bit signed
/// offset from itself.
fn relative(image: &Image, address: u64) -> Option<u64> {
    let offset = word(image, address)? as i32;
    (offset != 0).then(|| address.wrapping_add_signed(i64::from(offset)))
}

/// A relative pointer whose low bit says it leads to a pointer to the
/// target rather than to the target.
fn indirectable(image: &Image, address: u64) -> Option<u64> {
    let target = relative(image, address)?;
    if target & 1 == 0 {
        return Some(target);
    }
    pointer(image, target & !1)
}

fn word(image: &Image, address: u64) -> Option<u32> {
    let bytes = image.read_vaddr(address, 4)?;
    Some(u32::from_le_bytes(bytes.try_into().ok()?))
}

fn pointer(image: &Image, address: u64) -> Option<u64> {
    let bytes = image.read_vaddr(address, 8)?;
    Some(u64::from_le_bytes(bytes.try_into().ok()?) & 0x00ff_ffff_ffff_ffff)
        .filter(|value| *value != 0)
}

/// A name: printable text up to a zero byte.
fn string(image: &Image, address: u64) -> Option<String> {
    let mut text = Vec::new();
    for at in address..address.checked_add(256)? {
        let byte = *image.read_vaddr(at, 1)?.first()?;
        if byte == 0 {
            break;
        }
        if byte < 0x20 || byte == 0x7f {
            return None;
        }
        text.push(byte);
    }
    (!text.is_empty())
        .then(|| String::from_utf8(text).ok())
        .flatten()
}

#[cfg(test)]
mod tests;
