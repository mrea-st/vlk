use super::machine::Machine;
use super::records::Reader;
use super::{CodeViewData, frame_data, msf, symbols, types};
use crate::loader::bytes::Bytes;
use crate::loader::discover::read_word;
use object::{Object, ObjectSection, ObjectSymbol};
use std::path::Path;

pub(super) fn type_stream(bytes: &[u8]) -> types::Types {
    let (Some(header), Some(start), Some(end), Some(size)) = (
        read_word(bytes, 4),
        read_word(bytes, 8),
        read_word(bytes, 12),
        read_word(bytes, 16),
    ) else {
        return types::Types::default();
    };
    if read_word(bytes, 0) != Some(20040203) || header < 56 || start != 0x1000 || end < start {
        return types::Types::default();
    }
    let Some(bytes) = bytes.get(header as usize..(header as usize).saturating_add(size as usize))
    else {
        return types::Types::default();
    };
    let mut types = types::Types::read(bytes, start);
    types.records.retain(|index, _| *index < end);
    types
}

/// The bytes of the PDB beside the image at `path`, where there is one.
pub(super) fn sidecar(path: &Path, filename: &[u8]) -> Option<vlk_base::error::Result<Bytes>> {
    // Resolve the filename beside the image; never follow a build machine's path.
    let filename = filename
        .rsplit(|byte| matches!(byte, b'/' | b'\\'))
        .next()
        .and_then(|name| std::str::from_utf8(name).ok())
        .filter(|name| !matches!(*name, "" | "." | ".."))?;
    let path = path.with_file_name(filename);
    path.is_file().then(|| Bytes::read(&path))
}

/// What the PDB in `bytes` tells of the image that names it by `guid` and `age`.
pub(super) fn pdb(
    bytes: &[u8],
    machine: Option<Machine>,
    age: u32,
    guid: [u8; 16],
    sections: &[(u64, u64)],
    base: u64,
) -> Result<CodeViewData, &'static str> {
    const DAMAGED: &str = "it cannot be read";
    let mut data = CodeViewData::default();
    let msf = msf::Msf::open(bytes).ok_or(DAMAGED)?;
    let identity = msf.stream(1).ok_or(DAMAGED)?;
    let dbi = msf.stream(3).ok_or(DAMAGED)?;
    // The age in the information stream also counts what was written later.
    if identity.get(12..28) != Some(guid.as_slice()) || read_word(&dbi, 8) != Some(age) {
        return Err("it belongs to another build of the image");
    }
    if read_word(&dbi, 0) != Some(u32::MAX) {
        return Err(DAMAGED);
    }
    let machine = machine.ok_or("those of this processor are not read")?;
    if dbi.get(58..60) != Some(machine.number().to_le_bytes().as_slice()) {
        return Err("it is for another processor");
    }
    if let Some(types) = msf.stream(2) {
        data.types = type_stream(&types);
    }
    data.types.machine = machine;
    if let Some(ids) = msf.stream(4) {
        data.ids = type_stream(&ids);
    }
    let sizes = [24, 28, 32, 36, 40, 52].map(|at| read_word(&dbi, at).unwrap_or(u32::MAX) as usize);
    let offset = sizes
        .into_iter()
        .try_fold(64usize, |sum, size| sum.checked_add(size))
        .ok_or(DAMAGED)?;
    let size = read_word(&dbi, 48).ok_or(DAMAGED)? as usize;
    let table = dbi
        .get(offset..offset.saturating_add(size))
        .ok_or(DAMAGED)?;
    // OMAP remaps optimized addresses; do not interpret them as image offsets.
    for at in [6, 8] {
        if let Some(entry) = table.get(at..at + 2)
            && entry != u16::MAX.to_le_bytes().as_slice()
        {
            return Err("the image was rearranged after it was linked");
        }
    }
    if machine == Machine::X86
        && let Some(&[low, high]) = table.get(18..20)
        && let Some(entries) = msf.stream(u16::from_le_bytes([low, high]).into())
        && let Some(strings) = msf.named_stream(c"/names")
    {
        // A signature, a version and the length come before the text.
        let strings = strings.get(12..).unwrap_or_default();
        data.frame_data = frame_data::read(&entries, base, strings);
    }
    for symbols in msf.modules() {
        symbols::read(&mut data, &symbols, sections, true);
    }
    // The stream of the global and public symbols has no header.
    if let Some(&[low, high]) = dbi.get(20..22)
        && let Some(symbols) = msf.stream(u16::from_le_bytes([low, high]).into())
    {
        symbols::read(&mut data, &symbols, sections, true);
    }
    data.symbols.sort_by_key(|symbol| symbol.ty.is_none());
    Ok(data)
}

pub(super) fn coff(
    file: &object::File<'_>,
    machine: Machine,
    sections: &[(u64, u64)],
) -> CodeViewData {
    let mut data = CodeViewData::default();
    for section in file.sections() {
        if section.name().ok() == Some(".debug$T")
            && let Ok(bytes) = section.data()
            && read_word(bytes, 0) == Some(4)
        {
            data.types = types::Types::read(&bytes[4..], 0x1000);
            break;
        }
    }
    data.types.machine = machine;
    let (mut frames, mut strings) = (Vec::new(), Vec::new());
    for section in file.sections() {
        if section.name().ok() != Some(".debug$S") {
            continue;
        }
        let Ok(bytes) = section.data() else { continue };
        let mut bytes = bytes.to_vec();
        // CodeView addresses retain section offsets, rather than virtual addresses.
        for (offset, relocation) in section.relocations() {
            let object::RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            let Some(section) = symbol.section_index() else {
                continue;
            };
            let Ok(offset) = usize::try_from(offset) else {
                continue;
            };
            match relocation.kind() {
                object::RelocationKind::SectionOffset => {
                    let Some(addend) = read_word(&bytes, offset) else {
                        continue;
                    };
                    let Some(value) = symbol
                        .address()
                        .checked_add(u64::from(addend))
                        .and_then(|value| u32::try_from(value).ok())
                    else {
                        continue;
                    };
                    if let Some(place) = bytes.get_mut(offset..offset.saturating_add(4)) {
                        place.copy_from_slice(&value.to_le_bytes());
                    }
                }
                // Where the function of the frame data after it lies.
                object::RelocationKind::ImageOffset => {
                    let place = section.0.checked_sub(1).and_then(|at| sections.get(at));
                    let Some(value) = place
                        .and_then(|(base, _)| base.checked_add(symbol.address()))
                        .and_then(|value| u32::try_from(value).ok())
                    else {
                        continue;
                    };
                    if let Some(place) = bytes.get_mut(offset..offset.saturating_add(4)) {
                        place.copy_from_slice(&value.to_le_bytes());
                    }
                }
                object::RelocationKind::SectionIndex => {
                    let Ok(index) = u16::try_from(section.0) else {
                        continue;
                    };
                    if let Some(place) = bytes.get_mut(offset..offset.saturating_add(2)) {
                        place.copy_from_slice(&index.to_le_bytes());
                    }
                }
                _ => {}
            }
        }
        if read_word(&bytes, 0) != Some(4) {
            continue;
        }
        let mut reader = Reader(&bytes[4..]);
        while !reader.0.is_empty() {
            let (Some(kind), Some(size)) = (reader.u32(), reader.u32()) else {
                break;
            };
            let Some(bytes) = reader.take(size as usize) else {
                break;
            };
            match kind {
                0xf1 => symbols::read(&mut data, bytes, sections, false),
                0xf3 => strings = bytes.to_vec(),
                0xf5 if machine == Machine::X86 => frames.push(bytes.to_vec()),
                _ => {}
            }
            if reader.take((4 - size as usize % 4) % 4).is_none() {
                break;
            }
        }
    }
    for frames in frames {
        if let Some(function) = read_word(&frames, 0) {
            let read = frame_data::read(&frames[4..], function.into(), &strings);
            data.frame_data.extend(read);
        }
    }
    data
}
