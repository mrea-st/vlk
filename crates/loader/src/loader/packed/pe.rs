use std::collections::BTreeMap;

use super::format::{Checksum, number, slice};
use super::{DecodeError, MAX_FILE_SIZE, decompress, filter};

struct Section {
    address: usize,
    offset: usize,
    size: usize,
}

struct Header {
    end: usize,
    optional: usize,
    directories: usize,
    word: usize,
    machine: usize,
    sections: Vec<Section>,
}

fn header(bytes: &[u8], offset: usize) -> Result<Header, DecodeError> {
    slice(bytes, offset, 24)?;
    let pe_signature = slice(bytes, offset, 4)?;
    if pe_signature != b"PE\0\0" {
        return Err(DecodeError::invalid(offset, "invalid PE signature"));
    }
    let machine = number(bytes, offset + 4, 2)?;
    let count = number(bytes, offset + 6, 2)?;
    let optional = offset + 24;
    let size = number(bytes, offset + 20, 2)?;
    let magic = number(bytes, optional, 2)?;
    let (word, directories) = match (machine, magic, size) {
        (0x14c, 0x10b, 224) => (4, optional + 96),
        (0x8664, 0x20b, 240) => (8, optional + 112),
        _ => {
            return Err(DecodeError::Unsupported(
                "PE machine or optional header layout".to_owned(),
            ));
        }
    };
    let mut invalid_counts = count == 0 || count > 96;
    invalid_counts = invalid_counts || number(bytes, directories - 4, 4)? != 16;
    if invalid_counts {
        return Err(DecodeError::Unsupported(
            "PE section or directory count".to_owned(),
        ));
    }
    let end = optional + size + count * 40;
    slice(bytes, offset, end - offset)?;
    let mut sections = Vec::new();
    for index in 0..count {
        let start = optional + size + index * 40;
        let address = number(bytes, start + 12, 4)?;
        let size = number(bytes, start + 16, 4)?;
        let offset = number(bytes, start + 20, 4)?;
        if address > MAX_FILE_SIZE as usize
            || size > MAX_FILE_SIZE as usize - address
            || offset > MAX_FILE_SIZE as usize
            || size > MAX_FILE_SIZE as usize - offset
        {
            return Err(DecodeError::invalid(start, "PE section exceeds 128 MiB"));
        }
        sections.push(Section {
            address,
            offset,
            size,
        });
    }
    Ok(Header {
        end,
        optional,
        directories,
        word,
        machine,
        sections,
    })
}

fn locate(bytes: &[u8], header: &Header) -> Result<usize, DecodeError> {
    let end = bytes.len().saturating_sub(31).min(4096);
    for offset in header.end..end {
        let pack = &bytes[offset..offset + 32];
        if pack[4] != 13 || !matches!(pack[5], 9 | 36) || pack[7] > 10 {
            continue;
        }
        let checksum: u32 = pack[4..31].iter().map(|byte| u32::from(*byte)).sum();
        if checksum % 251 == u32::from(pack[31]) {
            return Ok(offset);
        }
        if &pack[..4] == b"UPX!" {
            return Err(DecodeError::invalid(
                offset,
                "UPX PackHeader checksum mismatch",
            ));
        }
    }
    Err(DecodeError::Unsupported(
        "PE UPX PackHeader layout".to_owned(),
    ))
}

pub(super) fn recognizes(bytes: &[u8]) -> bool {
    let Ok(offset) = number(bytes, 60, 4) else {
        return false;
    };
    let Ok(header) = header(bytes, offset) else {
        return false;
    };
    locate(bytes, &header).is_ok()
}

fn put(bytes: &mut [u8], offset: usize, value: usize, width: usize) -> Result<(), DecodeError> {
    let end = offset.checked_add(width);
    let Some(output) = end.and_then(|end| bytes.get_mut(offset..end)) else {
        return Err(DecodeError::invalid(
            offset,
            "PE write outside recovered image",
        ));
    };
    output.copy_from_slice(&(value as u64).to_le_bytes()[..width]);
    Ok(())
}

fn string(bytes: &[u8], offset: usize) -> Result<&[u8], DecodeError> {
    let Some(rest) = bytes.get(offset..) else {
        return Err(DecodeError::invalid(offset, "PE string outside image"));
    };
    let Some(length) = rest.iter().position(|byte| *byte == 0) else {
        return Err(DecodeError::invalid(offset, "unterminated PE string"));
    };
    Ok(&rest[..=length])
}

fn image_offset(address: usize, base: usize) -> Result<usize, DecodeError> {
    match address.checked_sub(base) {
        Some(offset) => Ok(offset),
        None => Err(DecodeError::invalid(
            address,
            "PE address precedes the compressed image",
        )),
    }
}

fn copy(bytes: &mut [u8], offset: usize, source: &[u8]) -> Result<(), DecodeError> {
    let end = offset.checked_add(source.len());
    let Some(output) = end.and_then(|end| bytes.get_mut(offset..end)) else {
        return Err(DecodeError::invalid(
            offset,
            "PE data outside recovered image",
        ));
    };
    output.copy_from_slice(source);
    Ok(())
}

fn imports(
    image: &mut [u8],
    source: &[u8],
    packed_imports: &[u8],
    header: &Header,
    base: usize,
    mut names: usize,
    mut position: usize,
) -> Result<usize, DecodeError> {
    let descriptor_rva = number(source, header.directories + 8, 4)?;
    let mut descriptor = image_offset(descriptor_rva, base)?;
    let size = number(source, header.directories + 12, 4)?;
    let end = descriptor
        .checked_add(size)
        .ok_or_else(|| DecodeError::invalid(descriptor, "PE import size overflow"))?;
    slice(image, descriptor, size)?;
    enum Import<'input> {
        Name { thunk: usize, name: &'input [u8] },
        Ordinal { thunk: usize, ordinal: usize },
    }
    let mut functions = Vec::new();
    loop {
        let library = number(source, position, 4)?;
        position += 4;
        if library == 0 {
            break;
        }
        if descriptor + 20 > end {
            return Err(DecodeError::invalid(
                descriptor,
                "too many compressed PE import descriptors",
            ));
        }
        let mut thunk = number(source, position, 4)?;
        position += 4;
        slice(image, thunk, header.word)?;
        let library = string(packed_imports, library)?;
        let names_offset = image_offset(names, base)?;
        copy(image, names_offset, library)?;
        put(image, descriptor + 12, names, 4)?;
        put(image, descriptor + 16, thunk + base, 4)?;
        names += library.len();
        loop {
            let kind = number(source, position, 1)?;
            position += 1;
            let import = match kind {
                0 => break,
                1 => {
                    let name = string(source, position)?;
                    position += name.len();
                    Import::Name { thunk, name }
                }
                0xff => {
                    let ordinal = number(source, position, 2)?;
                    position += 2;
                    Import::Ordinal { thunk, ordinal }
                }
                _ => {
                    return Err(DecodeError::Unsupported(format!(
                        "compressed PE import kind 0x{kind:02x}"
                    )));
                }
            };
            slice(image, thunk, header.word)?;
            functions.push(import);
            thunk += header.word;
        }
        put(image, thunk, 0, header.word)?;
        descriptor += 20;
    }
    for import in functions {
        match import {
            Import::Name { thunk, name } => {
                names = (names + 1) & !1;
                let offset = image_offset(names, base)?;
                put(image, offset, 0, 2)?;
                copy(image, offset + 2, name)?;
                put(image, thunk, names, header.word)?;
                names += 2 + name.len();
            }
            Import::Ordinal { thunk, ordinal } => {
                let value = ordinal | (1usize << (header.word * 8 - 1));
                put(image, thunk, value, header.word)?;
            }
        }
    }
    Ok(position)
}

fn relocations(
    image: &mut [u8],
    source: &[u8],
    header: &Header,
    base: usize,
    mut position: usize,
) -> Result<usize, DecodeError> {
    let image_base = number(
        source,
        header.optional + if header.word == 8 { 24 } else { 28 },
        header.word,
    )?;
    let Some(address_base) = image_base.checked_add(base) else {
        return Err(DecodeError::invalid(
            header.optional,
            "PE image base overflow",
        ));
    };
    let mut offset = 0usize;
    let mut pages: BTreeMap<usize, Vec<u16>> = BTreeMap::new();
    let mut previous_end = 0;
    loop {
        let mut delta = number(source, position, 1)?;
        position += 1;
        if delta == 0 {
            break;
        }
        if delta >= 0xf0 {
            let low_bits = number(source, position, 2)?;
            delta = ((delta & 15) << 16) | low_bits;
            position += 2;
        }
        let Some(next) = offset.checked_add(delta) else {
            return Err(DecodeError::invalid(
                position,
                "PE relocation offset overflow",
            ));
        };
        offset = next;
        let Some(start) = offset.checked_sub(4) else {
            return Err(DecodeError::invalid(
                position,
                "invalid PE relocation location",
            ));
        };
        if start < previous_end {
            return Err(DecodeError::Unsupported(
                "overlapping PE base relocations".to_owned(),
            ));
        }
        slice(image, start, header.word)?;
        previous_end = start + header.word;
        let mut relative = 0usize;
        let table_bytes = slice(source, start, header.word)?;
        for byte in table_bytes {
            let Some(value) = relative
                .checked_mul(256)
                .and_then(|value| value.checked_add(usize::from(*byte)))
            else {
                return Err(DecodeError::invalid(start, "PE relocation value overflow"));
            };
            relative = value;
        }
        let Some(value) = address_base.checked_add(relative) else {
            return Err(DecodeError::invalid(start, "PE relocated address overflow"));
        };
        if header.word == 4 && value > u32::MAX as usize {
            return Err(DecodeError::invalid(start, "PE relocation exceeds 32 bits"));
        }
        put(image, start, value, header.word)?;
        let address = start + base;
        let kind = if header.word == 8 { 10 } else { 3 };
        pages
            .entry(address & !0xfff)
            .or_default()
            .push(((kind << 12) | (address & 0xfff)) as u16);
    }
    let directory = number(source, header.directories + 40, 4)?;
    let size = number(source, header.directories + 44, 4)?;
    let mut table = Vec::new();
    for (page, mut entries) in pages {
        if !entries.len().is_multiple_of(2) {
            entries.push(0);
        }
        table.extend_from_slice(&(page as u32).to_le_bytes());
        table.extend_from_slice(&((8 + entries.len() * 2) as u32).to_le_bytes());
        for entry in entries {
            table.extend_from_slice(&entry.to_le_bytes());
        }
    }
    if table.len() != size {
        return Err(DecodeError::Unsupported(
            "PE relocation block layout".to_owned(),
        ));
    }
    let table_offset = image_offset(directory, base)?;
    copy(image, table_offset, &table)?;
    Ok(position)
}

pub(super) fn unpack(bytes: &[u8]) -> Result<Vec<u8>, DecodeError> {
    let pe_offset = number(bytes, 60, 4)?;
    let packed = header(bytes, pe_offset)?;
    for section in &packed.sections {
        slice(bytes, section.offset, section.size)?;
    }
    let packed_end = packed
        .sections
        .iter()
        .map(|section| section.offset + section.size)
        .max();
    if packed_end != Some(bytes.len()) {
        return Err(DecodeError::Unsupported("PE file overlay".to_owned()));
    }
    let offset = locate(bytes, &packed)?;
    let pack = slice(bytes, offset, 32)?;
    let (decoded, file_size) = decode_payload(bytes, offset, pack, &packed)?;
    let original_offset = number(&decoded, decoded.len() - 4, 4)?;
    let original = header(&decoded, original_offset)?;
    if packed.machine != original.machine {
        return Err(DecodeError::invalid(
            original_offset,
            "recovered PE machine differs",
        ));
    }
    for index in [2, 4, 9, 10, 11, 13, 14] {
        let directory_size = number(&decoded, original.directories + index * 8, 4)?;
        if directory_size != 0 {
            return Err(DecodeError::Unsupported(format!(
                "PE directory {index} reconstruction"
            )));
        }
    }
    let Some(first) = packed.sections.first() else {
        return Err(DecodeError::invalid(
            pe_offset,
            "PE has no compressed image section",
        ));
    };
    let base = first.address;
    let mut image = decoded[..original_offset].to_vec();
    let code = number(&decoded, original.optional + 20, 4)?;
    let code_size = number(&decoded, original.optional + 4, 4)?;
    if code != base || code_size > image.len() {
        return Err(DecodeError::Unsupported("PE code filter range".to_owned()));
    }
    filter::decode(&mut image[..code_size], pack[28], pack[29])?;
    restore_tables(
        bytes,
        &decoded,
        &packed,
        &original,
        original_offset,
        base,
        &mut image,
    )?;
    let header_size = original.end - original_offset;
    let mut output = vec![0; file_size];
    let header_bytes = slice(bytes, 0, pe_offset)?;
    copy(&mut output, 0, header_bytes)?;
    let bytes = slice(&decoded, original_offset, header_size)?;
    copy(&mut output, pe_offset, bytes)?;
    for index in [6, 12] {
        let offset = pe_offset + original.directories - original_offset + index * 8;
        put(&mut output, offset, 0, 8)?;
    }
    copy_sections(
        &mut output,
        &image,
        &original.sections,
        base,
        pe_offset + header_size,
        file_size,
    )?;
    Ok(output)
}

fn decode_payload(
    bytes: &[u8],
    offset: usize,
    pack: &[u8],
    packed: &Header,
) -> Result<(Vec<u8>, usize), DecodeError> {
    if !matches!(pack[28], 0 | 0x26 | 0x46 | 0x49) {
        return Err(DecodeError::Unsupported(format!(
            "PE branch filter 0x{:02x}",
            pack[28]
        )));
    }
    if pack[30] != 0 {
        return Err(DecodeError::Unsupported(format!(
            "UPX PackHeader parameter at byte 30: 0x{:02x}",
            pack[30]
        )));
    }
    if pack[5] != if packed.word == 8 { 36 } else { 9 } {
        return Err(DecodeError::invalid(
            offset,
            "UPX format does not match PE machine",
        ));
    }
    let size = number(pack, 16, 4)?;
    let compressed = number(pack, 20, 4)?;
    let file_size = number(pack, 24, 4)?;
    if size < 4
        || size > MAX_FILE_SIZE as usize
        || file_size < packed.end
        || file_size > MAX_FILE_SIZE as usize
        || compressed == 0
        || compressed > size
    {
        return Err(DecodeError::invalid(offset, "invalid PE UPX sizes"));
    }
    let data = slice(bytes, offset + 32, compressed)?;
    let mut checksum = Checksum::new();
    checksum.update(data);
    let stored_checksum = number(pack, 12, 4)?;
    if checksum.value() != stored_checksum {
        return Err(DecodeError::invalid(
            offset,
            "PE UPX compressed checksum mismatch",
        ));
    }
    let decoded = decompress(data, size, pack[6])?;
    let mut checksum = Checksum::new();
    checksum.update(&decoded);
    let stored_checksum = number(pack, 8, 4)?;
    if checksum.value() != stored_checksum {
        return Err(DecodeError::invalid(
            offset,
            "PE UPX uncompressed checksum mismatch",
        ));
    }
    Ok((decoded, file_size))
}

/// Rebuilds the import and relocation tables of `image` from the recovery
/// data that follows the original headers in `decoded`, and checks that the
/// tables and the data end where the layout says.
fn restore_tables(
    bytes: &[u8],
    decoded: &[u8],
    packed: &Header,
    original: &Header,
    original_offset: usize,
    base: usize,
    image: &mut [u8],
) -> Result<(), DecodeError> {
    let mut footer = original.end;
    let mut imports_end = None;
    let import_directory_size = number(decoded, original.directories + 8, 4)?;
    if import_directory_size != 0 {
        let imports_offset = number(decoded, footer, 4)?;
        let names = number(decoded, footer + 4, 4)?;
        footer += 8;
        let address = number(bytes, packed.directories + 8, 4)?;
        let Some(section) = packed
            .sections
            .iter()
            .find(|section| address >= section.address && address - section.address < section.size)
        else {
            return Err(DecodeError::invalid(
                address,
                "packed PE import directory is outside sections",
            ));
        };
        let start = section.offset + address - section.address;
        let packed_imports = slice(bytes, start, section.size - (address - section.address))?;
        let new_imports_end = imports(
            image,
            decoded,
            packed_imports,
            original,
            base,
            names,
            imports_offset,
        )?;
        imports_end = Some(new_imports_end);
    }
    let relocation_directory_size = number(decoded, original.directories + 40, 4)?;
    if relocation_directory_size != 0 {
        let relocations_offset = number(decoded, footer, 4)?;
        if imports_end.is_some_and(|end| end != relocations_offset) {
            return Err(DecodeError::invalid(
                relocations_offset,
                "PE import table end mismatch",
            ));
        }
        let relocation_encoding = number(decoded, footer + 4, 1)?;
        if relocation_encoding != 0 {
            return Err(DecodeError::Unsupported(
                "PE relocation encoding".to_owned(),
            ));
        }
        footer += 5;
        let end = relocations(image, decoded, original, base, relocations_offset)?;
        if end != original_offset {
            return Err(DecodeError::invalid(
                end,
                "PE relocation table end mismatch",
            ));
        }
    } else if imports_end.is_some_and(|end| end != original_offset) {
        return Err(DecodeError::invalid(
            original_offset,
            "PE import table end mismatch",
        ));
    }
    if footer != decoded.len() - 4 {
        return Err(DecodeError::Unsupported(
            "PE recovery metadata layout".to_owned(),
        ));
    }
    Ok(())
}

/// Copies each section of the original file from `image` to its place in
/// `output`. The sections must follow the headers in order and end with the
/// file.
fn copy_sections(
    output: &mut [u8],
    image: &[u8],
    sections: &[Section],
    base: usize,
    headers_end: usize,
    file_size: usize,
) -> Result<(), DecodeError> {
    let mut end = headers_end;
    for section in sections {
        if section.offset < end || section.offset + section.size > file_size {
            return Err(DecodeError::Unsupported(
                "overlapping or unordered PE sections".to_owned(),
            ));
        }
        let offset = image_offset(section.address, base)?;
        let available = image.len().saturating_sub(offset).min(section.size);
        let bytes = slice(image, offset, available)?;
        copy(output, section.offset, bytes)?;
        end = section.offset + section.size;
    }
    if end != file_size {
        return Err(DecodeError::Unsupported("PE file overlay".to_owned()));
    }
    Ok(())
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    #[kani::unwind(10)]
    fn image_writes() {
        let mut bytes: [u8; 8] = kani::any();
        let original = bytes;
        let offset: usize = kani::any();
        let value: usize = kani::any();
        let width: usize = kani::any();
        // Callers write fields of at most eight bytes.
        kani::assume(width <= 8);
        let in_range = offset
            .checked_add(width)
            .is_some_and(|end| end <= bytes.len());
        match put(&mut bytes, offset, value, width) {
            Ok(()) => {
                kani::cover!(
                    width == 8 && offset == 0,
                    "a full-width write fills the image"
                );
                assert!(in_range, "a write succeeds only inside the image");
                assert_eq!(
                    bytes[offset..offset + width],
                    (value as u64).to_le_bytes()[..width]
                );
                assert_eq!(bytes[..offset], original[..offset]);
                assert_eq!(bytes[offset + width..], original[offset + width..]);
            }
            Err(_) => {
                kani::cover!(
                    offset < bytes.len(),
                    "a write starting inside the image runs past it"
                );
                assert!(!in_range, "an in-range write always succeeds");
                assert_eq!(bytes, original);
            }
        }
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn image_copies() {
        let mut bytes: [u8; 8] = kani::any();
        let original = bytes;
        let source: [u8; 4] = kani::any();
        let length: usize = kani::any();
        kani::assume(length <= source.len());
        let offset: usize = kani::any();
        let in_range = offset
            .checked_add(length)
            .is_some_and(|end| end <= bytes.len());
        match copy(&mut bytes, offset, &source[..length]) {
            Ok(()) => {
                kani::cover!(length == 4 && offset == 4, "a copy ends at the image end");
                assert!(in_range, "a copy succeeds only inside the image");
                assert_eq!(bytes[offset..offset + length], source[..length]);
                assert_eq!(bytes[..offset], original[..offset]);
                assert_eq!(bytes[offset + length..], original[offset + length..]);
            }
            Err(_) => {
                kani::cover!(
                    offset < bytes.len(),
                    "a copy starting inside the image runs past it"
                );
                assert!(!in_range, "an in-range copy always succeeds");
                assert_eq!(bytes, original);
            }
        }
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn image_strings_and_offsets() {
        let bytes: [u8; 8] = kani::any();
        let offset: usize = kani::any();
        match string(&bytes, offset) {
            Ok(text) => {
                kani::cover!(text.len() > 1, "a non-empty string is read");
                let (last, body) = text.split_last().expect("a returned string is terminated");
                assert_eq!(*last, 0);
                assert!(
                    !body.contains(&0),
                    "the string ends at its first terminator"
                );
                assert_eq!(text, &bytes[offset..offset + text.len()]);
            }
            Err(_) => {
                kani::cover!(offset < bytes.len(), "an unterminated string is rejected");
                assert!(offset > bytes.len() || !bytes[offset..].contains(&0));
            }
        }
        let address: usize = kani::any();
        let base: usize = kani::any();
        match image_offset(address, base) {
            Ok(offset) => {
                kani::cover!(offset > 0, "an address past the base is converted");
                assert_eq!(offset + base, address)
            }
            Err(_) => {
                assert!(address < base);
            }
        }
    }

    // Room for a PE32+ header with one section. Only header offsets 0 through 8 are checked.
    #[kani::proof]
    #[kani::unwind(5)]
    fn headers_from_arbitrary_bytes() {
        let bytes: [u8; 312] = kani::any();
        let offset: usize = kani::any();
        kani::assume(offset <= 8);
        if let Ok(header) = header(&bytes, offset) {
            assert!(
                header.end <= bytes.len(),
                "the section table lies inside the input"
            );
            assert!(header.directories < header.end);
            kani::cover!(header.word == 8, "a PE32+ header is read");
        }
    }
}
