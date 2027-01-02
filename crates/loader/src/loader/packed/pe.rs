use std::collections::BTreeMap;

use super::format::{Checksum, number, slice, word};
use super::{DecodeError, MAX_FILE_SIZE, decompress, filter};
use crate::loader::pe::{Headers, SECTION_HEADER};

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
    let headers =
        Headers::parse_at(bytes, offset).map_err(|error| DecodeError::invalid(offset, error))?;
    let size = headers.section_table - headers.optional;
    if !matches!(
        (headers.machine, headers.wide, size),
        (0x14c, false, 224) | (0x8664, true, 240)
    ) {
        return Err(DecodeError::Unsupported(
            "PE machine or optional header layout".to_owned(),
        ));
    }
    let count = headers.sections.len();
    if count == 0 || count > 96 || headers.tables.len() != 16 {
        return Err(DecodeError::Unsupported(
            "PE section or directory count".to_owned(),
        ));
    }
    let mut sections = Vec::new();
    for (index, section) in headers.sections.iter().enumerate() {
        let within = |start: u32| u64::from(start) + u64::from(section.raw_size) <= MAX_FILE_SIZE;
        if !within(section.address) || !within(section.offset) {
            return Err(DecodeError::invalid(
                headers.section_table + index * SECTION_HEADER,
                "PE section exceeds 128 MiB",
            ));
        }
        sections.push(Section {
            address: section.address as usize,
            offset: section.offset as usize,
            size: section.raw_size as usize,
        });
    }
    Ok(Header {
        end: headers.section_table + count * SECTION_HEADER,
        optional: headers.optional,
        directories: headers.directories,
        word: headers.width(),
        machine: usize::from(headers.machine),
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

fn put(bytes: &mut [u8], offset: usize, value: u64, width: usize) -> Result<(), DecodeError> {
    let end = offset.checked_add(width);
    let Some(output) = end.and_then(|end| bytes.get_mut(offset..end)) else {
        return Err(DecodeError::invalid(
            offset,
            "PE write outside recovered image",
        ));
    };
    output.copy_from_slice(&value.to_le_bytes()[..width]);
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

/// Restores the import tables. The names are put one after another from `names`, or, if that is
/// zero, where the image says already.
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
        Ordinal { thunk: usize, ordinal: u64 },
    }
    let in_place = names == 0;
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
        if in_place {
            let place = image_offset(number(image, descriptor + 12, 4)?, base)?;
            copy(image, place, library)?;
        } else {
            copy(image, image_offset(names, base)?, library)?;
            put(image, descriptor + 12, names as u64, 4)?;
            names += library.len();
        }
        put(image, descriptor + 16, (thunk + base) as u64, 4)?;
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
                    let ordinal = word(source, position, 2)?;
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
            Import::Name { thunk, name } if in_place => {
                let place = image_offset(number(image, thunk, header.word)?, base)?;
                copy(image, place + 2, name)?;
            }
            Import::Name { thunk, name } => {
                names = (names + 1) & !1;
                let offset = image_offset(names, base)?;
                put(image, offset, 0, 2)?;
                copy(image, offset + 2, name)?;
                put(image, thunk, names as u64, header.word)?;
                names += 2 + name.len();
            }
            Import::Ordinal { thunk, ordinal } => {
                let value = ordinal | (1 << (header.word * 8 - 1));
                put(image, thunk, value, header.word)?;
            }
        }
    }
    Ok(position)
}

/// The address of a directory of the packed file, and what its section has from there on.
fn packed_directory<'a>(
    bytes: &'a [u8],
    packed: &Header,
    index: usize,
) -> Result<(usize, &'a [u8]), DecodeError> {
    let address = number(bytes, packed.directories + index * 8, 4)?;
    for section in &packed.sections {
        if let Some(inside) = address.checked_sub(section.address)
            && inside < section.size
        {
            let found = slice(bytes, section.offset + inside, section.size - inside)?;
            return Ok((address, found));
        }
    }
    Err(DecodeError::invalid(
        address,
        "packed PE directory is outside sections",
    ))
}

/// Puts the export `table`, which the packer moved to `address`, back to `original`.
fn restore_exports(
    image: &mut [u8],
    table: &[u8],
    address: usize,
    original: usize,
    base: usize,
) -> Result<(), DecodeError> {
    let place = image_offset(original, base)?;
    copy(image, place, table)?;
    let inside = |value: usize| value.checked_sub(address).filter(|at| *at < table.len());
    let mut moved = |field: usize| match inside(number(table, field, 4)?) {
        Some(at) => put(image, place + field, (original + at) as u64, 4),
        None => Ok(()),
    };
    for field in [12, 28, 32, 36] {
        moved(field)?;
    }
    // A function inside the table is the name of one in another library.
    for (count, entries) in [(20, 28), (24, 32)] {
        let Some(start) = inside(number(table, entries, 4)?) else {
            continue;
        };
        let count = number(table, count, 4)?;
        if count > (table.len() - start) / 4 {
            return Err(DecodeError::invalid(start, "PE export table is cut off"));
        }
        for index in 0..count {
            moved(start + index * 4)?;
        }
    }
    Ok(())
}

const GROUP_ICON: usize = 14;

/// The resources that the packed file shows to the system. Those that the packer left as they
/// were follow their directories, each after its original address.
struct Resources<'a> {
    packed: &'a [u8],
    /// The address of the directories in the packed file.
    address: usize,
    base: usize,
    /// Where the directories belong in the image.
    place: usize,
    /// How many more entries fit in the directories.
    entries: usize,
    /// How many pictures the first icon had, if the packer left only one.
    pictures: u64,
}

impl Resources<'_> {
    /// Restores the directory at `offset` and all below it. There are three levels, of which the
    /// first has the kinds of resources.
    fn restore(
        &mut self,
        image: &mut [u8],
        offset: usize,
        level: usize,
        kind: usize,
    ) -> Result<(), DecodeError> {
        let count = number(self.packed, offset + 12, 2)? + number(self.packed, offset + 14, 2)?;
        let Some(left) = self.entries.checked_sub(count) else {
            return Err(DecodeError::invalid(offset, "too many PE resource entries"));
        };
        self.entries = left;
        let directory = slice(self.packed, offset, 16 + count * 8)?;
        copy(image, self.place + offset, directory)?;
        for entry in directory[16..].as_chunks::<8>().0 {
            let (name, below) = (number(entry, 0, 4)?, number(entry, 4, 4)?);
            let kind = if level == 1 { name } else { kind };
            match below.checked_sub(1 << 31) {
                Some(below) if level < 3 => self.restore(image, below, level + 1, kind)?,
                Some(_) => return Err(DecodeError::invalid(offset, "too deep PE resources")),
                None => self.restore_data(image, below, kind)?,
            }
        }
        Ok(())
    }

    fn restore_data(
        &mut self,
        image: &mut [u8],
        offset: usize,
        kind: usize,
    ) -> Result<(), DecodeError> {
        let entry = slice(self.packed, offset, 16)?;
        copy(image, self.place + offset, entry)?;
        let data = number(entry, 0, 4)?.checked_sub(self.address);
        let Some(data) = data.filter(|data| *data < self.packed.len()) else {
            // It was packed with the rest of the image.
            return Ok(());
        };
        let Some(before) = data.checked_sub(4) else {
            return Err(DecodeError::invalid(
                offset,
                "PE resource without an address",
            ));
        };
        let address = number(self.packed, before, 4)?;
        let place = image_offset(address, self.base)?;
        put(image, self.place + offset, address as u64, 4)?;
        copy(
            image,
            place,
            slice(self.packed, data, number(entry, 4, 4)?)?,
        )?;
        if kind == GROUP_ICON && self.pictures != 0 {
            put(image, place + 4, std::mem::take(&mut self.pictures), 2)?;
        }
        Ok(())
    }
}

/// Adds the addresses of the image to the fields that the list at `position` names, and rebuilds
/// the relocation table. Returns the end of the list and the size of the table, which has none of
/// the padding between the blocks of the original one.
fn relocations(
    image: &mut [u8],
    source: &[u8],
    header: &Header,
    base: usize,
    mut position: usize,
) -> Result<(usize, usize), DecodeError> {
    let image_base = word(
        source,
        header.optional + if header.word == 8 { 24 } else { 28 },
        header.word,
    )?;
    let Some(address_base) = image_base.checked_add(base as u64) else {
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
            if delta == 0 {
                delta = number(source, position, 4)?;
                position += 4;
            }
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
        previous_end = start + header.word;
        let field = slice(image, start, header.word)?;
        let relative = crate::loader::image_reads::unsigned(field, false);
        // An address before the image is less than zero here.
        let value = address_base.wrapping_add(relative);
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
    if table.len() > size {
        return Err(DecodeError::invalid(
            directory,
            "PE relocation table does not fit",
        ));
    }
    let table_offset = image_offset(directory, base)?;
    copy(image, table_offset, &table)?;
    Ok((position, table.len()))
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
    // What follows the sections was not packed.
    let overlay = &bytes[packed_end.unwrap_or_default()..];
    let offset = locate(bytes, &packed)?;
    let pack = slice(bytes, offset, 32)?;
    let (decoded, file_size) = decode_payload(bytes, offset, pack, &packed)?;
    rebuild(
        bytes, &packed, pe_offset, pack, overlay, &decoded, file_size,
    )
}

/// The original file, of which `decoded` has the image, the headers and what the packer wrote down
/// to restore the tables.
fn rebuild(
    bytes: &[u8],
    packed: &Header,
    pe_offset: usize,
    pack: &[u8],
    overlay: &[u8],
    decoded: &[u8],
    file_size: usize,
) -> Result<Vec<u8>, DecodeError> {
    let original_offset = number(decoded, decoded.len() - 4, 4)?;
    let original = header(decoded, original_offset)?;
    if packed.machine != original.machine {
        return Err(DecodeError::invalid(
            original_offset,
            "recovered PE machine differs",
        ));
    }
    let Some(first) = packed.sections.first() else {
        return Err(DecodeError::invalid(
            pe_offset,
            "PE has no compressed image section",
        ));
    };
    let base = first.address;
    let mut image = decoded[..original_offset].to_vec();
    let code = number(decoded, original.optional + 20, 4)?;
    let code_size = number(decoded, original.optional + 4, 4)?;
    if code != base || code_size > image.len() {
        return Err(DecodeError::Unsupported("PE code filter range".to_owned()));
    }
    filter::decode(&mut image[..code_size], pack[28], pack[29], true)?;
    let relocation_size = restore_tables(
        bytes,
        decoded,
        packed,
        &original,
        original_offset,
        base,
        &mut image,
    )?;
    let header_size = original.end - original_offset;
    let mut output = vec![0; file_size];
    let header_bytes = slice(bytes, 0, pe_offset)?;
    copy(&mut output, 0, header_bytes)?;
    let bytes = slice(decoded, original_offset, header_size)?;
    copy(&mut output, pe_offset, bytes)?;
    // The checksum, the times of bound libraries and the range of the import addresses do not hold
    // for the recovered file.
    let headers = pe_offset + original.optional - original_offset;
    let directories = headers + original.directories - original.optional;
    for (offset, width) in [
        (headers + 64, 4),
        (directories + 88, 8),
        (directories + 96, 8),
    ] {
        put(&mut output, offset, 0, width)?;
    }
    put(&mut output, directories + 44, relocation_size as u64, 4)?;
    let end = copy_sections(
        &mut output,
        &image,
        &original.sections,
        base,
        pe_offset + header_size,
    )?;
    if end + overlay.len() < file_size {
        return Err(DecodeError::invalid(
            bytes.len(),
            "PE file overlay is cut off",
        ));
    }
    output.truncate(end);
    output.extend_from_slice(overlay);
    Ok(output)
}

fn decode_payload(
    bytes: &[u8],
    offset: usize,
    pack: &[u8],
    packed: &Header,
) -> Result<(Vec<u8>, usize), DecodeError> {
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
/// tables and the data end where the layout says. Returns the size of the relocation table.
fn restore_tables(
    bytes: &[u8],
    decoded: &[u8],
    packed: &Header,
    original: &Header,
    original_offset: usize,
    base: usize,
    image: &mut [u8],
) -> Result<usize, DecodeError> {
    let mut footer = original.end;
    let mut imports_end = None;
    let import_directory_size = number(decoded, original.directories + 8, 4)?;
    if import_directory_size != 0 {
        let imports_offset = number(decoded, footer, 4)?;
        let names = number(decoded, footer + 4, 4)?;
        footer += 8;
        let (_, packed_imports) = packed_directory(bytes, packed, 1)?;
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
    let mut relocation_size = number(decoded, original.directories + 44, 4)?;
    if number(decoded, original.directories + 40, 4)? != 0 {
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
        let (end, size) = relocations(image, decoded, original, base, relocations_offset)?;
        relocation_size = size;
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
    let exports = number(decoded, original.directories, 4)?;
    if exports != 0 && exports != number(bytes, packed.directories, 4)? {
        let size = number(decoded, original.directories + 4, 4)?;
        let (address, table) = packed_directory(bytes, packed, 0)?;
        restore_exports(image, slice(table, 0, size)?, address, exports, base)?;
    }
    let resources = number(decoded, original.directories + 20, 4)?;
    if resources != 0 && number(bytes, packed.directories + 20, 4)? != 0 {
        let pictures = word(decoded, footer, 2)?;
        footer += 2;
        let place = image_offset(number(decoded, original.directories + 16, 4)?, base)?;
        let (address, packed_resources) = packed_directory(bytes, packed, 2)?;
        Resources {
            packed: packed_resources,
            address,
            base,
            place,
            entries: packed_resources.len() / 8,
            pictures,
        }
        .restore(image, 0, 1, 0)?;
    }
    if footer != decoded.len() - 4 {
        return Err(DecodeError::Unsupported(
            "PE recovery metadata layout".to_owned(),
        ));
    }
    Ok(relocation_size)
}

/// Copies each section of the original file from `image` to its place in
/// `output`, and returns the end of the last. The sections must follow the
/// headers in order.
fn copy_sections(
    output: &mut [u8],
    image: &[u8],
    sections: &[Section],
    base: usize,
    headers_end: usize,
) -> Result<usize, DecodeError> {
    let mut end = headers_end;
    for section in sections.iter().filter(|section| section.size != 0) {
        if section.offset < end || section.offset + section.size > output.len() {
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
    Ok(end)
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
        let value: u64 = kani::any();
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
                assert_eq!(bytes[offset..offset + width], value.to_le_bytes()[..width]);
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

#[cfg(test)]
mod tests {
    use super::*;

    /// The checksums of a file made to do harm are right, so what they cover can be anything.
    #[test]
    fn damaged_recovery_data_does_not_panic() {
        let directory = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .join("tests/data/upx");
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = |end: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 16) as usize % end
        };
        for name in ["x86_64.icons1", "x86_64.icons2", "i386.icons1"] {
            let bytes = std::fs::read(directory.join(format!("library.{name}.dll"))).unwrap();
            let pe_offset = number(&bytes, 60, 4).unwrap();
            let packed = header(&bytes, pe_offset).unwrap();
            let offset = locate(&bytes, &packed).unwrap();
            let pack = slice(&bytes, offset, 32).unwrap();
            let (decoded, size) = decode_payload(&bytes, offset, pack, &packed).unwrap();
            let rebuild = |bytes: &[u8], decoded: &[u8]| {
                let packed = header(bytes, pe_offset)?;
                rebuild(bytes, &packed, pe_offset, pack, &[], decoded, size - 21)
            };
            assert!(rebuild(&bytes, &decoded).is_ok());
            let headers = number(&decoded, decoded.len() - 4, 4).unwrap();
            let payload = offset + 32 + number(pack, 20, 4).unwrap();
            let mut recovered = 0;
            for _ in 0..20_000 {
                let (mut bytes, mut decoded) = (bytes.clone(), decoded.clone());
                for _ in 0..1 + random(3) {
                    let data = match random(4) {
                        0 => &mut bytes[payload..],
                        1 => &mut bytes[pe_offset..offset],
                        _ => &mut decoded[headers - 200..],
                    };
                    let value = [0, 1, 0xff, 0x7fff_ffff, 0x8000_0000, u32::MAX, 0x2000][random(7)];
                    let width = [1, 2, 4][random(3)];
                    let at = random(data.len() - 4);
                    data[at..at + width].copy_from_slice(&value.to_le_bytes()[..width]);
                }
                recovered += usize::from(rebuild(&bytes, &decoded).is_ok());
            }
            assert!(recovered > 1000, "{name}: only {recovered} were accepted");
        }
    }
}
