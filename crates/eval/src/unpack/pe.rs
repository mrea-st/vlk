use std::collections::BTreeMap;
use std::ops::Range;

use vlk_base::error::{Error, Result};
use vlk_loader::loader::Section;
use vlk_loader::loader::pe::{self, Headers, Import, Imported, SECTION_HEADER};

/// Code that is read, written and executed.
const WRITTEN_CODE: u32 = 0xe000_0020;

fn failed<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::Emulation(message.into()))
}

fn put(bytes: &mut [u8], offset: usize, value: u64, width: usize) -> Result<()> {
    let Some(field) = offset
        .checked_add(width)
        .and_then(|end| bytes.get_mut(offset..end))
    else {
        return failed("PE header is truncated");
    };
    field.copy_from_slice(&value.to_le_bytes()[..width]);
    Ok(())
}

fn align(value: u64, alignment: u64) -> Result<u64> {
    if alignment == 0 {
        return failed("PE alignment is zero");
    }
    match value.checked_next_multiple_of(alignment) {
        Some(aligned) => Ok(aligned),
        None => failed("PE output size overflows"),
    }
}

/// The alignments of sections in memory and in the file, and the size of
/// the headers.
fn sizes(headers: &Headers) -> [u64; 3] {
    [
        headers.section_alignment,
        headers.file_alignment,
        headers.headers_size,
    ]
    .map(u64::from)
}

struct Sections {
    placed: Vec<(u64, u64, usize)>,
    image_end: u64,
    /// Where the data that no section covers begins in the input.
    covered: u64,
}

fn place_sections(
    input: &[u8],
    headers: &Headers,
    extra: &[Section],
    limit: usize,
    output: &mut Vec<u8>,
) -> Result<Sections> {
    let base = headers.base;
    let [section_alignment, file_alignment, headers_size] = sizes(headers);
    let count = headers.sections.len();
    let mut placed: Vec<(u64, u64, usize)> = Vec::new();
    let mut image_end = 0u64;
    let mut covered = headers_size;
    for index in 0..count + extra.len() {
        let header = headers.section_table + index * SECTION_HEADER;
        let (rva, size, initialized) = if let Some(section) = headers.sections.get(index) {
            if section.raw_size != 0 {
                covered = covered.max(u64::from(section.offset) + u64::from(section.raw_size));
            }
            let Some(initialized) = section.data(input) else {
                return failed("PE section data is outside the file");
            };
            (section.address.into(), section.size().into(), initialized)
        } else {
            let region = &extra[index - count];
            let Some(rva) = region
                .vaddr
                .checked_sub(base)
                .filter(|rva| *rva >= image_end && u32::try_from(*rva).is_ok())
            else {
                return failed(format!(
                    "written code at 0x{:x} is outside what the PE image can address",
                    region.vaddr
                ));
            };
            if rva % section_alignment != 0 {
                return failed(format!(
                    "written code at 0x{:x} does not start on a section boundary",
                    region.vaddr
                ));
            }
            (rva, region.size, &[][..])
        };
        let (offset, raw_size) = (
            align(output.len() as u64, file_alignment)?,
            align(size, file_alignment)?,
        );
        let Some(end) = offset
            .checked_add(raw_size)
            .filter(|end| *end <= (limit as u64).saturating_add(headers_size))
            .filter(|_| u32::try_from(size).is_ok())
        else {
            return failed("PE output exceeds the unpacking memory limit");
        };
        output.resize(end as usize, 0);
        output[offset as usize..offset as usize + initialized.len()].copy_from_slice(initialized);
        put(output, header + 8, size, 4)?;
        put(output, header + 12, rva, 4)?;
        put(output, header + 16, raw_size, 4)?;
        put(
            output,
            header + 20,
            if raw_size == 0 { 0 } else { offset },
            4,
        )?;
        if index >= count {
            let mut name = [0u8; 8];
            let text = format!(".vlk{}", index - count);
            name[..text.len().min(8)].copy_from_slice(&text.as_bytes()[..text.len().min(8)]);
            output[header..header + 8].copy_from_slice(&name);
            output[header + 24..header + 36].fill(0);
            put(output, header + 36, u64::from(WRITTEN_CODE), 4)?;
        }
        let Some(start) = base.checked_add(rva) else {
            return failed("PE section address overflows");
        };
        placed.push((start, size, offset as usize));
        image_end = align(rva.saturating_add(size), section_alignment)?.max(image_end);
    }
    Ok(Sections {
        placed,
        image_end,
        covered,
    })
}

/// Writes an import table for the imports the program resolved while it ran,
/// after `image_end`: in a section of its own, or where the headers have no room for one in
/// the last section. Returns the new end of the image and how many sections were added, or
/// `None` when no table was written.
fn add_import_section(
    headers: &Headers,
    output: &mut Vec<u8>,
    placed: &[(u64, u64, usize)],
    exports: &BTreeMap<u64, String>,
    table_end: usize,
    image_end: u64,
) -> Result<Option<(u64, usize)>> {
    let base = headers.base;
    let [section_alignment, file_alignment, headers_size] = sizes(headers);
    let width = headers.width();
    let directory = headers.directories + pe::IMPORTS * 8;
    let described = headers.tables.len() > pe::IMPORTS;
    let mut resolved = resolved_imports(output, placed, exports, base, width);
    if !described || resolved.is_empty() {
        return Ok(None);
    }
    let added = usize::from((table_end + SECTION_HEADER) as u64 <= headers_size);
    let (offset, section) = if added == 1 {
        (align(output.len() as u64, file_alignment)?, image_end)
    } else {
        let Some(&(start, size, offset)) = placed.last() else {
            return Ok(None);
        };
        let start = start - base;
        if align(start + size, section_alignment)? != image_end {
            return Ok(None);
        }
        (offset as u64 + image_end - start, start)
    };
    // The imports of the code that did the unpacking come first, as
    // the input lists them.
    let mapped = |address| loaded(output, placed, base, address).map(|(bytes, _)| bytes);
    let mut imports = match headers.table(pe::IMPORTS) {
        Some((address, _)) => {
            pe::imports(&mapped, address, width, output.len()).map_err(Error::Emulation)?
        }
        None => Vec::new(),
    };
    // What the program resolved into the slots of a listed import is
    // that import.
    let slots = |import: &Import| {
        let start = u64::from(import.slots);
        start..start + (import.functions.len() * width) as u64
    };
    let listed = joined(imports.iter().map(slots).collect());
    resolved.retain(|import| !overlaps(&listed, &slots(import)));
    imports.append(&mut resolved);
    let resolved = imports;
    let rva = image_end;
    let data = import_section(&resolved, rva, width);
    let raw_size = align(data.bytes.len() as u64, file_alignment)?;
    // Each slot holds what the file of a loaded program holds there:
    // where the name of its function is.
    for (import, names) in resolved.iter().zip(&data.names) {
        let Some((_, slots)) = loaded(output, placed, base, import.slots) else {
            continue;
        };
        for (index, name) in names.iter().enumerate() {
            let slot = slots + index * width;
            put(output, slot, *name, width)?;
        }
    }
    output.resize((offset + raw_size) as usize, 0);
    output[offset as usize..offset as usize + data.bytes.len()].copy_from_slice(&data.bytes);
    let header = table_end + added * SECTION_HEADER - SECTION_HEADER;
    if added == 1 {
        output[header..header + SECTION_HEADER].fill(0);
        output[header..header + 6].copy_from_slice(b".idata");
        put(output, header + 12, rva, 4)?;
        // Initialized data that is read.
        put(output, header + 36, 0x4000_0040, 4)?;
    }
    let before = rva - section;
    put(output, header + 8, before + data.bytes.len() as u64, 4)?;
    put(output, header + 16, before + raw_size, 4)?;
    put(output, header + 20, offset - before, 4)?;
    put(output, directory, rva, 4)?;
    put(output, directory + 4, data.descriptors as u64, 4)?;
    let end = align(rva + data.bytes.len() as u64, section_alignment)?;
    Ok(Some((end, added)))
}

/// Appends the data that follows the last section of the input, which is no
/// part of the loaded image; programs that keep some there find it after the
/// sections of the file.
fn append_trailing_data(
    input: &[u8],
    headers: &Headers,
    output: &mut Vec<u8>,
    covered: u64,
    limit: usize,
) -> Result<()> {
    let [_, file_alignment, headers_size] = sizes(headers);
    if let Some(rest) = input
        .get(covered as usize..)
        .filter(|rest| !rest.is_empty())
    {
        let offset = align(output.len() as u64, file_alignment)? as usize;
        if (offset + rest.len()) as u64 > (limit as u64).saturating_add(headers_size) {
            return failed("PE output exceeds the unpacking memory limit");
        }
        output.resize(offset, 0);
        output.extend_from_slice(rest);
        // A signature there was over the file as it was.
        if headers.tables.len() > pe::SIGNATURES {
            put(output, headers.directories + pe::SIGNATURES * 8, 0, 8)?;
        }
    }
    Ok(())
}

/// `input` with the bytes memory held when emulation stopped and `entry` as the entry
/// point. Words holding the address of one of `exports` (`dll!function`) become an
/// import table in a section of its own.
pub(super) fn rebuild(
    input: &[u8],
    changes: &[crate::emulation::MemoryChange],
    entry: u64,
    extra: &[Section],
    exports: &BTreeMap<u64, String>,
    limit: usize,
) -> Result<Vec<u8>> {
    let headers = Headers::parse(input).map_err(Error::Emulation)?;
    let count = headers.sections.len();
    let headers_size = headers.headers_size as usize;
    let Some(table_end) = count
        .checked_add(extra.len())
        .and_then(|sections| sections.checked_mul(SECTION_HEADER))
        .and_then(|size| headers.section_table.checked_add(size))
    else {
        return failed("PE section table overflows");
    };
    if count
        .checked_add(extra.len())
        .is_none_or(|sections| sections > 96)
        || table_end > headers_size
        || headers_size > input.len()
    {
        return failed("PE headers have no room for the section table");
    }
    let Some(entry) = entry
        .checked_sub(headers.base)
        .filter(|entry| u32::try_from(*entry).is_ok())
    else {
        return failed("unpacked entry point is outside what the PE image can address");
    };
    let mut output = input[..headers_size].to_vec();
    let Sections {
        placed,
        mut image_end,
        covered,
    } = place_sections(input, &headers, extra, limit, &mut output)?;
    let mut sections = count + extra.len();
    super::apply_changes(&mut output, &placed, changes);
    if let Some((end, added)) = add_import_section(
        &headers,
        &mut output,
        &placed,
        exports,
        table_end,
        image_end,
    )? {
        sections += added;
        image_end = end;
    }
    if u32::try_from(image_end).is_err() {
        return failed("PE image size overflows");
    }
    append_trailing_data(input, &headers, &mut output, covered, limit)?;
    put(&mut output, headers.start + 6, sections as u64, 2)?;
    put(&mut output, headers.optional + 16, entry, 4)?;
    put(&mut output, headers.optional + 56, image_end, 4)?;
    // The checksum no longer holds.
    put(&mut output, headers.optional + 64, 0, 4)?;
    Ok(output)
}

/// The program at `base` in memory, which another program mapped there
/// from the headers and sections of a file, as a file whose sections are
/// where memory has them: the form `rebuild` reads.
pub(super) fn mapped(
    changes: &[crate::emulation::MemoryChange],
    base: u64,
    limit: usize,
) -> Result<Vec<u8>> {
    let held = |size: usize| {
        let mut bytes = vec![0u8; size];
        super::apply_changes(&mut bytes, &[(base, size as u64, 0)], changes);
        bytes
    };
    let headers = Headers::parse(&held(0x1000)).map_err(Error::Emulation)?;
    let size = headers.size as usize;
    if size > limit {
        return failed("mapped program exceeds the unpacking memory limit");
    }
    let mut output = held(size);
    let field = headers.optional + if headers.wide { 24 } else { 28 };
    put(&mut output, field, base, headers.width())?;
    for (index, section) in headers.sections.iter().enumerate() {
        let header = headers.section_table + index * SECTION_HEADER;
        let kept = section
            .size()
            .min(headers.size.saturating_sub(section.address));
        put(&mut output, header + 16, kept.into(), 4)?;
        put(&mut output, header + 20, section.address.into(), 4)?;
    }
    Ok(output)
}

/// The ranges in order, those that overlap or touch made one.
fn joined(mut ranges: Vec<Range<u64>>) -> Vec<Range<u64>> {
    ranges.sort_unstable_by_key(|range| range.start);
    let mut joined: Vec<Range<u64>> = Vec::new();
    for range in ranges {
        match joined.last_mut() {
            Some(last) if range.start <= last.end => last.end = last.end.max(range.end),
            _ => joined.push(range),
        }
    }
    joined
}

/// Whether `range` shares a byte with one of the `joined` ranges.
fn overlaps(joined: &[Range<u64>], range: &Range<u64>) -> bool {
    let before = joined.partition_point(|other| other.start < range.end);
    joined[..before]
        .last()
        .is_some_and(|other| range.start < other.end)
}

/// The imports of the consecutive words of memory that hold addresses of
/// functions of one library.
fn resolved_imports(
    output: &[u8],
    placed: &[(u64, u64, usize)],
    exports: &BTreeMap<u64, String>,
    base: u64,
    width: usize,
) -> Vec<Import> {
    let mut imports: Vec<Import> = Vec::new();
    if exports.is_empty() {
        return imports;
    }
    for &(start, size, offset) in placed {
        let Some(bytes) = output.get(offset..offset.saturating_add(size as usize)) else {
            continue;
        };
        // Some linkers align the slots of a 64-bit program to 4 bytes only.
        let mut at = 0;
        while let Some(word) = bytes.get(at..at + width) {
            let mut value = [0u8; 8];
            value[..width].copy_from_slice(word);
            let Some((library, function)) = exports
                .get(&u64::from_le_bytes(value))
                .and_then(|name| name.split_once('!'))
            else {
                at += 4;
                continue;
            };
            let slot = (start - base) as usize + at;
            at += width;
            let number = function
                .strip_prefix('#')
                .and_then(|number| number.parse().ok());
            let function = match number {
                Some(ordinal) => Imported::Ordinal(ordinal),
                None => Imported::Name(function.to_owned()),
            };
            match imports.last_mut() {
                Some(import)
                    if import.library == library
                        && import.slots as usize + import.functions.len() * width == slot =>
                {
                    import.functions.push(function);
                }
                _ => imports.push(Import {
                    library: library.to_owned(),
                    slots: slot as u32,
                    functions: vec![function],
                }),
            }
        }
    }
    imports
}

/// The bytes from a relative address to the end of its section, and where
/// they lie in the output.
fn loaded<'a>(
    output: &'a [u8],
    placed: &[(u64, u64, usize)],
    base: u64,
    rva: u32,
) -> Option<(&'a [u8], usize)> {
    let address = base.checked_add(rva.into())?;
    let (start, size, offset) = placed
        .iter()
        .find(|(start, size, _)| address >= *start && address - *start < *size)?;
    let from = offset + (address - start) as usize;
    output
        .get(from..offset + *size as usize)
        .map(|bytes| (bytes, from))
}

struct ImportSection {
    bytes: Vec<u8>,
    descriptors: usize,
    names: Vec<Vec<u64>>,
}

/// Everything a descriptor names is in the section, as readers of import tables expect.
fn import_section(imports: &[Import], rva: u64, width: usize) -> ImportSection {
    let descriptors = (imports.len() + 1) * 20;
    let mut bytes = vec![0u8; descriptors];
    let mut names = Vec::new();
    for (index, import) in imports.iter().enumerate() {
        let lookup = bytes.len();
        bytes.resize(lookup + (import.functions.len() + 1) * width, 0);
        let mut run_names = Vec::new();
        for (position, function) in import.functions.iter().enumerate() {
            let name = match function {
                Imported::Ordinal(ordinal) => (1u64 << (width * 8 - 1)) | u64::from(*ordinal),
                Imported::Name(function) => {
                    let name = rva + bytes.len() as u64;
                    // A hint of zero, the name and its end, to an even length.
                    bytes.extend_from_slice(&[0, 0]);
                    bytes.extend_from_slice(function.as_bytes());
                    bytes.push(0);
                    if !bytes.len().is_multiple_of(2) {
                        bytes.push(0);
                    }
                    name
                }
            };
            run_names.push(name);
            bytes[lookup + position * width..lookup + (position + 1) * width]
                .copy_from_slice(&name.to_le_bytes()[..width]);
        }
        let library = rva + bytes.len() as u64;
        bytes.extend_from_slice(import.library.as_bytes());
        bytes.push(0);
        bytes.resize(bytes.len().next_multiple_of(width), 0);
        let descriptor = index * 20;
        let fields = [
            (0, rva + lookup as u64),
            (12, library),
            (16, import.slots.into()),
        ];
        for (offset, value) in fields {
            bytes[descriptor + offset..descriptor + offset + 4]
                .copy_from_slice(&value.to_le_bytes()[..4]);
        }
        names.push(run_names);
    }
    ImportSection {
        bytes,
        descriptors,
        names,
    }
}

#[cfg(test)]
mod tests;
