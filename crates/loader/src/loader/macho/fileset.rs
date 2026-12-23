//! A kernel collection (`MH_FILESET`) rebuilt as one image.
//!
//! The collection's own header has segments that cover all of its entries,
//! and the chained fixups of the whole file. Each entry (the kernel, each
//! kext) is a Mach-O header inside the file whose segments and sections
//! give offsets in the whole file. The rebuilt file puts a new header before
//! the collection's bytes: the collection's segments, each holding the
//! sections of the entries inside it, and one list of function starts
//! merged from the entries'. Everything else keeps its place, moved by the
//! size of the new header. The entries' symbols are returned beside it.

use std::ops::Range;

use object::macho::{self, MachHeader64};
use object::read::macho::MachHeader as _;
use object::{Endianness, pod};

const PAGE: u64 = 0x4000;

/// An entry of a collection: its id and the address ranges of its segments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Entry {
    pub(crate) id: String,
    pub(crate) ranges: Vec<Range<u64>>,
}

/// A symbol of an entry: its address, its name, and whether its section
/// holds code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Symbol {
    pub(crate) address: u64,
    pub(crate) name: String,
    pub(crate) code: bool,
}

pub(crate) struct Rebuilt {
    pub(crate) bytes: Vec<u8>,
    pub(crate) entries: Vec<Entry>,
    /// The entries' symbols, which a symbol table could not hold: a
    /// collection has more sections than a symbol can number.
    pub(crate) symbols: Vec<Symbol>,
}

/// Whether `bytes` is a 64-bit little-endian `MH_FILESET` file.
pub(crate) fn is_fileset(bytes: &[u8]) -> bool {
    MachHeader64::<Endianness>::parse(bytes, 0).is_ok_and(|header| {
        header.magic.get(object::BigEndian) == macho::MH_CIGAM_64
            && header.filetype(Endianness::Little) == macho::MH_FILESET
    })
}

fn error(what: impl std::fmt::Display) -> String {
    what.to_string()
}

/// Where a load command holds offsets in the file, besides those rebuilt here.
fn offsets(command: macho::LoadCommandType) -> &'static [usize] {
    match command {
        macho::LC_MAIN
        | macho::LC_DYLD_CHAINED_FIXUPS
        | macho::LC_DYLD_EXPORTS_TRIE
        | macho::LC_CODE_SIGNATURE
        | macho::LC_SEGMENT_SPLIT_INFO
        | macho::LC_DATA_IN_CODE
        | macho::LC_DYLIB_CODE_SIGN_DRS
        | macho::LC_LINKER_OPTIMIZATION_HINT
        | macho::LC_ATOM_INFO
        | macho::LC_TWOLEVEL_HINTS
        | macho::LC_ENCRYPTION_INFO
        | macho::LC_ENCRYPTION_INFO_64 => &[8],
        macho::LC_DYLD_INFO | macho::LC_DYLD_INFO_ONLY => &[8, 16, 24, 32, 40],
        _ => &[],
    }
}

/// A section of an entry, placed in a segment of the collection.
struct Placed {
    section: macho::Section64<Endianness>,
    /// The entry it belongs to, and its number there counted from one.
    entry: usize,
    number: usize,
}

/// What the entries hold, gathered for the rebuilt file.
#[derive(Default)]
struct Gathered<'data> {
    /// For each segment of the collection, the sections inside it.
    placed: Vec<Vec<Placed>>,
    /// Each entry's symbols and the string table they name.
    symbols: Vec<(&'data [macho::Nlist64<Endianness>], &'data [u8])>,
    symbol_count: usize,
    starts: Vec<u64>,
    entries: Vec<Entry>,
    /// Where the headers of the entries read so far are.
    offsets: rustc_hash::FxHashSet<u64>,
}

pub(crate) fn rebuild(bytes: &[u8]) -> Result<Rebuilt, String> {
    let endian = Endianness::Little;
    let header = MachHeader64::<Endianness>::parse(bytes, 0).map_err(error)?;
    let mut segments = Vec::new();
    let mut kept = Vec::new();
    let mut entry_headers = Vec::new();
    let mut commands = header.load_commands(endian, bytes, 0).map_err(error)?;
    while let Some(command) = commands.next().map_err(error)? {
        if let Some((segment, _)) = command.segment_64().map_err(error)? {
            segments.push(*segment);
        } else if command.cmd() == macho::LC_FILESET_ENTRY {
            let entry: &macho::FilesetEntryCommand<Endianness> = command.data().map_err(error)?;
            let id = command.string(endian, entry.entry_id).map_err(error)?;
            entry_headers.push((
                String::from_utf8_lossy(id).into_owned(),
                entry.fileoff.get(endian),
            ));
        } else if !matches!(
            command.cmd(),
            macho::LC_SYMTAB | macho::LC_DYSYMTAB | macho::LC_FUNCTION_STARTS | macho::LC_NOTE
        ) {
            kept.push((offsets(command.cmd()), command.raw_data().to_vec()));
        }
    }
    let text = segments
        .iter()
        .find(|segment| segment.segname.starts_with(b"__TEXT\0"))
        .map(|segment| segment.vmaddr.get(endian))
        .ok_or_else(|| error("no __TEXT segment"))?;
    let mut gathered = Gathered {
        placed: segments.iter().map(|_| Vec::new()).collect(),
        ..Gathered::default()
    };
    for (index, (id, offset)) in entry_headers.iter().enumerate() {
        gather(bytes, &segments, index, id, *offset, &mut gathered)
            .map_err(|cause| error(format!("{id}: {cause}")))?;
    }

    // The new header's size depends only on the section count.
    let section_size = std::mem::size_of::<macho::Section64<Endianness>>();
    let segment_size = std::mem::size_of::<macho::SegmentCommand64<Endianness>>();
    let sections: usize = gathered.placed.iter().map(Vec::len).sum();
    let commands_size = segments.len() * segment_size
        + sections * section_size
        + kept.iter().map(|(_, raw)| raw.len()).sum::<usize>()
        + std::mem::size_of::<macho::LinkeditDataCommand<Endianness>>();
    let shift = (32 + commands_size as u64).next_multiple_of(PAGE);

    let mut out = Vec::with_capacity(commands_size);
    let mut count = 0u32;
    for (segment, placed) in segments.iter().zip(&mut gathered.placed) {
        placed.sort_by_key(|placed| placed.section.addr.get(endian));
        let mut segment = *segment;
        segment
            .cmdsize
            .set(endian, (segment_size + placed.len() * section_size) as u32);
        segment.nsects.set(endian, placed.len() as u32);
        if segment.filesize.get(endian) != 0 {
            let offset = segment.fileoff.get(endian).checked_add(shift);
            segment
                .fileoff
                .set(endian, offset.ok_or_else(|| error("segment offset"))?);
        }
        out.extend_from_slice(pod::bytes_of(&segment));
        for placed in placed.iter() {
            let mut section = placed.section;
            let offset = section.offset.get(endian);
            if offset != 0 {
                let offset = u32::try_from(u64::from(offset) + shift)
                    .map_err(|_| error("section offset past 4 GiB"))?;
                section.offset.set(endian, offset);
            }
            section.reloff.set(endian, 0);
            section.nreloc.set(endian, 0);
            out.extend_from_slice(pod::bytes_of(&section));
        }
        count += 1;
    }
    for (offsets, mut raw) in kept {
        for at in offsets {
            let field = raw
                .get_mut(*at..*at + 4)
                .ok_or_else(|| error("truncated load command"))?;
            let offset = super::super::image_reads::unsigned(field, true);
            if offset != 0 {
                let moved = u32::try_from(offset + shift)
                    .map_err(|_| error("a command's data past 4 GiB"))?;
                field.copy_from_slice(&moved.to_le_bytes());
            }
        }
        out.extend_from_slice(&raw);
        count += 1;
    }

    // The merged function starts follow the collection's bytes.
    let mut tail = Vec::new();
    gathered.starts.sort_unstable();
    gathered.starts.dedup();
    let mut previous = text;
    for &start in gathered.starts.iter().filter(|start| **start > text) {
        leb128(&mut tail, start - previous);
        previous = start;
    }
    tail.push(0);
    let starts_at = u32::try_from(shift + bytes.len() as u64)
        .map_err(|_| error("function starts past 4 GiB"))?;
    let mut function_starts = macho::LinkeditDataCommand::<Endianness> {
        cmd: Default::default(),
        cmdsize: Default::default(),
        dataoff: Default::default(),
        datasize: Default::default(),
    };
    function_starts.cmd.set(endian, macho::LC_FUNCTION_STARTS);
    function_starts
        .cmdsize
        .set(endian, std::mem::size_of_val(&function_starts) as u32);
    function_starts.dataoff.set(endian, starts_at);
    function_starts.datasize.set(endian, tail.len() as u32);
    out.extend_from_slice(pod::bytes_of(&function_starts));
    count += 1;

    // Each symbol, with whether the section it names holds code.
    let flags: rustc_hash::FxHashMap<(usize, usize), macho::SectionFlags> = gathered
        .placed
        .iter()
        .flatten()
        .map(|placed| {
            (
                (placed.entry, placed.number),
                placed.section.flags.get(endian),
            )
        })
        .collect();
    let mut symbols = Vec::new();
    for (entry, (table, strings)) in gathered.symbols.iter().enumerate() {
        for symbol in table.iter() {
            if symbol.n_type.is_stab() || symbol.n_type.typ() != macho::N_SECT {
                continue;
            }
            let Some(&flags) = flags.get(&(entry, usize::from(symbol.n_sect))) else {
                continue;
            };
            let name = strings
                .get(symbol.n_strx.get(endian) as usize..)
                .and_then(|rest| rest.split(|byte| *byte == 0).next())
                .filter(|name| !name.is_empty());
            let Some(name) = name else {
                continue;
            };
            symbols.push(Symbol {
                address: symbol.n_value.get(endian),
                name: String::from_utf8_lossy(name).into_owned(),
                code: flags
                    .intersects(macho::S_ATTR_PURE_INSTRUCTIONS | macho::S_ATTR_SOME_INSTRUCTIONS),
            });
        }
    }

    let mut new_header = *header;
    new_header.filetype.set(endian, macho::MH_EXECUTE);
    new_header.ncmds.set(endian, count);
    new_header.sizeofcmds.set(endian, out.len() as u32);
    let mut rebuilt = Vec::with_capacity(shift as usize + bytes.len() + tail.len());
    rebuilt.extend_from_slice(pod::bytes_of(&new_header));
    rebuilt.extend_from_slice(&out);
    rebuilt.resize(shift as usize, 0);
    rebuilt.extend_from_slice(bytes);
    rebuilt.extend_from_slice(&tail);
    Ok(Rebuilt {
        bytes: rebuilt,
        entries: gathered.entries,
        symbols,
    })
}

/// Adds the sections, symbols and function starts of the entry whose
/// header is at `offset`.
fn gather<'data>(
    bytes: &'data [u8],
    segments: &[macho::SegmentCommand64<Endianness>],
    index: usize,
    id: &str,
    offset: u64,
    gathered: &mut Gathered<'data>,
) -> Result<(), String> {
    let endian = Endianness::Little;
    let header = MachHeader64::<Endianness>::parse(bytes, offset).map_err(|e| e.to_string())?;
    let mut commands = header
        .load_commands(endian, bytes, offset)
        .map_err(|e| e.to_string())?;
    if !gathered.offsets.insert(offset) {
        return Err("another entry has the same header".to_owned());
    }
    let mut number = 0;
    let mut ranges = Vec::new();
    let mut text = None;
    let mut starts = None;
    let mut symbols = (&[][..], &[][..]);
    while let Some(command) = commands.next().map_err(|e| e.to_string())? {
        if let Some((segment, data)) = command.segment_64().map_err(|e| e.to_string())? {
            let address = segment.vmaddr.get(endian);
            if segment.segname.starts_with(b"__TEXT\0") {
                text = Some(address);
            }
            if segment.vmsize.get(endian) != 0 {
                ranges.push(address..address.saturating_add(segment.vmsize.get(endian)));
            }
            let sections = pod::slice_from_all_bytes::<macho::Section64<Endianness>>(data)
                .map_err(|()| "segment command".to_owned())?;
            for section in sections {
                number += 1;
                let start = section.addr.get(endian);
                let end = start.saturating_add(section.size.get(endian));
                if start == end {
                    continue;
                }
                let holder = segments.iter().position(|segment| {
                    let low = segment.vmaddr.get(endian);
                    start >= low && end <= low.saturating_add(segment.vmsize.get(endian))
                });
                if let Some(holder) = holder {
                    gathered.placed[holder].push(Placed {
                        section: *section,
                        entry: index,
                        number,
                    });
                }
            }
        } else if let Some(symtab) = command.symtab().map_err(|e| e.to_string())? {
            let table: &[macho::Nlist64<Endianness>] = bytes
                .get(symtab.symoff.get(endian) as usize..)
                .and_then(|rest| {
                    pod::slice_from_bytes(rest, symtab.nsyms.get(endian) as usize)
                        .ok()
                        .map(|(table, _)| table)
                })
                .ok_or("symbol table outside the file")?;
            let start = symtab.stroff.get(endian) as usize;
            let names = bytes
                .get(start..start + symtab.strsize.get(endian) as usize)
                .ok_or("string table outside the file")?;
            symbols = (table, names);
        } else if command.cmd() == macho::LC_FUNCTION_STARTS {
            starts = Some(
                *command
                    .data::<macho::LinkeditDataCommand<Endianness>>()
                    .map_err(|e| e.to_string())?,
            );
        }
    }
    if let (Some(starts), Some(text)) = (starts, text) {
        let mut addresses = starts
            .function_starts(endian, bytes, text)
            .map_err(|e| e.to_string())?;
        while let Some(address) = addresses.next().map_err(|e| e.to_string())? {
            gathered.starts.push(address);
        }
    }
    // Entries that share a table must not multiply the work.
    gathered.symbol_count += symbols.0.len();
    if gathered.symbol_count > bytes.len() / 16 || gathered.starts.len() > bytes.len() {
        return Err("the entries' tables overlap".to_owned());
    }
    gathered.symbols.push(symbols);
    gathered.entries.push(Entry {
        id: id.to_owned(),
        ranges,
    });
    Ok(())
}

fn leb128(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        if value == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

#[cfg(test)]
mod tests;
