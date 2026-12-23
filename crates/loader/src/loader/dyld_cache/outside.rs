//! Names for what an image of a cache reaches in the other images.
//!
//! The cache builder binds every reference between images: a pointer holds
//! its target, and a call branches to the target directly or through a stub
//! between images. Names come from the exports of the libraries the image
//! loads, followed through the libraries those load.

use std::collections::BTreeMap;
use std::ops::Range;

use object::{Endian as _, Endianness, ReadRef, macho};
use rustc_hash::{FxHashMap, FxHashSet};

use super::{Image, Space, parse_image};
use crate::loader::Section;

/// Instructions read at a branch target to follow a stub between images.
const STUB_INSTRUCTIONS: u64 = 4;

/// What the image reaches outside itself.
#[derive(Default)]
pub(in crate::loader) struct Outside {
    /// Functions of other images, and the stubs to them, that the image
    /// calls or points at: the address of each, its name and its size.
    pub(in crate::loader) functions: Vec<(u64, String, Option<u64>)>,
    /// Sections without bytes that hold `functions`: the code of other
    /// images, and the stubs between images.
    pub(in crate::loader) sections: Vec<Section>,
    /// The image's pointers to what other images export: the address of
    /// each and the name of its target.
    pub(in crate::loader) pointers: Vec<(u64, String)>,
    /// Data of other images that the image's code addresses: the address
    /// of each and its name.
    pub(in crate::loader) data: Vec<(u64, String)>,
    /// Copies of the strings of other images the image's Objective-C
    /// metadata and constant strings name, at their addresses.
    pub(in crate::loader) strings: Vec<Section>,
    /// The address the cache's Objective-C method lists give their
    /// selectors as offsets from.
    pub(in crate::loader) selector_base: Option<u64>,
}

/// The exports of a set of images, by address, and their code.
#[derive(Default)]
struct Index {
    /// Sorted by address: each export's address and the range of its name
    /// in `names`.
    entries: Vec<(u64, Range<u32>)>,
    names: Vec<u8>,
    /// Sorted: the executable sections of the images, each with its image's
    /// path.
    code: Vec<(Range<u64>, String)>,
    /// Sorted: where the images' functions start.
    starts: Vec<u64>,
}

impl Index {
    fn name(&self, address: u64) -> Option<&str> {
        let at = self
            .entries
            .binary_search_by_key(&address, |(address, _)| *address)
            .ok()?;
        let range = &self.entries[at].1;
        std::str::from_utf8(&self.names[range.start as usize..range.end as usize]).ok()
    }

    fn code(&self, address: u64) -> Option<&(Range<u64>, String)> {
        let next = self
            .code
            .partition_point(|(range, _)| range.start <= address);
        self.code[..next]
            .last()
            .filter(|(range, _)| range.contains(&address))
    }

    /// The size of the function at `address`: up to the next function
    /// start, or the end of its code.
    fn size(&self, address: u64) -> Option<u64> {
        let (range, _) = self.code(address)?;
        let next = self.starts.partition_point(|start| *start <= address);
        let end = self
            .starts
            .get(next)
            .copied()
            .unwrap_or(range.end)
            .min(range.end);
        Some(end - address)
    }
}

pub(super) fn names<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    images: &[(String, u64)],
    image: &Image<'data>,
) -> Outside {
    let index = index(space, images, &image.libraries);
    let inside = |address: u64| image.ranges.iter().any(|range| range.contains(&address));
    let mut functions = BTreeMap::new();
    let mut data = BTreeMap::new();
    let reached = |address: u64, functions: &mut BTreeMap<_, _>, data: &mut BTreeMap<_, _>| {
        if inside(address) {
            return;
        }
        let Some(name) = index.name(address) else {
            return;
        };
        if index.code(address).is_some() {
            functions
                .entry(address)
                .or_insert_with(|| (name.to_owned(), index.size(address)));
        } else {
            data.entry(address).or_insert_with(|| name.to_owned());
        }
    };
    for (start, place) in &image.code {
        if image.x86_64 {
            for address in x86_64_references(&image.bytes[place.clone()], *start) {
                reached(address, &mut functions, &mut data);
            }
            continue;
        }
        let words = image.bytes[place.clone()].as_chunks::<4>().0;
        let mut pages = [None::<u64>; 32];
        for (position, word) in words.iter().enumerate() {
            let word = u32::from_le_bytes(*word);
            let pc = start + position as u64 * 4;
            if let Some(address) = addressed(word, pc, &mut pages) {
                reached(address, &mut functions, &mut data);
            }
            let Some(target) = branch_target(word, pc) else {
                continue;
            };
            // A call may change the registers; code after a jump may be
            // reached from elsewhere.
            pages = [None; 32];
            if inside(target) || functions.contains_key(&target) {
                continue;
            }
            if let Some((name, size)) = resolve(space, &index, target) {
                functions.insert(target, (name.to_owned(), size));
            }
        }
    }
    let mut pointers = Vec::new();
    for (&slot, &value) in &image.pointers {
        // The top byte of a pointer is a tag, not part of its address.
        let target = value & 0x00ff_ffff_ffff_ffff;
        if inside(target) {
            continue;
        }
        let Some(name) = index.name(target) else {
            continue;
        };
        pointers.push((slot, name.to_owned()));
        if index.code(target).is_some() {
            functions
                .entry(target)
                .or_insert_with(|| (name.to_owned(), index.size(target)));
        }
    }
    let mut sections: Vec<Section> = Vec::new();
    for &address in functions.keys() {
        if sections
            .last()
            .is_some_and(|section| (section.vaddr..section.vaddr + section.size).contains(&address))
        {
            continue;
        }
        let (range, name) = match index.code(address) {
            Some((range, path)) => (range.clone(), path.clone()),
            None => match space.mapping(address).filter(|mapping| mapping.stubs) {
                Some(mapping) => (
                    mapping.address..mapping.address + mapping.size,
                    "dyld cache stubs".to_owned(),
                ),
                None => (
                    address..address.saturating_add(STUB_INSTRUCTIONS * 4),
                    "dyld cache stub".to_owned(),
                ),
            },
        };
        sections.push(Section {
            name,
            vaddr: range.start,
            size: range.end - range.start,
            file_offset: None,
            file_size: 0,
            executable: true,
            loaded: true,
            read_only: true,
        });
    }
    Outside {
        functions: functions
            .into_iter()
            .map(|(address, (name, size))| (address, name, size))
            .collect(),
        sections,
        pointers,
        data: data.into_iter().collect(),
        ..Outside::default()
    }
}

/// Copies of the strings outside the image that its selector references,
/// its method lists and its constant strings point at: runs of the
/// cache's bytes, each starting at its address.
pub(super) fn strings<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    image: &Image<'data>,
    selector_base: Option<u64>,
) -> Vec<(u64, &'data [u8])> {
    let endian = space.endian;
    let inside = |address: u64| image.ranges.iter().any(|range| range.contains(&address));
    let mut addresses = Vec::new();
    for &(name, start, ref place) in &image.sections {
        let end = start + place.len() as u64;
        match name {
            b"__objc_selrefs" => {
                addresses.extend(image.pointers.range(start..end).map(|(_, value)| *value));
            }
            b"__cfstring" => {
                // Each constant string is `isa`, flags, its bytes and its length.
                addresses.extend(
                    image
                        .pointers
                        .range(start..end)
                        .filter(|(slot, _)| (*slot - start) % 32 == 16)
                        .map(|(_, value)| *value),
                );
            }
            b"__objc_methlist" => {
                if let Some(base) = selector_base {
                    method_list_selectors(
                        endian,
                        &image.bytes[place.clone()],
                        base,
                        &mut addresses,
                    );
                }
            }
            _ => {}
        }
    }
    addresses.retain(|address| !inside(*address));
    addresses.sort_unstable();
    addresses.dedup();
    // Strings close together are copied as one run, with what lies
    // between them.
    const GAP: u64 = 0x1000;
    let mut runs: Vec<Range<u64>> = Vec::new();
    for address in addresses {
        let Some(length) = space.string(address).map(|string| string.len() as u64) else {
            continue;
        };
        let end = address + length + 1;
        match runs.last_mut() {
            Some(run)
                if address <= run.end + GAP
                    && space.mapping(run.start).map(|mapping| mapping.address)
                        == space.mapping(address).map(|mapping| mapping.address) =>
            {
                run.end = run.end.max(end);
            }
            _ => runs.push(address..end),
        }
    }
    runs.into_iter()
        .filter_map(|run| Some((run.start, space.read(run.start, run.end - run.start).ok()?)))
        .collect()
}

/// Adds the selector addresses of the method lists in `bytes`, the
/// `__objc_methlist` section of a cache image, which follow each other.
/// Lists of relative entries whose selectors are offsets from `base` say so
/// in their flags.
fn method_list_selectors(endian: Endianness, bytes: &[u8], base: u64, addresses: &mut Vec<u64>) {
    const SMALL: u32 = 0x8000_0000;
    const SELECTOR_OFFSETS: u32 = 0x4000_0000;
    let word = |at: usize| {
        bytes
            .get(at..at + 4)
            .map(|field| endian.read_u32(field.try_into().expect("4")))
    };
    let mut at = 0;
    while let (Some(flags), Some(count)) = (word(at), word(at + 4)) {
        let stride = (flags & 0xfffc) as usize;
        if stride == 0 {
            return;
        }
        if flags & (SMALL | SELECTOR_OFFSETS) == SMALL | SELECTOR_OFFSETS {
            for index in 0..count as usize {
                let Some(offset) = word(at + 8 + index * stride) else {
                    return;
                };
                addresses.push(base.wrapping_add_signed(i64::from(offset as i32)));
            }
        }
        at += 8 + count as usize * stride;
    }
}

/// The exports and code of the libraries `libraries` names and of the
/// libraries those load in turn.
fn index<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    images: &[(String, u64)],
    libraries: &[&[u8]],
) -> Index {
    let endian = space.endian;
    let by_path: FxHashMap<&[u8], u64> = images
        .iter()
        .map(|(path, address)| (path.as_bytes(), *address))
        .collect();
    let mut seen = FxHashSet::default();
    let mut pending: Vec<&[u8]> = libraries.to_vec();
    let mut index = Index::default();
    while let Some(path) = pending.pop() {
        let Some(&address) = by_path.get(path) else {
            continue;
        };
        if !seen.insert(address) {
            continue;
        }
        let Ok(parsed) = parse_image(space, address) else {
            continue;
        };
        pending.extend(parsed.libraries.iter().copied());
        let path = String::from_utf8_lossy(path).into_owned();
        for segment in &parsed.segments {
            for section in segment.sections {
                let flags = section.flags.get(endian);
                if flags
                    .intersects(macho::S_ATTR_PURE_INSTRUCTIONS | macho::S_ATTR_SOME_INSTRUCTIONS)
                {
                    let start = section.addr.get(endian);
                    index.code.push((
                        start..start.saturating_add(section.size.get(endian)),
                        path.clone(),
                    ));
                }
            }
        }
        if let Some((offset, size)) = parsed.table(macho::LC_FUNCTION_STARTS)
            && let Ok(table) = parsed
                .linkedit_address(endian, offset, size)
                .and_then(|address| space.read(address, size))
        {
            let mut starts = crate::loader::macho::function_starts(table, address);
            while let Ok(starts) = &mut starts
                && let Ok(Some(start)) = starts.next()
            {
                index.starts.push(start);
            }
        }
        let Some((offset, size)) = parsed.exports() else {
            continue;
        };
        let Ok(trie) = parsed
            .linkedit_address(endian, offset, size)
            .and_then(|address| space.read(address, size))
        else {
            continue;
        };
        add_exports(&mut index, endian, trie, address);
    }
    index.starts.sort_unstable();
    index.code.sort_by_key(|(range, _)| range.start);
    index.entries.sort_by_key(|(address, _)| *address);
    // Where several images export one address, the first name is kept.
    index.entries.dedup_by_key(|(address, _)| *address);
    index
}

/// Adds the regular exports of the trie `trie` of the image whose header
/// is at `base`.
fn add_exports(index: &mut Index, endian: Endianness, trie: &[u8], base: u64) {
    let mut command = macho::LinkeditDataCommand::<Endianness> {
        cmd: Default::default(),
        cmdsize: Default::default(),
        dataoff: Default::default(),
        datasize: Default::default(),
    };
    command.cmd.set(endian, macho::LC_DYLD_EXPORTS_TRIE);
    command.datasize.set(endian, trie.len() as u32);
    let Ok(mut exports) = command.exports_trie(endian, trie) else {
        return;
    };
    for _ in 0..crate::loader::load::MAX_EXPORTS {
        let Ok(Some(export)) = exports.next() else {
            break;
        };
        let object::read::macho::ExportData::Regular { address } = *export.data() else {
            continue;
        };
        let address = match export.flags().kind() {
            macho::EXPORT_SYMBOL_FLAGS_KIND_ABSOLUTE => address,
            macho::EXPORT_SYMBOL_FLAGS_KIND_REGULAR => base.wrapping_add(address),
            _ => continue,
        };
        let start = index.names.len() as u32;
        index.names.extend_from_slice(export.name());
        index
            .entries
            .push((address, start..index.names.len() as u32));
    }
}

/// The address the instruction `word` at `pc` forms from a page an
/// `adrp` put in its base register: `add` with an immediate, or a load or
/// store at an unsigned offset. `pages` holds the page each register holds
/// from an `adrp`, and forgets one another instruction may write.
fn addressed(word: u32, pc: u64, pages: &mut [Option<u64>; 32]) -> Option<u64> {
    let rd = (word & 31) as usize;
    let rn = ((word >> 5) & 31) as usize;
    if word & 0x9f00_0000 == 0x9000_0000 {
        let immediate = ((word >> 29) & 3) | ((word >> 5) & 0x7_ffff) << 2;
        let offset = i64::from((immediate << 11) as i32 >> 11) << 12;
        pages[rd] = (pc & !0xfff).checked_add_signed(offset);
        return None;
    }
    let address = if word & 0xff80_0000 == 0x9100_0000 {
        // add (immediate, 64-bit)
        let shift = if word & (1 << 22) != 0 { 12 } else { 0 };
        pages[rn].map(|page| page.wrapping_add(u64::from((word >> 10) & 0xfff) << shift))
    } else if word & 0x3b00_0000 == 0x3900_0000 {
        // ldr, str and their narrower and float forms, unsigned offset
        let scale = (word >> 30)
            | if word & 0x0480_0000 == 0x0480_0000 {
                4
            } else {
                0
            };
        pages[rn].map(|page| page.wrapping_add(u64::from((word >> 10) & 0xfff) << scale.min(4)))
    } else {
        None
    };
    pages[rd] = None;
    let pair = word & 0x3a00_0000 == 0x2800_0000;
    if pair {
        pages[((word >> 10) & 31) as usize] = None;
    }
    if pair && word & 0x0080_0000 != 0 || word & 0x3b20_0400 == 0x3800_0400 {
        // The base register is written back.
        pages[rn] = None;
    }
    address
}

/// The addresses the x86-64 code `bytes` at `start` reaches: the targets
/// of its direct branches and the places its RIP-relative operands name.
fn x86_64_references(bytes: &[u8], start: u64) -> Vec<u64> {
    use iced_x86::{Decoder, DecoderOptions, OpKind, Register};
    let mut addresses = Vec::new();
    for instruction in Decoder::with_ip(64, bytes, start, DecoderOptions::NONE) {
        if instruction.is_invalid() {
            continue;
        }
        if matches!(instruction.op0_kind(), OpKind::NearBranch64) {
            addresses.push(instruction.near_branch64());
        } else if instruction.is_ip_rel_memory_operand()
            && instruction.memory_base() == Register::RIP
        {
            addresses.push(instruction.ip_rel_memory_address());
        }
    }
    addresses
}

/// The target of an `AArch64` `b` or `bl` at `pc`.
pub(super) fn branch_target(word: u32, pc: u64) -> Option<u64> {
    if word & 0x7c00_0000 != 0x1400_0000 {
        return None;
    }
    let offset = i64::from((word << 6) as i32 >> 6) * 4;
    pc.checked_add_signed(offset)
}

/// The name of the export a branch to `target` reaches, the export there
/// or the one a stub there jumps to, and the size of what is at `target`.
fn resolve<'index, 'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    index: &'index Index,
    target: u64,
) -> Option<(&'index str, Option<u64>)> {
    if let Some(name) = index.name(target) {
        return Some((name, index.size(target)));
    }
    let (destination, size) = follow_stub(space, target)?;
    Some((index.name(destination)?, Some(size)))
}

/// Where the stub at `address` jumps, through `b`, or through an address
/// or a pointer that `adrp`, `add` and `ldr` form and `br` or an
/// authenticating `br` takes; and the stub's size.
pub(super) fn follow_stub<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    address: u64,
) -> Option<(u64, u64)> {
    let code = space.read(address, STUB_INSTRUCTIONS * 4).ok()?;
    let mut registers = [None::<u64>; 32];
    for (position, word) in code.as_chunks::<4>().0.iter().enumerate() {
        let word = space.endian.read_u32(*word);
        let pc = address + position as u64 * 4;
        let rd = (word & 31) as usize;
        let rn = ((word >> 5) & 31) as usize;
        if word & 0x9f00_0000 == 0x9000_0000 {
            // adrp
            let immediate = ((word >> 29) & 3) | ((word >> 5) & 0x7_ffff) << 2;
            let offset = i64::from((immediate << 11) as i32 >> 11) << 12;
            registers[rd] = (pc & !0xfff).checked_add_signed(offset);
        } else if word & 0xff80_0000 == 0x9100_0000 {
            // add (immediate, 64-bit)
            let shift = if word & (1 << 22) != 0 { 12 } else { 0 };
            let immediate = u64::from((word >> 10) & 0xfff) << shift;
            registers[rd] = registers[rn].map(|base| base.wrapping_add(immediate));
        } else if word & 0xffc0_0000 == 0xf940_0000 {
            // ldr (unsigned offset, 64-bit)
            let offset = u64::from((word >> 10) & 0xfff) * 8;
            registers[rd] = registers[rn].and_then(|base| space.pointer(base.wrapping_add(offset)));
        } else if word & 0xffff_fc1f == 0xd61f_0000
            || word & 0xffff_f800 == 0xd71f_0800
            || word & 0xffff_f81f == 0xd61f_081f
        {
            // br, braa or brab, braaz or brabz
            let size = (position as u64 + 1) * 4;
            return registers[rn].map(|target| (target & 0x00ff_ffff_ffff_ffff, size));
        } else if position == 0
            && let Some(target) = branch_target(word, pc)
            && word & 0x8000_0000 == 0
        {
            return Some((target, 4));
        } else {
            return None;
        }
    }
    None
}

#[cfg(test)]
mod tests;
