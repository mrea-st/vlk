//! Names for what an image of a cache reaches in the other images.
//!
//! The cache builder binds every reference between images: a pointer holds
//! its target, and a call branches to the target directly or through a stub
//! between images. Names come from the exports of the libraries the image
//! loads, followed through the libraries those load.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use object::{Endian as _, Endianness, ReadRef, macho};
use rustc_hash::{FxHashMap, FxHashSet};

use super::{DyldCacheSlideInfo, Image, Parsed, Space, parse_image, slide_pointers};
use crate::loader::argument_stubs::{ArgumentStub, Held, SEND, jumps_through};
use crate::loader::discover::Reference;
use crate::loader::objc::{SELECTOR_OFFSETS, TYPE_OFFSETS};
use crate::loader::{Scan, Section};
use vlk_arch::arch::aarch64::{added, branch_target, page};
use vlk_base::target::Isa;

/// Instructions read at a branch target to follow a stub between images.
const STUB_INSTRUCTIONS: u64 = 4;

/// What is copied and lies this close together is copied as one run, with
/// what lies between.
const GAP: u64 = 0x1000;

/// What the image reaches outside itself.
#[derive(Default)]
pub(in crate::loader) struct Outside {
    /// Functions of other images, and the stubs to them, that the image
    /// calls or points at: the address of each, its name and its size.
    pub(in crate::loader) functions: Vec<(u64, String, Option<u64>)>,
    /// Those of `functions` that send an Objective-C message: the address
    /// of each and its size.
    pub(in crate::loader) messages: Vec<(u64, ArgumentStub, u64)>,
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
    /// metadata and constant strings name and of `cells`, at their
    /// addresses.
    pub(in crate::loader) copies: Vec<Section>,
    /// The pointers outside every image that the image's code reads: the
    /// cache keeps one for all images that import a symbol. Runs of them,
    /// each at its address, with what lies between.
    pub(super) cells: Vec<(u64, Vec<u8>)>,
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

    /// Adds the exports and the code of the image `parsed`, whose header is at `address`.
    fn add<'data, R: ReadRef<'data>>(
        &mut self,
        space: &Space<'data, R>,
        parsed: &Parsed<'data>,
        path: &str,
        address: u64,
    ) {
        let endian = space.endian;
        for segment in &parsed.segments {
            for section in segment.sections {
                let flags = section.flags.get(endian);
                if flags
                    .intersects(macho::S_ATTR_PURE_INSTRUCTIONS | macho::S_ATTR_SOME_INSTRUCTIONS)
                {
                    let start = section.addr.get(endian);
                    self.code.push((
                        start..start.saturating_add(section.size.get(endian)),
                        path.to_owned(),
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
                self.starts.push(start);
            }
        }
        let Some((offset, size)) = parsed.exports() else {
            return;
        };
        let Ok(trie) = parsed
            .linkedit_address(endian, offset, size)
            .and_then(|address| space.read(address, size))
        else {
            return;
        };
        add_exports(self, endian, trie, address);
    }
}

pub(super) fn names<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    images: &[(String, u64)],
    image: &Image<'data>,
    scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>,
) -> Outside {
    let inside = |address: u64| image.ranges.iter().any(|range| range.contains(&address));
    let isa = if image.x86_64 {
        Isa::X86_64
    } else {
        Isa::AArch64
    };
    let (mut called, mut read) = (BTreeSet::new(), BTreeSet::new());
    if let Some(scan) = scan(isa) {
        for (start, place) in &image.code {
            scan.references(&image.bytes[place.clone()], *start, &mut |reference| {
                let (target, targets) = match reference {
                    Reference::Branch(target) if !image.x86_64 => (target, &mut called),
                    Reference::Branch(target) | Reference::Data(target) => (target, &mut read),
                };
                if !inside(target) {
                    targets.insert(target);
                }
            });
        }
    }
    let ends = called.iter().map(|target| destination(space, *target));
    let index = index(space, images, &image.libraries, ends.collect());
    let mut functions = BTreeMap::new();
    let mut data = BTreeMap::new();
    let mut messages = Vec::new();
    let mut cells = BTreeSet::new();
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
    for target in read {
        reached(target, &mut functions, &mut data);
        if !data.contains_key(&target) {
            cells.insert(target);
        }
    }
    for target in called {
        if functions.contains_key(&target) {
            continue;
        }
        if let Some((name, size)) = resolve(space, &index, target) {
            functions.insert(target, (name.to_owned(), size));
        } else if let Some((stub, size, name)) = message(space, &index, target) {
            functions.insert(target, (name, Some(size)));
            if let Held::Address(send) = stub.function
                && !inside(send)
            {
                functions
                    .entry(send)
                    .or_insert_with(|| (SEND.to_owned(), index.size(send)));
            }
            messages.push((target, stub, size));
        }
    }
    let (cells, shared) = read_cells(space, image, cells);
    let mut pointers = Vec::new();
    for (&slot, &value) in image.pointers.iter().chain(&shared) {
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
        messages,
        cells,
        sections,
        pointers,
        data: data.into_iter().collect(),
        ..Outside::default()
    }
}

/// Where the read-only data of a class, `class_ro_t`, points at its name, its
/// methods and its instance variables.
const CLASS_NAME: u64 = 24;
const CLASS_METHODS: u64 = 32;
const CLASS_IVARS: u64 = 48;

/// The addresses of the read-only data of the classes that the pointers in
/// `list` name, and of their metaclasses.
fn class_data(image: &Image<'_>, list: Range<u64>) -> impl Iterator<Item = u64> {
    let pointer = |address: u64| image.pointers.get(&address).copied();
    let classes = image.pointers.range(list).map(|(_, class)| *class);
    classes
        .flat_map(move |class| [Some(class), pointer(class)])
        .filter_map(move |class| Some(pointer(class?.wrapping_add(32))? & !7))
        .filter(|data| data.checked_add(CLASS_IVARS).is_some())
}

/// Where the names of the instance variables in the list at `list` are.
fn ivar_names(image: &Image<'_>, list: u64) -> impl Iterator<Item = u64> {
    let entries = (list.saturating_add(8)..).step_by(32);
    // The number of entries is not a pointer: the list ends with its pointers.
    entries.map_while(|entry| image.pointers.get(&entry.checked_add(8)?).copied())
}

/// Copies of the lists that classes keep of their method lists: the cache
/// joins those of a class with those of its categories in other images.
pub(super) fn method_lists<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    image: &Image<'data>,
) -> Vec<(u64, &'data [u8])> {
    let classes = image
        .sections
        .iter()
        .filter(|(name, ..)| *name == b"__objc_classlist");
    let lists: BTreeSet<u64> = classes
        .flat_map(|(_, start, place)| class_data(image, *start..*start + place.len() as u64))
        .filter_map(|class| image.pointers.get(&(class + CLASS_METHODS)).copied())
        .filter(|list| list & 1 != 0)
        .map(|list| list & !1)
        .collect();
    let copy = |list: u64| {
        let count = space.read(list.checked_add(4)?, 4).ok()?;
        let count = space.endian.read_u32(count.try_into().ok()?);
        Some((list, space.read(list, 8 + u64::from(count) * 8).ok()?))
    };
    lists.into_iter().filter_map(copy).collect()
}

/// Whether `address`, which follows `run`, can be copied with it.
fn near<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    image: &Image<'data>,
    run: &Range<u64>,
    address: u64,
) -> bool {
    let mapping = |address| space.mapping(address).map(|mapping| mapping.address);
    let mut segments = image.ranges.iter();
    address <= run.end + GAP
        && mapping(run.start) == mapping(address)
        && !segments.any(|segment| (run.end..address).contains(&segment.start))
}

/// The bytes of runs of pointers by where they start, and what each pointer holds.
type Cells = (Vec<(u64, Vec<u8>)>, BTreeMap<u64, u64>);

/// Runs of the pointers among `addresses` that no program writes, decoded.
fn read_cells<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    image: &Image<'data>,
    addresses: BTreeSet<u64>,
) -> Cells {
    let mut runs: Vec<Range<u64>> = Vec::new();
    for address in addresses {
        let constant = (space.mapping(address)).is_some_and(|mapping| {
            mapping.constant && !matches!(mapping.slide, DyldCacheSlideInfo::None)
        });
        if !constant || !address.is_multiple_of(8) {
            continue;
        }
        match runs.last_mut() {
            Some(run) if near(space, image, run, address) => run.end = address + 8,
            _ => runs.push(address..address + 8),
        }
    }
    let mut cells = Vec::new();
    let mut pointers = BTreeMap::new();
    for run in runs {
        let Ok(bytes) = space.read(run.start, run.end - run.start) else {
            continue;
        };
        let mut bytes = bytes.to_vec();
        if slide_pointers(space, run.clone(), &mut bytes, &mut pointers).is_ok() {
            cells.push((run.start, bytes));
        }
    }
    (cells, pointers)
}

/// Copies of the strings outside the image that its selector references, the
/// stubs `messages`, its method lists and its constant strings point at: runs of the
/// cache's bytes, each starting at its address.
pub(super) fn strings<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    image: &Image<'data>,
    selector_base: Option<u64>,
    messages: &[(u64, ArgumentStub, u64)],
) -> Vec<(u64, &'data [u8])> {
    let endian = space.endian;
    let inside = |address: u64| image.ranges.iter().any(|range| range.contains(&address));
    let selectors = messages.iter().filter_map(|(_, stub, _)| stub.selector());
    let mut addresses: Vec<u64> = selectors
        .filter_map(|held| match held {
            Held::Address(text) => Some(text),
            _ => None,
        })
        .collect();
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
                    method_list_strings(
                        endian,
                        start,
                        &image.bytes[place.clone()],
                        base,
                        &mut addresses,
                    );
                }
            }
            b"__objc_classlist" => {
                for class in class_data(image, start..end) {
                    addresses.extend(image.pointers.get(&(class + CLASS_NAME)));
                    let ivars = image.pointers.get(&(class + CLASS_IVARS));
                    addresses.extend(ivars.into_iter().flat_map(|list| ivar_names(image, *list)));
                }
            }
            _ => {}
        }
    }
    addresses.retain(|address| !inside(*address));
    addresses.sort_unstable();
    addresses.dedup();
    let mut runs: Vec<Range<u64>> = Vec::new();
    for address in addresses {
        let Some(length) = space.string(address).map(|string| string.len() as u64) else {
            continue;
        };
        let end = address + length + 1;
        match runs.last_mut() {
            Some(run) if near(space, image, run, address) => run.end = run.end.max(end),
            _ => runs.push(address..end),
        }
    }
    runs.into_iter()
        .filter_map(|run| Some((run.start, space.read(run.start, run.end - run.start).ok()?)))
        .collect()
}

/// Adds the selector addresses of the method lists in `bytes`, the
/// `__objc_methlist` section of a cache image, which follow each other from
/// `start` on, and those of the types of the methods.
/// Lists of relative entries whose selectors or types are offsets from `base`
/// say so in their flags.
fn method_list_strings(
    endian: Endianness,
    start: u64,
    bytes: &[u8],
    base: u64,
    addresses: &mut Vec<u64>,
) {
    const SMALL: u32 = 0x8000_0000;
    let word = |at: usize| {
        let field = bytes.get(at..)?.first_chunk()?;
        Some(endian.read_u32(*field))
    };
    let mut at: usize = 0;
    while let (Some(flags), Some(count)) = (word(at), word(at + 4)) {
        let stride = (flags & 0xfffc) as usize;
        // Padding may align the next list.
        if stride == 0 {
            at += 4;
            continue;
        }
        let end = (count as usize)
            .checked_mul(stride)
            .and_then(|size| size.checked_add(at + 8));
        let Some(end) = end else {
            return;
        };
        if flags & (SMALL | SELECTOR_OFFSETS) == SMALL | SELECTOR_OFFSETS {
            for index in 0..count as usize {
                let entry = at + 8 + index * stride;
                let Some(selector) = word(entry) else { return };
                addresses.push(base.wrapping_add_signed(i64::from(selector as i32)));
                let Some(types) = word(entry + 4) else { return };
                let from = if flags & TYPE_OFFSETS != 0 {
                    base
                } else {
                    start.wrapping_add(entry as u64 + 4)
                };
                addresses.push(from.wrapping_add_signed(i64::from(types as i32)));
            }
        }
        at = end;
    }
}

/// The exports and code of the libraries `libraries` names, of the
/// libraries those load in turn, and of the images that hold `ends`: the
/// cache keeps copies of a library that no image loads, each near its callers.
fn index<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    images: &[(String, u64)],
    libraries: &[&[u8]],
    ends: BTreeSet<u64>,
) -> Index {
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
        index.add(space, &parsed, &String::from_utf8_lossy(path), address);
    }
    let mut starts: Vec<&(String, u64)> = images.iter().collect();
    starts.sort_unstable_by_key(|(_, address)| *address);
    for end in ends {
        let after = starts.partition_point(|(_, address)| *address <= end);
        if let Some((path, address)) = after.checked_sub(1).map(|at| starts[at])
            && seen.insert(*address)
            && let Ok(parsed) = parse_image(space, *address)
        {
            index.add(space, &parsed, path, *address);
        }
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

/// Where a branch to `target` ends, past the stub there.
fn destination<'data, R: ReadRef<'data>>(space: &Space<'data, R>, target: u64) -> u64 {
    let mut end = target;
    if let Some((stub, _)) = argument_stub(space, target)
        && let Held::Address(function) = stub.function
    {
        end = function;
    }
    follow_stub(space, end).map_or(end, |(end, _)| end)
}

/// The stub at `address` that sets arguments, and its size. The pointers of the cache
/// are bound, and may lie outside the image: those the stub reads are followed.
fn argument_stub<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    address: u64,
) -> Option<(ArgumentStub, u64)> {
    let words = (0..).step_by(4).map_while(|offset| {
        let word = space.read(address.checked_add(offset)?, 4).ok()?;
        Some(space.endian.read_u32(word.try_into().ok()?))
    });
    let (mut stub, size) = ArgumentStub::read(words, address)?;
    let held = stub.arguments.iter_mut().map(|(_, held)| held);
    for held in held.chain([&mut stub.function]) {
        if let Held::Pointer(slot) = *held {
            *held = Held::Address(space.pointer(slot)? & 0x00ff_ffff_ffff_ffff);
        }
    }
    Some((stub, size))
}

/// The stub at `address` that sends a message, its size and the name for it.
fn message<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    index: &Index,
    address: u64,
) -> Option<(ArgumentStub, u64, String)> {
    let (stub, size) = argument_stub(space, address)?;
    let (Held::Address(send), Held::Address(selector)) = (stub.function, stub.selector()?) else {
        return None;
    };
    let (name, _) = resolve(space, index, send)?;
    let selector = std::str::from_utf8(space.string(selector)?).ok()?;
    (name == SEND).then(|| (stub, size, format!("{SEND}${selector}")))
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
        if let Some(page) = page(word, pc) {
            registers[rd] = Some(page);
        } else if let Some(immediate) = added(word) {
            registers[rd] = registers[rn].map(|base| base.wrapping_add(immediate));
        } else if word & 0xffc0_0000 == 0xf940_0000 {
            // ldr (unsigned offset, 64-bit)
            let offset = u64::from((word >> 10) & 0xfff) * 8;
            registers[rd] = registers[rn].and_then(|base| space.pointer(base.wrapping_add(offset)));
        } else if jumps_through(word) {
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
