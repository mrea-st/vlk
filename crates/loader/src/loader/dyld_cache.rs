//! One image of a dyld shared cache, rebuilt as a standalone Mach-O file so
//! that the rest of loading reads it as any other.
//!
//! The image keeps its addresses. Its segments are copied from the cache
//! with every pointer the slide information lists decoded to its unslid
//! target, and a new `__LINKEDIT` holds its own symbols (with the local ones
//! the cache keeps apart, when it has them), function starts, data-in-code
//! entries and exports.

use std::collections::BTreeMap;
use std::path::Path;

use object::macho::MachHeader64;
use object::read::macho::{DyldCache, DyldCacheSlideInfo, MachHeader as _};
use object::{Endian as _, Endianness, ReadRef, macho};
use rustc_hash::FxHashMap;
use sha2::Digest as _;

use super::Section;
use super::container::Container;
use super::image::{Authentication, PointerKey};
use vlk_base::error::{Error, Result};

const MAGIC: &[u8] = b"dyld_v1 ";
const PAGE: u64 = 0x4000;
/// The bit of `mach_header.flags` that marks an image inside a cache.
const MH_DYLIB_IN_CACHE: u32 = 0x8000_0000;

/// An image taken out of a cache.
pub(super) struct Rebuilt {
    pub(super) bytes: Vec<u8>,
    pub(super) container: Container,
    /// SHA-256 over the cache's UUID, the image's path and `bytes`.
    pub(super) digest: [u8; 32],
    /// The signing data of the authenticated pointers, by address.
    pub(super) authenticated: BTreeMap<u64, Authentication>,
    /// What the image reaches in other images of the cache.
    pub(super) outside: outside::Outside,
}

/// Whether the file at `path` starts as a dyld shared cache does.
pub(super) fn is_cache(path: &Path) -> bool {
    use std::io::Read as _;
    let mut head = [0; MAGIC.len()];
    std::fs::File::open(path)
        .and_then(|mut file| file.read_exact(&mut head))
        .is_ok()
        && head == MAGIC
}

/// Rebuilds the image `member` names from the cache whose main file is at
/// `path`. The files are read by range, never whole.
pub(super) fn open(path: &Path, member: Option<&str>) -> Result<Rebuilt> {
    let open = |path: &Path| match std::fs::File::open(path) {
        Ok(file) => Ok(object::ReadCache::new(file)),
        Err(source) => Err(Error::Io {
            path: path.to_owned(),
            source,
        }),
    };
    let main = open(path)?;
    let suffixes = DyldCache::<Endianness, _>::subcache_suffixes(&main).map_err(invalid)?;
    let mut subcaches = Vec::with_capacity(suffixes.len());
    for suffix in &suffixes {
        let mut name = path.as_os_str().to_owned();
        name.push(suffix);
        subcaches.push(open(Path::new(&name))?);
    }
    let subcaches: Vec<_> = subcaches.iter().collect();
    rebuild(&main, &subcaches, member)
}

fn invalid(error: object::Error) -> Error {
    Error::DyldCache(error.to_string())
}

fn malformed(what: impl Into<String>) -> Error {
    Error::DyldCache(what.into())
}

/// Rebuilds an image of the cache in `main` and `subcaches`, which are in the
/// order `DyldCache::subcache_suffixes` lists them.
pub(super) fn rebuild<'data, R: ReadRef<'data>>(
    main: R,
    subcaches: &[R],
    member: Option<&str>,
) -> Result<Rebuilt> {
    let cache = DyldCache::<Endianness, R>::parse(main, subcaches).map_err(invalid)?;
    let endian = cache.endianness();
    let header = macho::DyldCacheHeader::<Endianness>::parse(main).map_err(invalid)?;
    let mut images = Vec::new();
    for image in cache.images() {
        images.push((
            image.path().map_err(invalid)?.to_owned(),
            image.info().address.get(endian),
        ));
    }
    if images.is_empty() {
        return Err(malformed(
            "the file lists no images; open the main cache file, not one of its subcaches",
        ));
    }
    let names: Vec<String> = images.iter().map(|(name, _)| name.clone()).collect();
    let Some(member) = member else {
        return Err(Error::Member(format!(
            "dyld shared cache; pick an image with --member: {}",
            names.join(", ")
        )));
    };
    let Some(&(_, address)) = images.iter().find(|(name, _)| name == member) else {
        return Err(Error::Member(format!(
            "no image \"{member}\"; images: {}",
            names.join(", ")
        )));
    };
    let space = Space::new(main, subcaches, endian)?;
    let locals = LocalSymbols::find(header, main, subcaches, endian)?;
    let mut image = rebuild_image(&space, locals.as_ref(), address)?;
    let mut outside = outside::names(&space, &images, &image);
    let selector_base = selector_base(&space, header, main)?;
    for (address, bytes) in outside::strings(&space, &image, selector_base) {
        image.bytes.resize(image.bytes.len().next_multiple_of(8), 0);
        outside.strings.push(Section {
            name: "__cache_strings".to_owned(),
            vaddr: address,
            size: bytes.len() as u64,
            file_offset: Some(image.bytes.len() as u64),
            file_size: bytes.len() as u64,
            executable: false,
            loaded: true,
            read_only: true,
        });
        image.bytes.extend_from_slice(bytes);
    }
    outside.selector_base = selector_base;
    let mut digest = sha2::Sha256::new();
    digest.update(header.uuid);
    digest.update(member.as_bytes());
    digest.update(&image.bytes);
    Ok(Rebuilt {
        bytes: image.bytes,
        container: Container {
            format: "dyld cache",
            member: member.to_owned(),
            members: names,
            notes: if locals.is_some() {
                Vec::new()
            } else {
                vec![
                    "the cache keeps no local symbols: names come from exports and the image's symbol table"
                        .to_owned(),
                ]
            },
        },
        digest: digest.finalize().into(),
        authenticated: image.authenticated,
        outside,
    })
}

/// The address of the cache's first mapping, which its offsets count from.
fn base_address<'data, R: ReadRef<'data>>(
    header: &macho::DyldCacheHeader<Endianness>,
    main: R,
    endian: Endianness,
) -> Result<Option<u64>> {
    Ok(match header.mappings(endian, main).map_err(invalid)? {
        object::read::macho::DyldCacheMappingSlice::V1(list) => {
            list.first().map(|mapping| mapping.address.get(endian))
        }
        object::read::macho::DyldCacheMappingSlice::V2(list) => {
            list.first().map(|mapping| mapping.address.get(endian))
        }
        _ => None,
    })
}

/// The address Objective-C method lists of the cache give their selectors
/// as offsets from, when their flags say so.
fn selector_base<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    header: &macho::DyldCacheHeader<Endianness>,
    main: R,
) -> Result<Option<u64>> {
    let endian = space.endian;
    // `relativeMethodSelectorBaseAddressOffset` of the optimization header.
    const SELECTOR_BASE: u64 = 0x30;
    if u64::from(header.mapping_offset.get(endian))
        <= std::mem::offset_of!(macho::DyldCacheHeader<Endianness>, objc_opts_size) as u64
        || header.objc_opts_size.get(endian) < SELECTOR_BASE + 8
    {
        return Ok(None);
    }
    let Some(base) = base_address(header, main, endian)? else {
        return Ok(None);
    };
    let field = space.read(
        base.wrapping_add(header.objc_opts_offset.get(endian))
            .wrapping_add(SELECTOR_BASE),
        8,
    )?;
    let offset = endian.read_u64(field.try_into().expect("8"));
    Ok((offset != 0).then(|| base.wrapping_add(offset)))
}

/// A range of the cache's addresses held in one of its files.
struct Mapping<'data, R: ReadRef<'data>> {
    address: u64,
    size: u64,
    file_offset: u64,
    data: R,
    slide: DyldCacheSlideInfo<'data, Endianness>,
    /// Slide information of the first version, which the cache's pointers
    /// need not be decoded for: they hold their unslid targets.
    bitmaps: Option<Bitmaps<'data>>,
    /// It holds only the branch stubs the builder puts between images.
    stubs: bool,
}

/// The first version of slide information: for each page, a bitmap of
/// the four-byte words that start a pointer.
struct Bitmaps<'data> {
    /// For each page, the index of its bitmap.
    pages: &'data [object::U16<Endianness>],
    bitmaps: &'data [u8],
    bitmap_size: usize,
}

impl<'data> Bitmaps<'data> {
    /// The slide information at `offset` in `data`, when it is of the
    /// first version.
    fn read<R: ReadRef<'data>>(data: R, offset: u64, endian: Endianness) -> Result<Option<Self>> {
        let header = data
            .read_bytes_at(offset, 24)
            .map_err(|()| malformed("slide information"))?;
        let field = |at: usize| endian.read_u32(header[at..at + 4].try_into().expect("4"));
        if field(0) != 1 {
            return Ok(None);
        }
        let (pages_offset, pages_count) = (field(4), field(8));
        let (bitmaps_offset, bitmaps_count, bitmap_size) = (field(12), field(16), field(20));
        if bitmap_size == 0 {
            return Err(malformed("slide information with empty bitmaps"));
        }
        let pages = offset
            .checked_add(u64::from(pages_offset))
            .and_then(|at| data.read_slice_at(at, pages_count as usize).ok())
            .ok_or_else(|| malformed("slide information pages"))?;
        let bitmaps = offset
            .checked_add(u64::from(bitmaps_offset))
            .and_then(|at| {
                let size = u64::from(bitmaps_count) * u64::from(bitmap_size);
                data.read_bytes_at(at, size).ok()
            })
            .ok_or_else(|| malformed("slide information bitmaps"))?;
        Ok(Some(Self {
            pages,
            bitmaps,
            bitmap_size: bitmap_size as usize,
        }))
    }

    /// How many bytes of the mapping a bitmap covers: a bit for each word.
    fn page_size(&self) -> u64 {
        self.bitmap_size as u64 * 8 * 4
    }

    /// The offsets in the mapping of the words that start a pointer, on
    /// the pages that hold the offsets `range`.
    fn pointers(
        &self,
        endian: Endianness,
        range: std::ops::Range<u64>,
    ) -> impl Iterator<Item = u64> + '_ {
        let first = (range.start / self.page_size()) as usize;
        let last = range.end.div_ceil(self.page_size()) as usize;
        let pages = self
            .pages
            .get(first..last.min(self.pages.len()))
            .unwrap_or(&[]);
        pages.iter().zip(first..).flat_map(move |(index, page)| {
            let start = usize::from(index.get(endian)) * self.bitmap_size;
            let bitmap = self
                .bitmaps
                .get(start..start + self.bitmap_size)
                .unwrap_or(&[]);
            let page_start = page as u64 * self.page_size();
            bitmap.iter().enumerate().flat_map(move |(byte, bits)| {
                (0..8)
                    .filter(move |bit| bits >> bit & 1 == 1)
                    .map(move |bit| page_start + (byte as u64 * 8 + bit) * 4)
            })
        })
    }
}

/// The cache's address space, over all of its files.
struct Space<'data, R: ReadRef<'data>> {
    endian: Endianness,
    mappings: Vec<Mapping<'data, R>>,
}

impl<'data, R: ReadRef<'data>> Space<'data, R> {
    fn new(main: R, subcaches: &[R], endian: Endianness) -> Result<Self> {
        let mut mappings = Vec::new();
        for &data in std::iter::once(&main).chain(subcaches) {
            let header = macho::DyldCacheHeader::<Endianness>::parse(data).map_err(invalid)?;
            match header.mappings(endian, data).map_err(invalid)? {
                object::read::macho::DyldCacheMappingSlice::V1(list) => {
                    // A cache of this form slides only its second mapping,
                    // the writable data, with the information its header
                    // points at.
                    let slide_offset = header.slide_info_offset_unused.get(endian);
                    let slide_size = header.slide_info_size_unused.get(endian);
                    for (index, mapping) in list.iter().enumerate() {
                        let bitmaps = if index == 1 && slide_size != 0 {
                            Bitmaps::read(data, slide_offset, endian)?
                        } else {
                            None
                        };
                        mappings.push(Mapping {
                            address: mapping.address.get(endian),
                            size: mapping.size.get(endian),
                            file_offset: mapping.file_offset.get(endian),
                            data,
                            slide: DyldCacheSlideInfo::None,
                            bitmaps,
                            stubs: false,
                        });
                    }
                }
                object::read::macho::DyldCacheMappingSlice::V2(list) => {
                    for mapping in list {
                        let slide_offset = mapping.slide_info_file_offset.get(endian);
                        let bitmaps = if mapping.slide_info_file_size.get(endian) != 0 {
                            Bitmaps::read(data, slide_offset, endian)?
                        } else {
                            None
                        };
                        let slide = if bitmaps.is_some() {
                            DyldCacheSlideInfo::None
                        } else {
                            mapping.slide(endian, data).map_err(invalid)?
                        };
                        mappings.push(Mapping {
                            address: mapping.address.get(endian),
                            size: mapping.size.get(endian),
                            file_offset: mapping.file_offset.get(endian),
                            data,
                            slide,
                            bitmaps,
                            stubs: mapping
                                .flags
                                .get(endian)
                                .contains(macho::DYLD_CACHE_MAPPING_TEXT_STUBS),
                        });
                    }
                }
                _ => return Err(malformed("unknown mapping table")),
            }
        }
        if mappings.iter().any(|mapping: &Mapping<'_, R>| {
            mapping.address.checked_add(mapping.size).is_none()
                || mapping.file_offset.checked_add(mapping.size).is_none()
        }) {
            return Err(malformed("a mapping passes the end of the address space"));
        }
        Ok(Self { endian, mappings })
    }

    fn mapping(&self, address: u64) -> Option<&Mapping<'data, R>> {
        self.mappings
            .iter()
            .find(|mapping| address.wrapping_sub(mapping.address) < mapping.size)
    }

    /// The `size` bytes at `address`, which one mapping must hold.
    fn read(&self, address: u64, size: u64) -> Result<&'data [u8]> {
        let unmapped = || malformed(format!("{size:#x} bytes at {address:#x} are not mapped"));
        let mapping = self.mapping(address).ok_or_else(unmapped)?;
        let offset = address - mapping.address;
        if size > mapping.size - offset {
            return Err(unmapped());
        }
        mapping
            .data
            .read_bytes_at(mapping.file_offset + offset, size)
            .map_err(|()| unmapped())
    }

    /// The unslid value of the pointer at `address`.
    fn pointer(&self, address: u64) -> Option<u64> {
        let mapping = self.mapping(address)?;
        let raw = self.read(address, 8).ok()?;
        let raw = self.endian.read_u64(raw.try_into().ok()?);
        match mapping.slide {
            DyldCacheSlideInfo::None => Some(raw),
            ref slide => decode(slide, self.endian, raw).map(|decoded| decoded.value),
        }
    }

    /// The NUL-terminated string at `address`, without its NUL.
    fn string(&self, address: u64) -> Option<&'data [u8]> {
        let mapping = self.mapping(address)?;
        let start = mapping.file_offset + (address - mapping.address);
        let end = mapping.file_offset + mapping.size;
        mapping.data.read_bytes_at_until(start..end, 0).ok()
    }
}

/// The local symbols a cache keeps apart from its images' symbol tables,
/// in its main file or in a `.symbols` file.
struct LocalSymbols<'data> {
    nlists: &'data [u8],
    strings: &'data [u8],
    /// For each image, by the offset of its header from the cache's base:
    /// the index of its first symbol and their count.
    entries: FxHashMap<u64, (u32, u32)>,
    base: u64,
}

impl<'data> LocalSymbols<'data> {
    fn find<R: ReadRef<'data>>(
        header: &macho::DyldCacheHeader<Endianness>,
        main: R,
        subcaches: &[R],
        endian: Endianness,
    ) -> Result<Option<Self>> {
        let Some(base) = base_address(header, main, endian)? else {
            return Ok(None);
        };
        // `DyldCache::subcache_suffixes` puts the `.symbols` file last.
        let file = match (header.symbols_subcache_uuid(endian), subcaches.last()) {
            (Some(_), Some(&symbols)) => symbols,
            _ => main,
        };
        let file_header = macho::DyldCacheHeader::<Endianness>::parse(file).map_err(invalid)?;
        let offset = file_header.local_symbols_offset.get(endian);
        if offset == 0 || file_header.local_symbols_size.get(endian) == 0 {
            return Ok(None);
        }
        let truncated = || malformed("truncated local symbols");
        let info = file.read_bytes_at(offset, 24).map_err(|()| truncated())?;
        let field = |index: usize| {
            u64::from(endian.read_u32(info[index * 4..index * 4 + 4].try_into().expect("4")))
        };
        let [
            nlist_offset,
            nlist_count,
            strings_offset,
            strings_size,
            entries_offset,
            entries_count,
        ] = [0, 1, 2, 3, 4, 5].map(field);
        let read = |start: u64, size: u64| {
            offset
                .checked_add(start)
                .and_then(|at| file.read_bytes_at(at, size).ok())
                .ok_or_else(truncated)
        };
        let nlists = read(nlist_offset, nlist_count * 16)?;
        let strings = read(strings_offset, strings_size)?;
        // Caches since the `.symbols` file gave each entry a 64-bit offset.
        let wide = u64::from(header.mapping_offset.get(endian))
            > std::mem::offset_of!(macho::DyldCacheHeader<Endianness>, symbol_file_uuid) as u64;
        let stride = if wide { 16 } else { 12 };
        let table = read(entries_offset, entries_count * stride)?;
        let mut entries = FxHashMap::default();
        for entry in table.chunks_exact(stride as usize) {
            let word = |at: usize| endian.read_u32(entry[at..at + 4].try_into().expect("4"));
            let (image, rest) = if wide {
                (endian.read_u64(entry[..8].try_into().expect("8")), 8)
            } else {
                (u64::from(word(0)), 4)
            };
            entries.insert(image, (word(rest), word(rest + 4)));
        }
        Ok(Some(Self {
            nlists,
            strings,
            entries,
            base,
        }))
    }

    /// The image's local symbols and the string table their names index.
    fn of(&self, header_address: u64) -> Option<(&'data [u8], &'data [u8])> {
        let &(start, count) = self.entries.get(&header_address.wrapping_sub(self.base))?;
        let start = usize::try_from(start).ok()?.checked_mul(16)?;
        let end = start.checked_add(usize::try_from(count).ok()?.checked_mul(16)?)?;
        Some((self.nlists.get(start..end)?, self.strings))
    }
}

/// A segment of the image, with where the rebuilt file puts it.
struct Segment<'data> {
    command: &'data macho::SegmentCommand64<Endianness>,
    sections: &'data [macho::Section64<Endianness>],
    file_offset: u64,
}

/// The rebuilt file's `__LINKEDIT`, and where each table lies in it.
#[derive(Default)]
struct Linkedit {
    bytes: Vec<u8>,
    function_starts: (u32, u32),
    data_in_code: (u32, u32),
    exports: (u32, u32),
    symbols: (u32, u32),
    indirect: (u32, u32),
    strings: (u32, u32),
    /// The number of symbols before the image's external ones: the local
    /// symbols now in the table.
    locals: u32,
}

/// An image's header and the load commands the rebuilt file needs.
struct Parsed<'data> {
    header: &'data MachHeader64<Endianness>,
    /// The header and its load commands.
    head: &'data [u8],
    segments: Vec<Segment<'data>>,
    linkedit: &'data macho::SegmentCommand64<Endianness>,
    symtab: Option<&'data macho::SymtabCommand<Endianness>>,
    dysymtab: Option<&'data macho::DysymtabCommand<Endianness>>,
    /// The function starts, data-in-code and exports tables: the command
    /// each is for, and its offset and size.
    tables: Vec<(macho::LoadCommandType, u64, u64)>,
    /// The install names of the libraries it loads or re-exports.
    libraries: Vec<&'data [u8]>,
}

impl Parsed<'_> {
    /// The address of the `size` bytes at `offset` in the `__LINKEDIT`
    /// segment, which the image's tables give their places by.
    fn linkedit_address(&self, endian: Endianness, offset: u64, size: u64) -> Result<u64> {
        let segment = self.linkedit;
        let start = offset
            .checked_sub(segment.fileoff.get(endian))
            .filter(|start| {
                start
                    .checked_add(size)
                    .is_some_and(|end| end <= segment.filesize.get(endian))
            })
            .and_then(|start| segment.vmaddr.get(endian).checked_add(start));
        start.ok_or_else(|| malformed(format!("table at offset {offset:#x} is outside __LINKEDIT")))
    }

    fn exports(&self) -> Option<(u64, u64)> {
        self.table(macho::LC_DYLD_EXPORTS_TRIE)
    }

    /// The offset and size of the table `command` names, when not empty.
    fn table(&self, command: macho::LoadCommandType) -> Option<(u64, u64)> {
        self.tables
            .iter()
            .find(|(kind, _, size)| *kind == command && *size != 0)
            .map(|&(_, offset, size)| (offset, size))
    }
}

fn parse_image<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    address: u64,
) -> Result<Parsed<'data>> {
    let endian = space.endian;
    let head = space.read(address, 32)?;
    let header = MachHeader64::<Endianness>::parse(head, 0).map_err(invalid)?;
    if !header.is_type_64() {
        return Err(malformed("only caches of 64-bit images are supported"));
    }
    let head = space.read(address, 32 + u64::from(header.sizeofcmds(endian)))?;
    let header = MachHeader64::<Endianness>::parse(head, 0).map_err(invalid)?;
    let mut segments = Vec::new();
    let mut linkedit = None;
    let mut symtab = None;
    let mut dysymtab = None;
    let mut tables = Vec::new();
    let mut libraries = Vec::new();
    let mut commands = header.load_commands(endian, head, 0).map_err(invalid)?;
    while let Some(command) = commands.next().map_err(invalid)? {
        if let Some((segment, data)) = command.segment_64().map_err(invalid)? {
            let sections = object::pod::slice_from_all_bytes::<macho::Section64<Endianness>>(data)
                .map_err(|()| malformed("segment command"))?;
            if &segment.segname[..11] == b"__LINKEDIT\0" {
                linkedit = Some(segment);
            }
            segments.push(Segment {
                command: segment,
                sections,
                file_offset: 0,
            });
        } else if let Some(command) = command.symtab().map_err(invalid)? {
            symtab = Some(command);
        } else if let Some(command) = command.dysymtab().map_err(invalid)? {
            dysymtab = Some(command);
        } else if matches!(
            command.cmd(),
            macho::LC_FUNCTION_STARTS | macho::LC_DATA_IN_CODE | macho::LC_DYLD_EXPORTS_TRIE
        ) {
            let table: &macho::LinkeditDataCommand<Endianness> = command.data().map_err(invalid)?;
            tables.push((
                command.cmd(),
                u64::from(table.dataoff.get(endian)),
                u64::from(table.datasize.get(endian)),
            ));
        } else if let Some(info) = command.dyld_info().map_err(invalid)? {
            tables.push((
                macho::LC_DYLD_EXPORTS_TRIE,
                u64::from(info.export_off.get(endian)),
                u64::from(info.export_size.get(endian)),
            ));
        } else if matches!(
            command.cmd(),
            macho::LC_LOAD_DYLIB
                | macho::LC_LOAD_WEAK_DYLIB
                | macho::LC_REEXPORT_DYLIB
                | macho::LC_LOAD_UPWARD_DYLIB
        ) && let Some(library) = command.dylib().map_err(invalid)?
        {
            libraries.push(
                command
                    .string(endian, library.dylib.name)
                    .map_err(invalid)?,
            );
        }
    }
    let Some(linkedit) = linkedit else {
        return Err(malformed("the image has no __LINKEDIT segment"));
    };
    Ok(Parsed {
        header,
        head,
        segments,
        linkedit,
        symtab,
        dysymtab,
        tables,
        libraries,
    })
}

/// An image rebuilt as a standalone file.
struct Image<'data> {
    bytes: Vec<u8>,
    authenticated: BTreeMap<u64, Authentication>,
    /// The decoded pointers in the image, by address.
    pointers: BTreeMap<u64, u64>,
    /// The address ranges of its segments.
    ranges: Vec<std::ops::Range<u64>>,
    /// Its executable sections: the address of each and its bytes.
    code: Vec<(u64, std::ops::Range<usize>)>,
    /// Its sections with bytes: the name of each, its address and its
    /// bytes.
    sections: Vec<(&'data [u8], u64, std::ops::Range<usize>)>,
    libraries: Vec<&'data [u8]>,
    /// Its code is x86-64 rather than `AArch64`.
    x86_64: bool,
}

fn rebuild_image<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    locals: Option<&LocalSymbols<'data>>,
    address: u64,
) -> Result<Image<'data>> {
    let endian = space.endian;
    let mut parsed = parse_image(space, address)?;
    let linkedit_segment = parsed.linkedit;
    let copied = |segment: &Segment<'_>| {
        segment.command.segname != linkedit_segment.segname
            && segment.command.filesize.get(endian) != 0
    };

    let commands_end = 32 + u64::from(parsed.header.sizeofcmds(endian));
    // The segments, at their new offsets: `__TEXT` first, with the header.
    let mut bytes = Vec::new();
    let mut ranges = Vec::new();
    let mut code = Vec::new();
    let mut sections = Vec::new();
    for segment in &mut parsed.segments {
        let command = segment.command;
        let vmaddr = command.vmaddr.get(endian);
        ranges.push(vmaddr..vmaddr.saturating_add(command.vmsize.get(endian)));
        if !copied(segment) {
            continue;
        }
        if bytes.is_empty() && vmaddr != address {
            return Err(malformed(
                "the image's first segment does not start at its header",
            ));
        }
        let size = command.filesize.get(endian).min(command.vmsize.get(endian));
        if bytes.is_empty() && size < commands_end {
            return Err(malformed(
                "the image's first segment does not hold its load commands",
            ));
        }
        bytes.resize((bytes.len() as u64).next_multiple_of(PAGE) as usize, 0);
        segment.file_offset = bytes.len() as u64;
        bytes.extend_from_slice(space.read(vmaddr, size)?);
        for section in segment.sections {
            let flags = section.flags.get(endian);
            let start = section.addr.get(endian);
            let place = start.checked_sub(vmaddr).and_then(|offset| {
                let place = segment.file_offset.checked_add(offset)?;
                let end = place.checked_add(section.size.get(endian))?;
                (end <= bytes.len() as u64).then_some(place as usize..end as usize)
            });
            let Some(place) = place else {
                continue;
            };
            if flags.intersects(macho::S_ATTR_PURE_INSTRUCTIONS | macho::S_ATTR_SOME_INSTRUCTIONS) {
                code.push((start, place.clone()));
            }
            sections.push((object::read::macho::Section::name(section), start, place));
        }
    }
    let mut authenticated = BTreeMap::new();
    let mut pointers = BTreeMap::new();
    for segment in parsed.segments.iter().filter(|segment| copied(segment)) {
        let command = segment.command;
        let start = command.vmaddr.get(endian);
        let size = command.filesize.get(endian).min(command.vmsize.get(endian));
        let place = segment.file_offset as usize;
        slide_pointers(
            space,
            start..start + size,
            &mut bytes[place..place + size as usize],
            &mut authenticated,
            &mut pointers,
        )?;
    }

    let linkedit = linkedit(space, locals.and_then(|locals| locals.of(address)), &parsed)?;
    bytes.resize((bytes.len() as u64).next_multiple_of(PAGE) as usize, 0);
    let linkedit_offset = bytes.len() as u64;
    bytes.extend_from_slice(&linkedit.bytes);
    if u32::try_from(bytes.len()).is_err() {
        return Err(malformed("the image is larger than 4 GiB"));
    }

    let header = parsed.header;
    let (commands, count) = rewrite_commands(endian, &parsed, linkedit_offset, &linkedit)?;
    let mut new_header = *header;
    new_header.ncmds.set(endian, count);
    new_header.sizeofcmds.set(endian, commands.len() as u32);
    new_header.flags.set(
        endian,
        macho::FileFlags(header.flags(endian).0 & !MH_DYLIB_IN_CACHE),
    );
    bytes[..32].copy_from_slice(object::pod::bytes_of(&new_header));
    bytes[32..32 + commands.len()].copy_from_slice(&commands);
    bytes[32 + commands.len()..commands_end as usize].fill(0);
    Ok(Image {
        bytes,
        authenticated,
        pointers,
        ranges,
        code,
        sections,
        libraries: parsed.libraries,
        x86_64: header.cputype(endian) == macho::CPU_TYPE_X86_64,
    })
}

/// Decodes the pointers the slide information lists in `range`, whose
/// bytes are `out`, to their unslid targets.
fn slide_pointers<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    range: std::ops::Range<u64>,
    out: &mut [u8],
    authenticated: &mut BTreeMap<u64, Authentication>,
    pointers: &mut BTreeMap<u64, u64>,
) -> Result<()> {
    let endian = space.endian;
    for mapping in &space.mappings {
        let start = range.start.max(mapping.address);
        let end = range.end.min(mapping.address + mapping.size);
        if start >= end {
            continue;
        }
        if let Some(bitmaps) = &mapping.bitmaps {
            for offset in bitmaps.pointers(endian, start - mapping.address..end - mapping.address) {
                let address = mapping.address.wrapping_add(offset);
                if address < start || end.saturating_sub(address) < 8 {
                    continue;
                }
                let place = (address - range.start) as usize;
                let value = endian.read_u64(out[place..place + 8].try_into().expect("8"));
                pointers.insert(address, value);
                authenticated.remove(&address);
            }
            continue;
        }
        let page_size = match mapping.slide {
            DyldCacheSlideInfo::None => continue,
            DyldCacheSlideInfo::V2 { slide, .. } => slide.page_size.get(endian),
            DyldCacheSlideInfo::V3 { slide, .. } => slide.page_size.get(endian),
            DyldCacheSlideInfo::V5 { slide, .. } => slide.page_size.get(endian),
            _ => return Err(malformed("unsupported slide information")),
        };
        let page_size = u64::from(page_size);
        if page_size == 0 {
            return Err(malformed("slide information with no page size"));
        }
        let first = (start - mapping.address) / page_size;
        let last = (end - 1 - mapping.address) / page_size;
        for page in first..=last {
            let page_address = mapping.address + page * page_size;
            let page_bytes = space.read(
                page_address,
                page_size.min(mapping.address + mapping.size - page_address),
            )?;
            let mut write = |offset: u64, decoded: Decoded| {
                let address = page_address + offset;
                if address < range.start || range.end.saturating_sub(address) < 8 {
                    return;
                }
                let place = (address - range.start) as usize;
                out[place..place + 8].copy_from_slice(&decoded.value.to_le_bytes());
                pointers.insert(address, decoded.value);
                match decoded.auth {
                    Some(auth) => authenticated.insert(address, auth),
                    None => authenticated.remove(&address),
                };
            };
            page_pointers(&mapping.slide, endian, page, page_bytes, &mut write)?;
        }
    }
    Ok(())
}

/// A slid pointer decoded: its unslid value, its signing data, and how
/// many bytes on the next pointer of its chain lies, or zero at the end.
struct Decoded {
    value: u64,
    auth: Option<Authentication>,
    next: u64,
}

/// Decodes the raw pointer `raw` of a mapping whose slide information is
/// `slide`.
fn decode(
    slide: &DyldCacheSlideInfo<'_, Endianness>,
    endian: Endianness,
    raw: u64,
) -> Option<Decoded> {
    Some(match *slide {
        DyldCacheSlideInfo::V2 { slide, .. } => {
            let delta_mask = slide.delta_mask.get(endian);
            let value = raw & !delta_mask;
            Decoded {
                value: if value == 0 {
                    0
                } else {
                    value.wrapping_add(slide.value_add.get(endian))
                },
                auth: None,
                next: (raw & delta_mask)
                    .checked_shr(delta_mask.trailing_zeros())
                    .unwrap_or(0)
                    .saturating_mul(4),
            }
        }
        DyldCacheSlideInfo::V3 { slide, .. } => {
            let pointer = macho::DyldCacheSlidePointer3(raw);
            let (value, auth) = if pointer.is_auth() {
                (
                    pointer
                        .runtime_offset()
                        .wrapping_add(slide.auth_value_add.get(endian)),
                    Some(Authentication {
                        key: PointerKey::from_bits(pointer.key()),
                        diversity: pointer.diversity(),
                        address_diversity: pointer.addr_div(),
                    }),
                )
            } else {
                (pointer.target() | pointer.high8() << 56, None)
            };
            Decoded {
                value,
                auth,
                next: pointer.next() * 8,
            }
        }
        DyldCacheSlideInfo::V5 { slide, .. } => {
            let pointer = macho::DyldCacheSlidePointer5(raw);
            let value = pointer
                .runtime_offset()
                .wrapping_add(slide.value_add.get(endian));
            let (value, auth) = if pointer.is_auth() {
                let key = if pointer.key_is_data() {
                    PointerKey::Da
                } else {
                    PointerKey::Ia
                };
                (
                    value,
                    Some(Authentication {
                        key,
                        diversity: pointer.diversity(),
                        address_diversity: pointer.addr_div(),
                    }),
                )
            } else {
                (value | pointer.high8() << 56, None)
            };
            Decoded {
                value,
                auth,
                next: pointer.next() * 8,
            }
        }
        _ => return None,
    })
}

/// Calls `write` with the offset of each pointer of the mapping's page
/// `page`, whose bytes are `bytes`, and the pointer decoded.
fn page_pointers(
    slide: &DyldCacheSlideInfo<'_, Endianness>,
    endian: Endianness,
    page: u64,
    bytes: &[u8],
    write: &mut dyn FnMut(u64, Decoded),
) -> Result<()> {
    let page = usize::try_from(page).map_err(|_| malformed("page index"))?;
    // Chains that share pointers must not repeat the page's work.
    let mut left = bytes.len() / 4;
    let mut chain = |mut offset: u64| -> Result<()> {
        loop {
            left = left
                .checked_sub(1)
                .ok_or_else(|| malformed("slide chains overlap"))?;
            let raw = usize::try_from(offset)
                .ok()
                .and_then(|offset| bytes.get(offset..offset.checked_add(8)?))
                .map(|field| endian.read_u64(field.try_into().expect("8")))
                .ok_or_else(|| malformed("slide chain leaves its page"))?;
            let decoded =
                decode(slide, endian, raw).ok_or_else(|| malformed("slide information"))?;
            let next = decoded.next;
            write(offset, decoded);
            if next == 0 {
                return Ok(());
            }
            offset = offset.saturating_add(next);
        }
    };
    match *slide {
        DyldCacheSlideInfo::V2 {
            page_starts,
            page_extras,
            ..
        } => {
            let Some(start) = page_starts.get(page).map(|start| start.get(endian)) else {
                return Ok(());
            };
            if start & macho::DYLD_CACHE_SLIDE_PAGE_ATTR_NO_REBASE != 0 {
                return Ok(());
            }
            if start & macho::DYLD_CACHE_SLIDE_PAGE_ATTR_EXTRA == 0 {
                return chain(u64::from(start & !macho::DYLD_CACHE_SLIDE_PAGE_ATTRS) * 4);
            }
            let mut index = usize::from(start & !macho::DYLD_CACHE_SLIDE_PAGE_ATTRS);
            loop {
                let Some(extra) = page_extras.get(index).map(|extra| extra.get(endian)) else {
                    return Err(malformed("slide extras end early"));
                };
                chain(u64::from(extra & !macho::DYLD_CACHE_SLIDE_PAGE_ATTRS) * 4)?;
                if extra & macho::DYLD_CACHE_SLIDE_PAGE_ATTR_END != 0 {
                    return Ok(());
                }
                index += 1;
            }
        }
        DyldCacheSlideInfo::V3 { page_starts, .. } | DyldCacheSlideInfo::V5 { page_starts, .. } => {
            // Both versions mark a page without pointers the same way.
            match page_starts.get(page).map(|start| start.get(endian)) {
                None | Some(macho::DYLD_CACHE_SLIDE_V3_PAGE_ATTR_NO_REBASE) => Ok(()),
                Some(start) => chain(u64::from(start)),
            }
        }
        _ => Ok(()),
    }
}

/// Builds the image's own `__LINKEDIT`: its tables copied, and its symbols
/// with a string table of only the names they use.
fn linkedit<'data, R: ReadRef<'data>>(
    space: &Space<'data, R>,
    locals: Option<(&'data [u8], &'data [u8])>,
    parsed: &Parsed<'data>,
) -> Result<Linkedit> {
    let endian = space.endian;
    let (symtab, dysymtab, tables) = (parsed.symtab, parsed.dysymtab, &parsed.tables);
    let linkedit_address = |offset, size| parsed.linkedit_address(endian, offset, size);
    let mut linkedit = Linkedit::default();
    let place = |bytes: &mut Vec<u8>, data: &[u8]| -> (u32, u32) {
        bytes.resize(bytes.len().next_multiple_of(8), 0);
        let at = bytes.len() as u32;
        bytes.extend_from_slice(data);
        (at, data.len() as u32)
    };
    for &(command, offset, size) in tables {
        if size == 0 {
            continue;
        }
        let data = space.read(linkedit_address(offset, size)?, size)?;
        let range = place(&mut linkedit.bytes, data);
        match command {
            macho::LC_FUNCTION_STARTS => linkedit.function_starts = range,
            macho::LC_DATA_IN_CODE => linkedit.data_in_code = range,
            _ => linkedit.exports = range,
        }
    }
    let Some(symtab) = symtab else {
        return Ok(linkedit);
    };
    let count = u64::from(symtab.nsyms.get(endian));
    let symbols = space.read(
        linkedit_address(u64::from(symtab.symoff.get(endian)), count * 16)?,
        count * 16,
    )?;
    let string_size = u64::from(symtab.strsize.get(endian));
    let strings = linkedit_address(u64::from(symtab.stroff.get(endian)), string_size)?;
    let (own_locals, own_local_count) = dysymtab.map_or((0, 0), |dysymtab| {
        (
            dysymtab.ilocalsym.get(endian),
            dysymtab.nlocalsym.get(endian),
        )
    });
    // Local symbols kept apart replace the image's own, which the cache
    // builder leaves as placeholders.
    let (locals, replaced) = match locals {
        Some((nlists, names)) => (
            Some((nlists, names)),
            own_locals
                ..own_locals
                    .checked_add(own_local_count)
                    .ok_or_else(|| malformed("local symbol range"))?,
        ),
        None => (None, 0..0),
    };
    let mut table = Vec::new();
    let mut names = vec![0u8];
    let mut offsets: FxHashMap<&[u8], u32> = FxHashMap::default();
    let mut name_offset = |name: &'data [u8], names: &mut Vec<u8>| -> u32 {
        if name.is_empty() {
            return 0;
        }
        *offsets.entry(name).or_insert_with(|| {
            let at = names.len() as u32;
            names.extend_from_slice(name);
            names.push(0);
            at
        })
    };
    let mut add = |nlist: &[u8], name: &'data [u8], table: &mut Vec<u8>, names: &mut Vec<u8>| {
        let mut entry = nlist.to_vec();
        entry[..4].copy_from_slice(&endian.write_u32(name_offset(name, names)));
        table.extend_from_slice(&entry);
    };
    let mut local_count = 0;
    if let Some((nlists, local_names)) = locals {
        for nlist in nlists.as_chunks::<16>().0 {
            let name = endian.read_u32(nlist[..4].try_into().expect("4")) as usize;
            let name = local_names
                .get(name..)
                .and_then(|rest| rest.split(|byte| *byte == 0).next())
                .unwrap_or_default();
            add(nlist, name, &mut table, &mut names);
            local_count += 1;
        }
    }
    for (index, nlist) in symbols.as_chunks::<16>().0.iter().enumerate() {
        if replaced.contains(&(index as u32)) {
            continue;
        }
        let name = u64::from(endian.read_u32(nlist[..4].try_into().expect("4")));
        let name = if name < string_size {
            space.string(strings + name).unwrap_or_default()
        } else {
            &[]
        };
        add(nlist, name, &mut table, &mut names);
    }
    // Symbol indices past the replaced locals move by the difference.
    linkedit.locals = local_count;
    let moved = |index: u32| -> u32 {
        if index >= replaced.end {
            index - replaced.len() as u32 + local_count
        } else {
            index
        }
    };
    linkedit.symbols = place(&mut linkedit.bytes, &table);
    if let Some(dysymtab) = dysymtab {
        let count = u64::from(dysymtab.nindirectsyms.get(endian));
        if count != 0 {
            let indirect = space.read(
                linkedit_address(u64::from(dysymtab.indirectsymoff.get(endian)), count * 4)?,
                count * 4,
            )?;
            let mut entries = Vec::with_capacity(indirect.len());
            for entry in indirect.as_chunks::<4>().0 {
                let index = endian.read_u32(*entry);
                let flags = (macho::INDIRECT_SYMBOL_LOCAL | macho::INDIRECT_SYMBOL_ABS).0;
                let index = if index & flags != 0 {
                    index
                } else {
                    moved(index)
                };
                entries.extend_from_slice(&endian.write_u32(index));
            }
            linkedit.indirect = place(&mut linkedit.bytes, &entries);
        }
    }
    linkedit.strings = place(&mut linkedit.bytes, &names);
    Ok(linkedit)
}

/// The image's load commands for the rebuilt file, and their number.
fn rewrite_commands(
    endian: Endianness,
    parsed: &Parsed<'_>,
    linkedit_offset: u64,
    linkedit: &Linkedit,
) -> Result<(Vec<u8>, u32)> {
    let mut out = Vec::new();
    let mut count = 0;
    let mut segments = parsed.segments.iter();
    let linkedit_segment = parsed.linkedit;
    let mut commands = parsed
        .header
        .load_commands(endian, parsed.head, 0)
        .map_err(invalid)?;
    let at = |(offset, _): (u32, u32)| offset + linkedit_offset as u32;
    while let Some(command) = commands.next().map_err(invalid)? {
        let mut raw = command.raw_data().to_vec();
        match command.cmd() {
            macho::LC_SEGMENT_64 => {
                let segment = segments.next().ok_or_else(|| malformed("segment list"))?;
                let (mut new, _) =
                    object::pod::from_bytes::<macho::SegmentCommand64<Endianness>>(&raw)
                        .map(|(command, rest)| (*command, rest))
                        .map_err(|()| malformed("segment command"))?;
                if segment.command.segname == linkedit_segment.segname {
                    let size = linkedit.bytes.len() as u64;
                    new.fileoff.set(endian, linkedit_offset);
                    new.filesize.set(endian, size);
                    new.vmsize.set(endian, size.next_multiple_of(PAGE));
                } else if new.filesize.get(endian) != 0 {
                    new.fileoff.set(endian, segment.file_offset);
                }
                let header_size = std::mem::size_of::<macho::SegmentCommand64<Endianness>>();
                raw[..header_size].copy_from_slice(object::pod::bytes_of(&new));
                let vmaddr = new.vmaddr.get(endian);
                for (index, section) in segment.sections.iter().enumerate() {
                    let mut section = *section;
                    if section.offset.get(endian) != 0 {
                        // Checked reads find nothing at an offset past the file.
                        let offset = section
                            .addr
                            .get(endian)
                            .checked_sub(vmaddr)
                            .and_then(|offset| segment.file_offset.checked_add(offset))
                            .and_then(|offset| u32::try_from(offset).ok())
                            .unwrap_or(u32::MAX);
                        section.offset.set(endian, offset);
                    }
                    section.reloff.set(endian, 0);
                    section.nreloc.set(endian, 0);
                    let size = std::mem::size_of::<macho::Section64<Endianness>>();
                    let start = header_size + index * size;
                    raw[start..start + size].copy_from_slice(object::pod::bytes_of(&section));
                }
            }
            macho::LC_SYMTAB => {
                let mut new = *command
                    .data::<macho::SymtabCommand<Endianness>>()
                    .map_err(invalid)?;
                new.symoff.set(endian, at(linkedit.symbols));
                new.nsyms.set(endian, linkedit.symbols.1 / 16);
                new.stroff.set(endian, at(linkedit.strings));
                new.strsize.set(endian, linkedit.strings.1);
                raw.copy_from_slice(object::pod::bytes_of(&new));
            }
            macho::LC_DYSYMTAB => {
                let mut new = *command
                    .data::<macho::DysymtabCommand<Endianness>>()
                    .map_err(invalid)?;
                let own_locals = new.nlocalsym.get(endian);
                if linkedit.locals != 0 {
                    let shift = |value: u32| {
                        value
                            .saturating_sub(own_locals)
                            .saturating_add(linkedit.locals)
                    };
                    new.iextdefsym
                        .set(endian, shift(new.iextdefsym.get(endian)));
                    new.iundefsym.set(endian, shift(new.iundefsym.get(endian)));
                    new.ilocalsym.set(endian, 0);
                    new.nlocalsym.set(endian, linkedit.locals);
                }
                new.indirectsymoff.set(
                    endian,
                    if linkedit.indirect.1 == 0 {
                        0
                    } else {
                        at(linkedit.indirect)
                    },
                );
                new.nindirectsyms.set(endian, linkedit.indirect.1 / 4);
                for field in [
                    &mut new.tocoff,
                    &mut new.ntoc,
                    &mut new.modtaboff,
                    &mut new.nmodtab,
                    &mut new.extrefsymoff,
                    &mut new.nextrefsyms,
                    &mut new.extreloff,
                    &mut new.nextrel,
                    &mut new.locreloff,
                    &mut new.nlocrel,
                ] {
                    field.set(endian, 0);
                }
                raw.copy_from_slice(object::pod::bytes_of(&new));
            }
            macho::LC_DYLD_INFO | macho::LC_DYLD_INFO_ONLY => {
                let mut new = *command
                    .data::<macho::DyldInfoCommand<Endianness>>()
                    .map_err(invalid)?;
                for field in [
                    &mut new.rebase_off,
                    &mut new.rebase_size,
                    &mut new.bind_off,
                    &mut new.bind_size,
                    &mut new.weak_bind_off,
                    &mut new.weak_bind_size,
                    &mut new.lazy_bind_off,
                    &mut new.lazy_bind_size,
                ] {
                    field.set(endian, 0);
                }
                new.export_off.set(
                    endian,
                    if linkedit.exports.1 == 0 {
                        0
                    } else {
                        at(linkedit.exports)
                    },
                );
                new.export_size.set(endian, linkedit.exports.1);
                raw.copy_from_slice(object::pod::bytes_of(&new));
            }
            macho::LC_FUNCTION_STARTS | macho::LC_DATA_IN_CODE | macho::LC_DYLD_EXPORTS_TRIE => {
                let range = match command.cmd() {
                    macho::LC_FUNCTION_STARTS => linkedit.function_starts,
                    macho::LC_DATA_IN_CODE => linkedit.data_in_code,
                    _ => linkedit.exports,
                };
                let mut new = *command
                    .data::<macho::LinkeditDataCommand<Endianness>>()
                    .map_err(invalid)?;
                new.dataoff
                    .set(endian, if range.1 == 0 { 0 } else { at(range) });
                new.datasize.set(endian, range.1);
                raw.copy_from_slice(object::pod::bytes_of(&new));
            }
            // Tables of the cache's own layout, or of fixups and signatures
            // the decoded pointers and the copy have made void.
            macho::LC_CODE_SIGNATURE
            | macho::LC_SEGMENT_SPLIT_INFO
            | macho::LC_DYLIB_CODE_SIGN_DRS
            | macho::LC_LINKER_OPTIMIZATION_HINT
            | macho::LC_DYLD_CHAINED_FIXUPS
            | macho::LC_ATOM_INFO
            | macho::LC_FUNCTION_VARIANTS
            | macho::LC_FUNCTION_VARIANT_FIXUPS => continue,
            _ => {}
        }
        out.extend_from_slice(&raw);
        count += 1;
    }
    Ok((out, count))
}

mod outside;

pub(super) use outside::Outside;

#[cfg(test)]
mod tests;
