//! Section headers for a linked ELF file that has none: those its program headers and its
//! dynamic table give, so that the file is read like any other.

use object::elf;
use object::read::elf::{FileHeader, ProgramHeader};
use object::{Architecture, Endian};
use std::collections::{BTreeSet, HashSet};
use std::ops::Range;

use super::discover::{Decode, Scan, Transfer, sweep};
use super::image_reads::{field, unsigned};
use super::load::isa_of;
use super::plt;
use super::relocate::fills_slot;
use super::unwind::lsda::encoding;
use vlk_base::target::Isa;

/// The file with a section header table after its contents, where it is linked and its own
/// table is missing or damaged.
pub(super) fn with_sections(
    bytes: &[u8],
    scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>,
) -> Option<Vec<u8>> {
    match object::FileKind::parse(bytes).ok()? {
        object::FileKind::Elf32 => rebuilt::<elf::FileHeader32<object::Endianness>>(bytes, scan),
        object::FileKind::Elf64 => rebuilt::<elf::FileHeader64<object::Endianness>>(bytes, scan),
        _ => None,
    }
}

struct Segment {
    /// Its place among the program headers.
    index: usize,
    kind: elf::ProgramType,
    flags: elf::ProgramFlags,
    address: u64,
    offset: u64,
    /// The bytes the file has of it, which are fewer than it says where the file is cut off.
    file_size: u64,
    size: u64,
}

impl Segment {
    fn file_part(&self) -> Range<u64> {
        self.address..self.address + self.file_size
    }
}

struct Section {
    name: String,
    kind: elf::SectionType,
    flags: elf::SectionFlags,
    address: u64,
    offset: u64,
    size: u64,
    link: &'static str,
    entry: u64,
}

struct File<'data> {
    bytes: &'data [u8],
    architecture: Architecture,
    decoder: Option<&'static dyn Decode>,
    /// The bytes of an address.
    width: usize,
    little: bool,
    segments: Vec<Segment>,
    dynamic: Vec<(u64, u64)>,
    sections: Vec<Section>,
    /// Where functions are known to start.
    functions: Vec<u64>,
}

fn rebuilt<Elf: FileHeader<Endian = object::Endianness>>(
    bytes: &[u8],
    scan: &dyn Fn(Isa) -> Option<&'static dyn Scan>,
) -> Option<Vec<u8>> {
    let header = Elf::parse(bytes).ok()?;
    let endian = header.endian().ok()?;
    if !matches!(header.e_type(endian), elf::ET_EXEC | elf::ET_DYN)
        || header
            .sections(endian, bytes)
            .is_ok_and(|sections| sections.iter().len() > 1)
    {
        return None;
    }
    let segments: Vec<Segment> = header
        .program_headers(endian, bytes)
        .ok()?
        .iter()
        .enumerate()
        .map(|(index, segment)| Segment {
            index,
            kind: segment.p_type(endian),
            flags: segment.p_flags(endian),
            address: segment.p_vaddr(endian).into(),
            offset: segment.p_offset(endian).into(),
            file_size: segment.p_filesz(endian).into(),
            size: segment.p_memsz(endian).into(),
        })
        // A loader refuses a segment with more bytes in the file than in memory.
        .filter(|segment| {
            segment.file_size <= segment.size
                && segment.address.checked_add(segment.size).is_some()
                && segment.offset.checked_add(segment.size).is_some()
        })
        .map(|segment| Segment {
            file_size: segment
                .file_size
                .min((bytes.len() as u64).saturating_sub(segment.offset)),
            ..segment
        })
        .collect();
    let wide = header.is_type_64();
    let architecture = architecture(bytes, wide)?;
    let mut file = File {
        bytes,
        architecture,
        decoder: scan(isa_of(architecture)).and_then(Scan::decoder),
        width: if wide { 8 } else { 4 },
        little: endian.is_little_endian(),
        segments,
        dynamic: Vec::new(),
        sections: Vec::new(),
        functions: vec![header.e_entry(endian).into()],
    };
    let headers = [
        (0, header.e_ehsize(endian).into()),
        (
            header.e_phoff(endian).into(),
            u64::from(header.e_phentsize(endian)) * u64::from(header.e_phnum(endian)),
        ),
    ];
    file.tables();
    file.rest(headers);
    file.written()
}

/// The offsets in the file header of the section header table's place and of the size,
/// number and names of its entries.
fn header_fields(wide: bool) -> (Range<usize>, Range<usize>) {
    if wide {
        (40..48, 58..64)
    } else {
        (32..36, 46..52)
    }
}

/// What the file header says of the architecture, without the tables it leads to.
fn architecture(bytes: &[u8], wide: bool) -> Option<Architecture> {
    let (place, entries) = header_fields(wide);
    let mut header = bytes.get(..entries.end)?.to_vec();
    // The place of the program headers and their number come before those of the sections.
    header[place.start - place.len()..place.end].fill(0);
    header[entries.start - 2..].fill(0);
    let file = object::File::parse(header.as_slice()).ok()?;
    Some(object::Object::architecture(&file))
}

impl<'data> File<'data> {
    fn loaded(&self) -> impl Iterator<Item = &Segment> {
        self.segments
            .iter()
            .filter(|segment| segment.kind == elf::PT_LOAD)
    }

    /// The loaded segment whose bytes in the file hold `address`.
    fn at(&self, address: u64) -> Option<&Segment> {
        self.loaded()
            .find(|segment| segment.file_part().contains(&address))
    }

    /// The bytes from `address` to the end of what the file has of its segment.
    fn from(&self, address: u64) -> Option<&'data [u8]> {
        let segment = self.at(address)?;
        let skipped = address - segment.address;
        let start = usize::try_from(segment.offset.checked_add(skipped)?).ok()?;
        let bytes = self.bytes.get(start..)?;
        let left = usize::try_from(segment.file_size - skipped).unwrap_or(usize::MAX);
        Some(&bytes[..bytes.len().min(left)])
    }

    fn held(&self, address: u64, size: u64) -> Option<&'data [u8]> {
        self.from(address)?.get(..usize::try_from(size).ok()?)
    }

    fn number(&self, bytes: &[u8], at: usize, width: usize) -> Option<u64> {
        field(bytes, at, width, self.little)
    }

    fn tag(&self, tag: elf::DynamicTag) -> Option<u64> {
        self.dynamic
            .iter()
            .find(|(found, _)| *found == tag.0 as u64)
            .map(|(_, value)| *value)
    }

    fn add(
        &mut self,
        name: &str,
        kind: elf::SectionType,
        range: Range<u64>,
    ) -> Option<&mut Section> {
        let size = range
            .end
            .checked_sub(range.start)
            .filter(|size| *size > 0)?;
        self.held(range.start, size)?;
        let segment = self.at(range.start)?;
        let offset = segment.offset + (range.start - segment.address);
        let mut flags = elf::SHF_ALLOC;
        if segment.flags.contains(elf::PF_W) {
            flags |= elf::SHF_WRITE;
        }
        self.sections.push(Section {
            name: name.to_owned(),
            kind,
            flags,
            address: range.start,
            offset,
            size,
            link: "",
            entry: 0,
        });
        self.sections.last_mut()
    }

    /// Adds the tables that the program headers and the dynamic table name.
    fn tables(&mut self) {
        let named: Vec<(elf::ProgramType, u64, u64)> = self
            .segments
            .iter()
            .map(|segment| (segment.kind, segment.address, segment.file_size))
            .collect();
        for (kind, address, size) in named {
            let range = address..address.saturating_add(size);
            match kind {
                elf::PT_INTERP => {
                    self.add(".interp", elf::SHT_PROGBITS, range);
                }
                elf::PT_NOTE => {
                    if let Some(name) = self.note(address) {
                        self.add(&name, elf::SHT_NOTE, range);
                    }
                }
                elf::PT_TLS => {
                    if let Some(section) = self.add(".tdata", elf::SHT_PROGBITS, range) {
                        section.flags |= elf::SHF_TLS;
                    }
                }
                elf::PT_GNU_EH_FRAME => {
                    self.add(".eh_frame_hdr", elf::SHT_PROGBITS, range);
                    if let Some(frames) = self.frames(address) {
                        self.add(".eh_frame", elf::SHT_PROGBITS, frames);
                    }
                    self.functions.extend(self.last_described(address));
                }
                elf::PT_DYNAMIC => {
                    let entry = 2 * self.width;
                    self.dynamic = self
                        .held(address, size)
                        .unwrap_or_default()
                        .chunks_exact(entry)
                        .map(|entry| {
                            let (tag, value) = entry.split_at(self.width);
                            (unsigned(tag, self.little), unsigned(value, self.little))
                        })
                        .take_while(|(tag, _)| *tag != elf::DT_NULL.0 as u64)
                        .collect();
                    if let Some(section) = self.add(".dynamic", elf::SHT_DYNAMIC, range) {
                        section.link = ".dynstr";
                        section.entry = entry as u64;
                    }
                }
                _ => {
                    let machine = match (self.architecture, kind) {
                        (Architecture::Arm, elf::PT_ARM_EXIDX) => {
                            Some((".ARM.exidx", elf::SHT_ARM_EXIDX))
                        }
                        (Architecture::Mips | Architecture::Mips64, elf::PT_MIPS_REGINFO) => {
                            Some((".reginfo", elf::SHT_MIPS_REGINFO))
                        }
                        (Architecture::Mips | Architecture::Mips64, elf::PT_MIPS_OPTIONS) => {
                            Some((".MIPS.options", elf::SHT_MIPS_OPTIONS))
                        }
                        (Architecture::Mips | Architecture::Mips64, elf::PT_MIPS_ABIFLAGS) => {
                            Some((".MIPS.abiflags", elf::SectionType(0x7000_002a)))
                        }
                        _ => None,
                    };
                    if let Some((name, kind)) = machine {
                        self.add(name, kind, range);
                    }
                }
            }
        }
        if !self
            .sections
            .iter()
            .any(|section| section.name == ".eh_frame")
            && let Some(frames) = self.unlisted_frames()
        {
            self.add(".eh_frame", elf::SHT_PROGBITS, frames);
        }
        if !self.dynamic.is_empty() {
            self.dynamic_tables();
        }
    }

    /// The name linkers give the section of the note at `address`, after its owner.
    fn note(&self, address: u64) -> Option<String> {
        let bytes = self.from(address)?;
        let length = usize::try_from(self.number(bytes, 0, 4)?).ok()?;
        let owner = std::str::from_utf8(bytes.get(12..)?.get(..length)?).ok()?;
        let owner = owner.trim_end_matches('\0').to_ascii_lowercase();
        Some(format!(".note.{owner}"))
    }

    /// Where the frame descriptions are that the header at `address` points to: from there
    /// to the zero that ends them, or as far as each is one.
    fn frames(&self, address: u64) -> Option<Range<u64>> {
        let header = self.from(address)?;
        let mut at = 4;
        let start = encoding::encoded(*header.get(1)?, address + 4, self.width as u8, |size| {
            let value = self.number(header, at, size as usize);
            at += size as usize;
            value
        })?;
        let start = if self.width == 4 {
            start & 0xffff_ffff
        } else {
            start
        };
        Some(start..start + self.records(start)?.0)
    }

    /// The frame descriptions of a file without a header for them. They begin with a common
    /// part, whose text tells how the parts that refer to it are encoded.
    fn unlisted_frames(&self) -> Option<Range<u64>> {
        self.loaded().find_map(|segment| {
            let bytes = self.from(segment.address)?;
            let first = segment.address.next_multiple_of(4);
            (first..segment.file_part().end)
                .step_by(4)
                .find_map(|start| {
                    let record = bytes.get((start - segment.address) as usize..)?;
                    let common = matches!(record.get(8..11)?, [1 | 3, b'z', b'R' | b'P' | b'L'])
                        && self.number(record, 4, 4)? == 0;
                    let (size, functions) = common.then(|| self.records(start))??;
                    (functions > 0).then_some(start..start + size)
                })
        })
    }

    /// The size of the frame descriptions at `start`, and how many of them are of functions.
    fn records(&self, start: u64) -> Option<(u64, usize)> {
        let table = self.from(start)?;
        let mut common = HashSet::new();
        let mut functions = 0;
        let mut at = 0;
        loop {
            let (mut length, mut body) = (self.number(table, at, 4)?, at + 4);
            if length == 0 {
                at = body;
                break;
            }
            if length == 0xffff_ffff {
                length = self.number(table, body, 8)?;
                body += 8;
            }
            let next = usize::try_from(length)
                .ok()
                .and_then(|length| body.checked_add(length))
                .filter(|next| *next <= table.len() && length >= 4);
            let Some(next) = next else {
                break;
            };
            let back = self.number(table, body, 4)? as usize;
            if back == 0 {
                common.insert(at);
            } else if !body
                .checked_sub(back)
                .is_some_and(|at| common.contains(&at))
            {
                break;
            } else {
                functions += 1;
            }
            at = next;
            if at == table.len() {
                break;
            }
        }
        Some((at as u64, functions))
    }

    /// The last function of the table that the header at `address` has of those with frame
    /// descriptions, in the form linkers write: sorted, by distances from the header.
    fn last_described(&self, address: u64) -> Option<u64> {
        let header = self.from(address)?;
        if !header.starts_with(&[1, 0x1b, 0x03, 0x3b]) {
            return None;
        }
        let last = usize::try_from(self.number(header, 8, 4)?.checked_sub(1)?).ok()?;
        let distance = self.number(header, 12 + last * 8, 4)? as u32 as i32;
        Some(address.wrapping_add_signed(distance.into()))
    }

    fn dynamic_tables(&mut self) {
        let mut relocations = Vec::new();
        let explicit = self.tag(elf::DT_PLTREL) == Some(elf::DT_RELA.0 as u64);
        for (name, table, size, addends) in [
            (".rela.dyn", elf::DT_RELA, elf::DT_RELASZ, true),
            (".rel.dyn", elf::DT_REL, elf::DT_RELSZ, false),
            (
                if explicit { ".rela.plt" } else { ".rel.plt" },
                elf::DT_JMPREL,
                elf::DT_PLTRELSZ,
                explicit,
            ),
        ] {
            let (Some(start), Some(size)) = (self.tag(table), self.tag(size)) else {
                continue;
            };
            let range = start..start.saturating_add(size);
            // The first table may include the one for the linkage stubs.
            let included = relocations
                .iter()
                .any(|(_, _, _, other): &(_, _, _, Range<u64>)| {
                    other.start <= range.start && range.end <= other.end
                });
            if !included && self.held(start, size).is_some() {
                relocations.push((name, table, addends, range));
            }
        }
        // The places of the relocations, and one past the last symbol they use.
        let mut used = 0;
        let mut filled = self.packed_places();
        let mut data_slots = BTreeSet::new();
        let mut code_slots = BTreeSet::new();
        for (_, table, addends, range) in &relocations {
            let entry = (if *addends { 3 } else { 2 }) * self.width;
            let bytes = self.held(range.start, range.end - range.start);
            for relocation in bytes.unwrap_or_default().chunks_exact(entry) {
                let place = unsigned(&relocation[..self.width], self.little);
                let info = unsigned(&relocation[self.width..2 * self.width], self.little);
                let (symbol, kind) = match (self.width, self.architecture) {
                    (4, _) => (info >> 8, info as u32 & 0xff),
                    (_, Architecture::Mips64) if self.little => {
                        (info & 0xffff_ffff, (info >> 32) as u32)
                    }
                    _ => (info >> 32, info as u32),
                };
                used = used.max(symbol + 1);
                if *table == elf::DT_JMPREL {
                    code_slots.insert(place);
                } else {
                    filled.insert(place);
                    if fills_slot(self.architecture, kind) {
                        data_slots.insert(place);
                    }
                }
            }
        }
        for (name, _, addends, range) in relocations {
            let kind = if addends { elf::SHT_RELA } else { elf::SHT_REL };
            let entry = (if addends { 3 } else { 2 }) * self.width as u64;
            if let Some(section) = self.add(name, kind, range) {
                section.link = ".dynsym";
                section.entry = entry;
            }
        }
        self.symbols(used);
        for (name, kind, start, size) in [
            (".dynstr", elf::SHT_STRTAB, elf::DT_STRTAB, elf::DT_STRSZ),
            (".relr.dyn", elf::SHT_RELR, elf::DT_RELR, elf::DT_RELRSZ),
            (
                ".preinit_array",
                elf::SHT_PREINIT_ARRAY,
                elf::DT_PREINIT_ARRAY,
                elf::DT_PREINIT_ARRAYSZ,
            ),
            (
                ".init_array",
                elf::SHT_INIT_ARRAY,
                elf::DT_INIT_ARRAY,
                elf::DT_INIT_ARRAYSZ,
            ),
            (
                ".fini_array",
                elf::SHT_FINI_ARRAY,
                elf::DT_FINI_ARRAY,
                elf::DT_FINI_ARRAYSZ,
            ),
        ] {
            if let (Some(start), Some(size)) = (self.tag(start), self.tag(size)) {
                self.add(name, kind, start..start.saturating_add(size));
            }
        }
        self.offset_tables(&data_slots, &code_slots, &filled);
        if let Some(binding) = self.binding(&code_slots)
            && let Some(section) = self.add(".glink", elf::SHT_PROGBITS, binding)
        {
            section.flags |= elf::SHF_EXECINSTR;
        }
        self.stubs(&data_slots | &code_slots);
    }

    /// Adds the dynamic symbols, whose number the hash tables tell. One of them leaves out
    /// the symbols of other files, of which relocations use the first `used`.
    fn symbols(&mut self, used: u64) {
        let mut count = used;
        if let Some(start) = self.tag(elf::DT_HASH)
            && let Some(table) = self.from(start)
            && let (Some(buckets), Some(chains)) =
                (self.number(table, 0, 4), self.number(table, 4, 4))
        {
            let size = (2 + buckets + chains) * 4;
            if self
                .add(".hash", elf::SHT_HASH, start..start.saturating_add(size))
                .is_some()
            {
                count = count.max(chains);
            }
        }
        if let Some(start) = self.tag(elf::DT_GNU_HASH)
            && let Some((symbols, size)) = self.hashed(start)
        {
            count = count.max(symbols);
            self.add(
                ".gnu.hash",
                elf::SHT_GNU_HASH,
                start..start.saturating_add(size),
            );
        }
        if matches!(self.architecture, Architecture::Mips | Architecture::Mips64) {
            count = count.max(self.tag(elf::DT_MIPS_SYMTABNO).unwrap_or_default());
        }
        let entry = if self.width == 8 { 24 } else { 16 };
        let Some(start) = self.tag(elf::DT_SYMTAB) else {
            return;
        };
        let fitting = self.from(start).unwrap_or_default().len() as u64 / entry;
        let range = start..start.saturating_add(count.min(fitting) * entry);
        if let Some(section) = self.add(".dynsym", elf::SHT_DYNSYM, range) {
            section.link = ".dynstr";
            section.entry = entry;
        }
        let symbols = self.held(start, count.min(fitting) * entry);
        let (info, value) = if self.width == 8 { (4, 8) } else { (12, 4) };
        for symbol in symbols.unwrap_or_default().chunks_exact(entry as usize) {
            if [elf::STT_FUNC.0, elf::STT_GNU_IFUNC.0].contains(&(symbol[info] & 0xf)) {
                let address = unsigned(&symbol[value..value + self.width], self.little);
                self.functions.push(address);
            }
        }
    }

    /// The places of the relocations packed in a bitmap: an even word is one, and each bit of
    /// an odd one but the lowest tells of the next word after those before.
    fn packed_places(&self) -> BTreeSet<u64> {
        let table = self
            .tag(elf::DT_RELR)
            .zip(self.tag(elf::DT_RELRSZ))
            .and_then(|(start, size)| self.held(start, size));
        let width = self.width as u64;
        let mut places = BTreeSet::new();
        let mut next = 0u64;
        for word in table.unwrap_or_default().chunks_exact(self.width) {
            let word = unsigned(word, self.little);
            if word & 1 == 0 {
                places.insert(word);
                next = word.wrapping_add(width);
            } else {
                let bits = width * 8 - 1;
                places.extend(
                    (0..bits)
                        .filter(|bit| word >> (bit + 1) & 1 != 0)
                        .map(|bit| next.wrapping_add(bit * width)),
                );
                next = next.wrapping_add(bits * width);
            }
        }
        places
    }

    /// The number of symbols that the GNU hash table at `start` tells, and its size: the
    /// chain of the last bucket ends with the last symbol.
    fn hashed(&self, start: u64) -> Option<(u64, u64)> {
        let table = self.from(start)?;
        let word = |at: u64| self.number(table, usize::try_from(at).ok()?, 4);
        let (buckets, first, filter) = (word(0)?, word(4)?, word(8)?);
        let chains = 16 + filter * self.width as u64 + buckets * 4;
        let starts = table.get(usize::try_from(chains - buckets * 4).ok()?..)?;
        let last = starts
            .get(..usize::try_from(buckets * 4).ok()?)?
            .as_chunks::<4>()
            .0
            .iter()
            .map(|bucket| unsigned(bucket, self.little))
            .max()
            .unwrap_or_default();
        let Some(mut link) = last.checked_sub(first) else {
            return Some((first, chains));
        };
        while word(chains + link * 4)? & 1 == 0 {
            link += 1;
        }
        Some((first + link + 1, chains + (link + 1) * 4))
    }

    /// The part of a loaded segment around `address` that the loader makes read-only.
    fn protected(&self, address: u64) -> Option<Range<u64>> {
        self.segments
            .iter()
            .filter(|segment| segment.kind == elf::PT_GNU_RELRO)
            .map(|segment| segment.address..segment.address + segment.size)
            .find(|range| range.contains(&address))
    }

    /// Where the word is that holds the address of the dynamic table, with which some
    /// linkers begin the global offset table: not that of the linkage stubs.
    fn table_with_dynamic(&self, filled: &BTreeSet<u64>) -> Option<u64> {
        let dynamic = self
            .segments
            .iter()
            .find(|segment| segment.kind == elf::PT_DYNAMIC)?
            .address;
        let range = self.protected(dynamic)?;
        let bytes = self.from(range.start)?;
        (range.start..range.end)
            .step_by(self.width)
            .zip(bytes.chunks_exact(self.width))
            .find(|(at, word)| {
                unsigned(word, self.little) == dynamic
                    && !filled.contains(at)
                    && self.tag(elf::DT_PLTGOT) != Some(*at)
            })
            .map(|(at, _)| at)
    }

    /// Adds the global offset tables as far as they are known: only their entries are filled
    /// by the relocations of `data`, and `code` are those the linkage stubs jump through.
    /// Entries that other relocations fill are among `filled`.
    fn offset_tables(
        &mut self,
        data: &BTreeSet<u64>,
        code: &BTreeSet<u64>,
        filled: &BTreeSet<u64>,
    ) {
        let width = self.width as u64;
        let through =
            |slots: &BTreeSet<u64>| Some((*slots.first()?, slots.last()?.saturating_add(width)));
        let start = self.tag(elf::DT_PLTGOT);
        let mut table = through(data).or_else(|| {
            let start = self.table_with_dynamic(filled)?;
            Some((start, start + width))
        });
        let mut stubs = None;
        let mut second = None;
        // Other data that relocations fill lies apart from the table where it is protected.
        let around = |(mut start, mut end): (u64, u64)| {
            if let Some(range) = self.protected(start) {
                while start - range.start >= width && filled.contains(&(start - width)) {
                    start -= width;
                }
                while end < range.end && filled.contains(&end) {
                    end += width;
                }
            }
            (start, end)
        };
        match self.architecture {
            Architecture::Mips | Architecture::Mips64 => {
                table = start.and_then(|start| {
                    let global = self
                        .tag(elf::DT_MIPS_SYMTABNO)?
                        .checked_sub(self.tag(elf::DT_MIPS_GOTSYM)?)?;
                    let entries = self.tag(elf::DT_MIPS_LOCAL_GOTNO)?.checked_add(global)?;
                    Some((start, start.checked_add(entries.checked_mul(width)?)?))
                });
            }
            Architecture::PowerPc => {
                if let Some(start) = self.tag(elf::DT_PPC_GOT) {
                    let end = table.map_or(0, |(_, end)| end).max(start + 3 * width);
                    table = Some((start, end));
                    second = self.second_table(filled, start..end);
                }
            }
            Architecture::PowerPc64 => {
                if let Some(start) = self.table_of_contents() {
                    let end = table.map_or(0, |(_, end)| end).max(start + width);
                    table = Some((start, end));
                }
            }
            Architecture::I386
            | Architecture::X86_64
            | Architecture::Aarch64
            | Architecture::Arm
            | Architecture::Riscv32
            | Architecture::Riscv64 => {
                // The entries before those of the stubs are the dynamic loader's.
                if let Some(start) = start {
                    let end = through(code).map_or(0, |(_, end)| end);
                    let reserved = if matches!(
                        self.architecture,
                        Architecture::Riscv32 | Architecture::Riscv64
                    ) {
                        2
                    } else {
                        3
                    };
                    let range = start..end.max(start.saturating_add(reserved * width));
                    match table {
                        Some((first, last)) if first < range.end && range.start < last => {
                            table = Some((first.min(range.start), last.max(range.end)));
                        }
                        _ => stubs = Some(range),
                    }
                }
            }
            _ => {}
        }
        let table = table.map(around);
        for (name, range) in [(".got.plt", stubs), (".got2", second)] {
            if let Some(range) = range {
                self.add(name, elf::SHT_PROGBITS, range);
            }
        }
        if let Some((start, end)) = table {
            self.add(".got", elf::SHT_PROGBITS, start..end);
        }
    }

    /// The addresses that 32-bit PowerPC code keeps apart from the global offset table `first`,
    /// as far as the code reads those among `filled`. A function computes the address 0x8000
    /// past the start from its own, by a distance in its instructions or in a word before it.
    fn second_table(&self, filled: &BTreeSet<u64>, first: Range<u64>) -> Option<Range<u64>> {
        let mut found: Option<Range<u64>> = None;
        let code = self
            .loaded()
            .filter(|segment| segment.flags.contains(elf::PF_X));
        for segment in code {
            let words: Vec<u32> = self
                .from(segment.address)?
                .as_chunks::<4>()
                .0
                .iter()
                .map(|word| unsigned(word, self.little) as u32)
                .collect();
            // The register with the address, and the address.
            let mut pointer = None;
            for (index, &word) in words.iter().enumerate() {
                let low = i64::from(word as u16 as i16);
                if index > 0
                    && words[index - 1] == POWERPC_LINK
                    && word & 0xfc1f_ffff == 0x7c08_02a6
                {
                    let register = word >> 21 & 31;
                    let here = segment.address + index as u64 * 4;
                    let after = &words[index + 1..words.len().min(index + 1 + POWERPC_WINDOW)];
                    let held = |at| Some(unsigned(self.held(at, 4)?, self.little) as u32);
                    pointer = powerpc_distance(after, register, here, held)
                        .map(|distance| (register, here.wrapping_add_signed(distance) as u32));
                } else if let Some((register, address)) = pointer
                    // lwz
                    && word >> 26 == 32
                    && word >> 16 & 31 == register
                {
                    let slot = u64::from(address.wrapping_add_signed(low as i32));
                    let start = u64::from(address.wrapping_sub(0x8000));
                    if start <= slot && filled.contains(&slot) && !first.contains(&slot) {
                        let range = found.get_or_insert(start..slot + 4);
                        *range = range.start.min(start)..range.end.max(slot + 4);
                    }
                }
            }
        }
        found
    }

    /// The start of the table of contents of 64-bit PowerPC code. A function that is called
    /// from other files computes the address 0x8000 past it, which its first doubleword holds.
    fn table_of_contents(&self) -> Option<u64> {
        let code = self
            .loaded()
            .filter(|segment| segment.flags.contains(elf::PF_X));
        for segment in code {
            let words = self.from(segment.address)?.as_chunks::<4>().0;
            for (index, pair) in words.windows(2).enumerate() {
                let [upper, lower] = [0, 1].map(|at| unsigned(&pair[at], self.little) as u32);
                // addis r2, r12, upper; addi r2, r2, lower
                if upper >> 16 != 0x3c4c || lower >> 16 != 0x3842 {
                    continue;
                }
                let distance = (i64::from(upper as i16) << 16) + i64::from(lower as i16);
                let pointer = (segment.address + index as u64 * 4).wrapping_add_signed(distance);
                let start = pointer.wrapping_sub(0x8000);
                if let Some(first) = self.held(start, 8)
                    && unsigned(first, self.little) == pointer
                {
                    return Some(start);
                }
            }
        }
        None
    }

    /// The code of PowerPC that binds a slot when it is first called: a branch for each of
    /// the slots of `code`, and what they lead to, which computes the slot from the branch.
    fn binding(&self, code: &BTreeSet<u64>) -> Option<Range<u64>> {
        const BRANCH: u64 = 18;
        const LINK: u64 = 0x429f_0005; // bcl 20, 31, .+4
        const JUMP: u64 = 0x4e80_0420; // bctr
        const FILLER: u64 = 0x6000_0000;
        let word = |at: u64| Some(unsigned(self.held(at, 4)?, self.little));
        let count = code.len() as u64;
        if self.architecture == Architecture::PowerPc {
            self.tag(elf::DT_PPC_GOT)?;
            // Until it is bound, a slot leads to its branch.
            let start = unsigned(self.held(*code.first()?, 4)?, self.little);
            let mut end = (0..32)
                .map(|index| start + (count + index) * 4)
                .find(|at| word(*at) == Some(JUMP))?
                + 4;
            while word(end) == Some(FILLER) {
                end += 4;
            }
            return Some(start..end);
        }
        if self.architecture != Architecture::PowerPc64 {
            return None;
        }
        // The tag tells an address 32 bytes before the first branch.
        let branches = self.tag(elf::DT_PPC64_GLINK)?.checked_add(32)?;
        let length = if word(branches)? >> 26 == BRANCH {
            4
        } else {
            8
        };
        let link = (1..=20)
            .filter_map(|index| branches.checked_sub(index * 4))
            .find(|at| word(*at) == Some(LINK))?;
        // The link register is kept first, and a distance to the slots may come before.
        let mut start = link - 4;
        if let Some(distance) = start.checked_sub(8).and_then(|at| self.held(at, 8))
            && Some((link + 4).wrapping_add(unsigned(distance, self.little)))
                == self.tag(elf::DT_PLTGOT)
        {
            start -= 8;
        }
        Some(start..branches.checked_add(count.checked_mul(length)?)?)
    }

    /// Adds the linkage stubs, which jump through `slots`.
    fn stubs(&mut self, slots: BTreeSet<u64>) {
        let table = self.tag(elf::DT_PLTGOT);
        let found: Vec<(&str, Range<u64>)> = self
            .loaded()
            .filter(|segment| segment.flags.contains(elf::PF_X))
            .filter_map(|segment| {
                let code = self.from(segment.address)?;
                let runs = plt::stub_runs(self.architecture, code, segment.address, &slots, table);
                Some(runs)
            })
            .flatten()
            .collect();
        for (name, range) in found {
            if let Some(section) = self.add(name, elf::SHT_PROGBITS, range) {
                section.flags |= elf::SHF_EXECINSTR;
            }
        }
    }

    /// The start of the function that the loader calls by `tag`.
    fn called(&self, tag: elf::DynamicTag) -> Option<u64> {
        let address = self.tag(tag).filter(|address| *address != 0)?;
        // The lowest bit tells the instruction set.
        Some(match self.architecture {
            Architecture::Arm | Architecture::Mips | Architecture::Mips64 => address & !1,
            _ => address,
        })
    }

    /// Where the function that the loader calls last returns. Linkers put its section behind
    /// the others with code but the linkage stubs.
    fn last_return(&self) -> Option<u64> {
        const LONGEST: usize = 128;
        let start = self.called(elf::DT_FINI)?;
        let code = self.from(start)?;
        let code = &code[..code.len().min(LONGEST)];
        if let Some(decoder) = self.decoder {
            return sweep(decoder, code, start)
                .find(|(_, step)| step.transfer == Transfer::Return)
                .map(|(_, step)| step.next);
        }
        let thumb = self.tag(elf::DT_FINI) != Some(start);
        let little = match self.architecture {
            Architecture::Arm => true,
            _ => self.little,
        };
        let step = match self.architecture {
            Architecture::Riscv32 | Architecture::Riscv64 => 2,
            _ if thumb => 2,
            _ => 4,
        };
        (0..code.len()).step_by(step).find_map(|at| {
            let half = field(code, at, 2, little)?;
            let word = field(code, at, 4, little).unwrap_or_default();
            let length = match self.architecture {
                Architecture::Arm if thumb => (half >> 8 == 0xbd || half == 0x4770).then_some(2),
                Architecture::Arm => (word >> 15 == 0xe8bd_8000 >> 15
                    || matches!(word, 0xe12f_ff1e | 0xe49d_f004))
                .then_some(4),
                Architecture::Aarch64 => (word == 0xd65f_03c0).then_some(4),
                Architecture::Riscv32 | Architecture::Riscv64 => match (half, word) {
                    (0x8082, _) => Some(2),
                    (_, 0x8067) => Some(4),
                    _ => None,
                },
                // The instruction after it runs too.
                Architecture::Mips | Architecture::Mips64 => {
                    matches!(word, 0x03e0_0008 | 0x03e0_0009).then_some(8)
                }
                Architecture::PowerPc | Architecture::PowerPc64 => {
                    (word == 0x4e80_0020).then_some(4)
                }
                _ => None,
            }?;
            Some(start + at as u64 + length)
        })
    }

    /// Where the code of 32-bit ARM ends that its exception index covers: the last entry
    /// stands for no function that anything unwinds through.
    fn index_end(&self) -> Option<u64> {
        let index = self
            .sections
            .iter()
            .find(|section| section.name == ".ARM.exidx")?;
        let at = (index.address + index.size).checked_sub(8)?;
        let entry = self.held(at, 8)?;
        if self.number(entry, 4, 4)? != 1 {
            return None;
        }
        let distance = ((self.number(entry, 0, 4)? as u32) << 1) as i32 >> 1;
        Some(at.wrapping_add_signed(distance.into()) & 0xffff_ffff)
    }

    /// How many bytes at the end of the code of `range` only bring what follows to its
    /// alignment.
    fn fill(&self, range: Range<u64>) -> u64 {
        const LONGEST: u64 = 15;
        let fillers: (usize, &[u64]) = match self.architecture {
            Architecture::I386 | Architecture::X86_64 => (1, &[0, 0xcc]),
            Architecture::Arm => (4, &[0, 0xd4d4_d4d4]),
            Architecture::Aarch64 => (4, &[0, 0xd420_0000]),
            Architecture::Riscv32 | Architecture::Riscv64 => (2, &[0]),
            Architecture::PowerPc | Architecture::PowerPc64 => (4, &[0, 0x7fe0_0008]),
            _ => return 0,
        };
        let (width, fillers) = fillers;
        let Some(code) = self.held(range.start, range.end - range.start) else {
            return 0;
        };
        let units = |filler: u64| {
            code.rchunks_exact(width)
                .take(LONGEST as usize / width)
                .take_while(|unit| unsigned(unit, self.little) == filler)
                .count()
        };
        let mut length = fillers
            .iter()
            .map(|filler| units(*filler))
            .max()
            .unwrap_or(0)
            * width;
        while !range
            .end
            .is_multiple_of((length as u64 + 1).next_power_of_two())
        {
            length -= width;
        }
        // Zeros may be a literal there, unless the index says that the code ends before.
        if self.architecture == Architecture::Arm {
            return self
                .index_end()
                .and_then(|end| range.end.checked_sub(end))
                .filter(|left| *left <= length as u64)
                .unwrap_or(0);
        }
        // The distance of a call or a jump to code close behind it ends in zeros too.
        if matches!(self.architecture, Architecture::I386 | Architecture::X86_64)
            && let Some([0xe8 | 0xe9, distance @ ..]) = code.last_chunk::<5>()
        {
            let target = range
                .end
                .wrapping_add_signed(i32::from_le_bytes(*distance).into());
            if self
                .at(target)
                .is_some_and(|segment| segment.flags.contains(elf::PF_X))
            {
                return 0;
            }
        }
        length as u64
    }

    /// Adds what the tables and the `headers`, by offset and size, leave of each loaded
    /// segment, apart where the loader makes a part of it read-only, where the functions
    /// begin that it calls first and last, and where the code ends.
    fn rest(&mut self, headers: [(u64, u64); 2]) {
        let mut taken: Vec<Range<u64>> = self
            .sections
            .iter()
            .map(|section| section.address..section.address + section.size)
            .collect();
        let last_return = self.last_return();
        let mut bounds: Vec<u64> = [elf::DT_INIT, elf::DT_FINI]
            .into_iter()
            .filter_map(|tag| self.called(tag))
            .chain(last_return)
            .collect();
        for segment in &self.segments {
            if segment.kind == elf::PT_GNU_RELRO {
                bounds.extend([segment.address, segment.address + segment.size]);
            }
            if segment.kind == elf::PT_LOAD {
                taken.extend(headers.iter().filter_map(|(offset, size)| {
                    let skipped = offset.checked_sub(segment.offset)?;
                    let start = segment.file_part().start.checked_add(skipped)?;
                    if !segment.file_part().contains(&start) {
                        return None;
                    }
                    Some(start..start.checked_add(*size)?)
                }));
            }
        }
        taken.sort_unstable_by_key(|range| range.start);
        let mut added = Vec::new();
        for segment in self.loaded() {
            let mut flags = elf::SHF_ALLOC;
            if segment.flags.contains(elf::PF_W) {
                flags |= elf::SHF_WRITE;
            }
            if segment.flags.contains(elf::PF_X) {
                flags |= elf::SHF_EXECINSTR;
            }
            let part = segment.file_part();
            let data = last_return
                .filter(|end| part.contains(end))
                .map(|end| end..part.end)
                .filter(|data| !self.functions.iter().any(|start| data.contains(start)));
            let mut pieces = Vec::new();
            let mut at = part.start;
            for range in &taken {
                if range.start > at && at < part.end {
                    pieces.push(at..range.start.min(part.end));
                }
                at = at.max(range.end);
            }
            if at < part.end {
                pieces.push(at..part.end);
            }
            let memory = part.end..segment.address + segment.size;
            let pieces = pieces
                .into_iter()
                .map(|piece| (piece, elf::SHT_PROGBITS))
                .chain([(memory, elf::SHT_NOBITS)]);
            for (piece, kind) in pieces {
                let mut cuts = vec![piece.start];
                cuts.extend(
                    bounds
                        .iter()
                        .filter(|at| piece.start < **at && **at < piece.end),
                );
                cuts.push(piece.end);
                cuts.sort_unstable();
                for cut in cuts.windows(2).filter(|cut| cut[0] < cut[1]) {
                    let (start, mut end) = (cut[0], cut[1]);
                    let mut flags = flags;
                    if data.as_ref().is_some_and(|data| data.contains(&start)) {
                        flags = elf::SectionFlags(flags.0 & !elf::SHF_EXECINSTR.0);
                    } else if flags.contains(elf::SHF_EXECINSTR) && end < part.end {
                        end -= self.fill(start..end);
                    }
                    if start == end {
                        continue;
                    }
                    added.push(Section {
                        name: format!("PT_LOAD.{}", segment.index),
                        kind,
                        flags,
                        address: start,
                        offset: segment.offset + (start - segment.address),
                        size: end - start,
                        link: "",
                        entry: 0,
                    });
                }
            }
        }
        self.sections.extend(added);
        self.sections.sort_by_key(|section| section.address);
    }

    fn written(&self) -> Option<Vec<u8>> {
        let mut names = vec![0];
        let mut table = vec![0; if self.width == 8 { 64 } else { 40 }];
        // A page of the last segment may show what follows the file's contents, zeros so far.
        let start = self.bytes.len().checked_next_multiple_of(0x1000)?;
        let mut sections: Vec<(&Section, usize)> = Vec::new();
        for section in &self.sections {
            sections.push((section, names.len()));
            names.extend(section.name.bytes().chain([0]));
        }
        let own_name = names.len();
        names.extend(b".shstrtab\0");
        let place = start + names.len().next_multiple_of(8);
        let own = Section {
            name: String::new(),
            kind: elf::SHT_STRTAB,
            flags: elf::SectionFlags(0),
            address: 0,
            offset: start as u64,
            size: names.len() as u64,
            link: "",
            entry: 0,
        };
        sections.push((&own, own_name));
        let count = u16::try_from(sections.len() + 1).ok()?;
        for (section, name) in &sections {
            let link = self
                .sections
                .iter()
                .position(|other| !section.link.is_empty() && other.name == section.link)
                .map_or(0, |at| at as u64 + 1);
            // Symbols that are local come first: only the empty one is.
            let first_global = u64::from(section.kind == elf::SHT_DYNSYM);
            let word = self.width;
            for (value, width) in [
                (*name as u64, 4),
                (u64::from(section.kind.0), 4),
                (section.flags.0, word),
                (section.address, word),
                (section.offset, word),
                (section.size, word),
                (link, 4),
                (first_global, 4),
                (1, word),
                (section.entry, word),
            ] {
                self.put(&mut table, value, width);
            }
        }
        let mut bytes = Vec::with_capacity(place + table.len());
        bytes.extend(self.bytes);
        bytes.resize(start, 0);
        bytes.extend(names);
        bytes.resize(place, 0);
        let entry = table.len() / usize::from(count);
        bytes.extend(table);
        let (offset, entries) = header_fields(self.width == 8);
        let mut fields = Vec::new();
        self.put(&mut fields, place as u64, self.width);
        bytes.get_mut(offset)?.copy_from_slice(&fields);
        fields.clear();
        for value in [entry as u64, count.into(), u64::from(count) - 1] {
            self.put(&mut fields, value, 2);
        }
        bytes.get_mut(entries)?.copy_from_slice(&fields);
        Some(bytes)
    }

    fn put(&self, out: &mut Vec<u8>, value: u64, width: usize) {
        if self.little {
            out.extend(&value.to_le_bytes()[..width]);
        } else {
            out.extend(&value.to_be_bytes()[8 - width..]);
        }
    }
}

/// `bcl 20, 31, .+4`, which puts the address of the next instruction in the link register.
pub(super) const POWERPC_LINK: u32 = 0x429f_0005;

/// How far after that instruction 32-bit PowerPC code makes the address of its table of it.
pub(super) const POWERPC_WINDOW: usize = 12;

/// What `code` adds to `register`, which holds the address `here`. `held` reads a word.
pub(super) fn powerpc_distance(
    code: &[u32],
    register: u32,
    here: u64,
    held: impl Fn(u64) -> Option<u32>,
) -> Option<i64> {
    let own = register << 21 | register << 16;
    let mut upper = 0;
    // The other register of the sum, and the word it holds.
    let mut added = None;
    for &word in code {
        let low = i64::from(word as u16 as i16);
        if word & 0xffff_0000 == 0x3c00_0000 | own {
            upper = low << 16; // addis
        } else if word & 0xffff_0000 == 0x3800_0000 | own {
            return Some(upper + low); // addi
        } else if word >> 26 == 32 && word >> 16 & 31 == register && added.is_none() {
            let distance = held(here.wrapping_add_signed(low))? as i32;
            added = Some((word >> 21 & 31, i64::from(distance)));
        } else if let Some((other, distance)) = added {
            let sum = 0x7c00_0214 | register << 21;
            if word == sum | other << 16 | register << 11
                || word == sum | register << 16 | other << 11
            {
                return Some(distance); // add
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use object::{Object, ObjectSection};

    #[test]
    fn a_segment_ends_with_the_file() {
        let mut bytes = b"\x7fELF\x02\x01\x01".to_vec();
        bytes.resize(64 + 56, 0);
        let mut put = |at: usize, field: &[u8]| bytes[at..at + field.len()].copy_from_slice(field);
        // A linked AArch64 program with one program header.
        put(16, &[2, 0, 183, 0, 1]);
        put(32, &64_u64.to_le_bytes());
        put(52, &[64, 0, 56, 0, 1, 0, 64]);
        // Loaded for reading and execution, with more bytes than the file has.
        put(64, &[1, 0, 0, 0, 5]);
        put(80, &0x40_0000_u64.to_le_bytes());
        put(96, &(1_u64 << 32).to_le_bytes());
        put(104, &(1_u64 << 32).to_le_bytes());
        bytes.extend([0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
        let held = bytes.len() as u64;
        let rebuilt = super::with_sections(&bytes, &|_| None).expect("a section table");
        let file = object::File::parse(rebuilt.as_slice()).unwrap();
        let ends: Vec<u64> = file
            .sections()
            .filter_map(|section| section.file_range())
            .filter(|(offset, _)| *offset < held)
            .map(|(offset, size)| offset + size)
            .collect();
        assert_eq!(ends.iter().max(), Some(&held));
    }
}
