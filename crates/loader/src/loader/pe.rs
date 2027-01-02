//! The headers, imports and exports of a PE image, for everything that reads
//! them: each field is within the file and each table within the image.

use super::discover::read_word;
use super::image_reads::{field, unsigned};
use object::LittleEndian as LE;
use object::pe::{ImageDosHeader, ImageNtHeaders32, ImageNtHeaders64};
use object::read::ReadRef;
use object::read::pe::{ImageNtHeaders, ImageOptionalHeader};
use std::mem::size_of;

pub const SECTION_HEADER: usize = 40;
pub const EXPORTS: usize = 0;
pub const IMPORTS: usize = 1;
pub const SIGNATURES: usize = 4;
pub const THREAD_STORAGE: usize = 9;
pub const LOAD_CONFIGURATION: usize = 10;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Headers {
    /// File offsets of the signature, the optional header, its data
    /// directories and the section table.
    pub start: usize,
    pub optional: usize,
    pub directories: usize,
    pub section_table: usize,
    pub machine: u16,
    /// Whether addresses have 64 bits.
    pub wide: bool,
    pub base: u64,
    pub entry: u32,
    pub section_alignment: u32,
    pub file_alignment: u32,
    /// The size of the image in memory, and that of the headers in the file.
    pub size: u32,
    pub headers_size: u32,
    /// Relative address and size of each data directory.
    pub tables: Vec<(u32, u32)>,
    pub sections: Vec<Section>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Section {
    pub address: u32,
    pub virtual_size: u32,
    pub offset: u32,
    pub raw_size: u32,
    pub characteristics: u32,
}

impl Section {
    /// The bytes it takes in memory.
    #[must_use]
    pub fn size(&self) -> u32 {
        if self.virtual_size == 0 {
            self.raw_size
        } else {
            self.virtual_size
        }
    }

    /// The bytes of the file it begins with.
    #[must_use]
    pub fn data<'data>(&self, file: &'data [u8]) -> Option<&'data [u8]> {
        let length = self.raw_size.min(self.size()) as usize;
        if length == 0 {
            return Some(&[]);
        }
        file.get(self.offset as usize..)?.get(..length)
    }
}

impl Headers {
    /// Whether `address` is in the headers as they lie in memory.
    pub fn covers(&self, address: u64) -> bool {
        address
            .checked_sub(self.base)
            .is_some_and(|offset| offset < self.headers_size.into())
    }

    /// Reads the headers at the start of `bytes`, a file or an image in
    /// memory. A program may have wiped the first two characters of an image.
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        let start = bytes
            .read_at::<ImageDosHeader>(0)
            .map_err(|()| "missing DOS header")?
            .nt_headers_offset();
        Self::parse_at(bytes, start as usize)
    }

    /// Reads the headers whose signature is at `start`.
    pub fn parse_at(bytes: &[u8], start: usize) -> Result<Self, String> {
        let start = start as u64;
        let headers = Self::read::<ImageNtHeaders64>(bytes, start);
        let headers = match headers {
            Err(_) => Self::read::<ImageNtHeaders32>(bytes, start),
            headers => headers,
        };
        headers.map_err(|error| format!("invalid PE headers at file offset 0x{start:x}: {error}"))
    }

    fn read<Nt: ImageNtHeaders>(bytes: &[u8], start: u64) -> object::Result<Self> {
        let mut section_table = start;
        let (headers, directories) = Nt::parse(bytes, &mut section_table)?;
        let sections = headers.sections(bytes, section_table)?;
        let optional = headers.optional_header();
        let fields = start as usize + size_of::<Nt>();
        Ok(Self {
            start: start as usize,
            optional: fields - size_of::<Nt::ImageOptionalHeader>(),
            directories: fields,
            section_table: section_table as usize,
            machine: headers.file_header().machine.get(LE).0,
            wide: headers.is_type_64(),
            base: optional.image_base(),
            entry: optional.address_of_entry_point(),
            section_alignment: optional.section_alignment(),
            file_alignment: optional.file_alignment(),
            size: optional.size_of_image(),
            headers_size: optional.size_of_headers(),
            tables: directories
                .iter()
                .map(|directory| directory.address_range())
                .collect(),
            sections: sections
                .iter()
                .map(|section| Section {
                    address: section.virtual_address.get(LE),
                    virtual_size: section.virtual_size.get(LE),
                    offset: section.pointer_to_raw_data.get(LE),
                    raw_size: section.size_of_raw_data.get(LE),
                    characteristics: section.characteristics.get(LE).0,
                })
                .collect(),
        })
    }

    /// The bytes of an address.
    #[must_use]
    pub fn width(&self) -> usize {
        if self.wide { 8 } else { 4 }
    }

    /// Relative address and size of a data directory, if the image has it.
    #[must_use]
    pub fn table(&self, index: usize) -> Option<(u32, u32)> {
        self.tables
            .get(index)
            .copied()
            .filter(|(address, _)| *address != 0)
    }
}

/// Gives the bytes from a relative address to the end of what is mapped
/// there.
pub type Mapped<'data, 'reader> = &'reader dyn Fn(u32) -> Option<&'data [u8]>;

/// Compilers write shorter names than this; a longer one is damage.
const LONGEST_NAME: usize = 0x1000;

fn text<'data>(mapped: Mapped<'data, '_>, address: u32) -> Option<&'data str> {
    let bytes = mapped(address)?;
    let bytes = &bytes[..bytes.len().min(LONGEST_NAME)];
    let end = bytes.iter().position(|byte| *byte == 0)?;
    std::str::from_utf8(&bytes[..end]).ok()
}

/// An import by name, or by its number among the exports of its library.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Imported {
    Name(String),
    Ordinal(u16),
}

/// The functions an image takes from one library.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    pub library: String,
    /// The relative address of the slots that receive their addresses.
    pub slots: u32,
    pub functions: Vec<Imported>,
}

/// The imports that the import directory at `address` lists in an image of
/// `size` bytes. A slot whose name cannot be read, as in damaged images, is left
/// out, and those after it are listed as another import of the library.
pub fn imports(
    mapped: Mapped<'_, '_>,
    address: u32,
    width: usize,
    size: usize,
) -> Result<Vec<Import>, String> {
    listed::<20>(mapped, address, [12, 0, 16], width, size)
}

/// The imports of libraries that the image loads only when it first calls into them, as
/// the directory at `address` lists them.
pub fn delayed_imports(
    mapped: Mapped<'_, '_>,
    address: u32,
    width: usize,
    size: usize,
) -> Result<Vec<Import>, String> {
    listed::<32>(mapped, address, [4, 16, 12], width, size)
}

/// Reads a directory of descriptors of `SIZE` bytes that hold the addresses of the library's
/// name, the names and the slots at `fields`.
fn listed<const SIZE: usize>(
    mapped: Mapped<'_, '_>,
    address: u32,
    fields: [usize; 3],
    width: usize,
    size: usize,
) -> Result<Vec<Import>, String> {
    let mut imports: Vec<Import> = Vec::new();
    // Tables that overlap could list more than the image holds.
    let mut left = size;
    let mut take = |bytes: usize| {
        left = left
            .checked_sub(bytes)
            .ok_or("PE import table lists more than the image holds")?;
        Ok::<_, String>(())
    };
    let descriptors = mapped(address).unwrap_or_default().as_chunks::<SIZE>().0;
    for descriptor in descriptors {
        if descriptor.iter().all(|byte| *byte == 0) {
            break;
        }
        let [library, names, slots] =
            fields.map(|offset| read_word(descriptor, offset).unwrap_or_default());
        let Some(library) = text(mapped, library) else {
            break;
        };
        take(library.len())?;
        if slots == 0 {
            continue;
        }
        let thunks = mapped(if names == 0 { slots } else { names }).unwrap_or_default();
        let by_number = 1 << (width * 8 - 1);
        let mut follows = false;
        for (slot, thunk) in (slots..=u32::MAX)
            .step_by(width)
            .zip(thunks.chunks_exact(width))
        {
            let thunk = unsigned(thunk, true);
            if thunk == 0 {
                break;
            }
            take(width)?;
            let function = if thunk & by_number != 0 {
                Imported::Ordinal(thunk as u16)
            } else {
                // The name follows a hint of two bytes.
                let Some(name) = u32::try_from(thunk)
                    .ok()
                    .and_then(|hint| text(mapped, hint.checked_add(2)?))
                else {
                    follows = false;
                    continue;
                };
                take(name.len())?;
                Imported::Name(name.to_owned())
            };
            match imports.last_mut().filter(|_| follows) {
                Some(import) => import.functions.push(function),
                None => imports.push(Import {
                    library: library.to_owned(),
                    slots: slot,
                    functions: vec![function],
                }),
            }
            follows = true;
        }
    }
    Ok(imports)
}

/// A function that an image exports by name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Export {
    pub name: String,
    pub address: u32,
    pub ordinal: u32,
}

/// The named exports of the directory at `table`, without those that stand
/// for a function of another library.
pub fn exports(mapped: Mapped<'_, '_>, table: (u32, u32)) -> Result<Vec<Export>, String> {
    let (start, size) = table;
    let directory = mapped(start)
        .filter(|_| size >= 40)
        .and_then(|bytes| bytes.get(..40))
        .ok_or("truncated PE export directory")?;
    let field = |offset| read_word(directory, offset).unwrap_or_default();
    let (first, functions, names) = (field(16), field(20), field(24));
    let column = |offset: usize, count: u32, width: u32| {
        if count == 0 {
            return Ok(&[][..]);
        }
        let length = usize::try_from(u64::from(count) * u64::from(width)).ok();
        mapped(field(offset))
            .and_then(|bytes| bytes.get(..length?))
            .ok_or("PE export table exceeds the image")
    };
    let addresses = column(28, functions, 4)?;
    let pointers = column(32, names, 4)?;
    let ordinals = column(36, names, 2)?;
    let mut exports = Vec::new();
    for (pointer, index) in pointers
        .as_chunks::<4>()
        .0
        .iter()
        .zip(ordinals.as_chunks::<2>().0)
    {
        let name = read_word(pointer, 0)
            .and_then(|pointer| text(mapped, pointer))
            .ok_or("unreadable PE export name")?;
        let index = u16::from_le_bytes(*index);
        let address = read_word(addresses, usize::from(index) * 4)
            .ok_or("PE export ordinal exceeds the function table")?;
        if address == 0 || (start..start.saturating_add(size)).contains(&address) {
            continue;
        }
        exports.push(Export {
            name: name.to_owned(),
            address,
            ordinal: first
                .checked_add(index.into())
                .ok_or("PE export ordinal overflows")?,
        });
    }
    Ok(exports)
}

/// A routine that a call through a pointer goes by where the system checks the targets of
/// such calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Guard {
    /// Checks the target it is given and returns; the call follows.
    Check,
    /// Checks the target in `rax` and goes on there.
    Dispatch,
}

/// What the load configuration of an image tells of its code.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct LoadConfiguration {
    /// The address of the value that functions keep below their return address to notice
    /// when it is overwritten.
    pub cookie: Option<u64>,
    /// The relative addresses of the functions that calls through pointers may reach, and
    /// of the handlers that may receive exceptions.
    pub functions: Vec<u32>,
    /// The addresses of the pointers to guard routines.
    pub guards: Vec<(u64, Guard)>,
}

/// Reads the load configuration at `address` of an image based at `base`. Its first word is
/// its size, which tells the fields it has.
pub fn load_configuration(
    mapped: Mapped<'_, '_>,
    address: u32,
    base: u64,
    wide: bool,
) -> Option<LoadConfiguration> {
    const TABLE_PRESENT: u32 = 0x400;
    let bytes = mapped(address)?;
    let bytes = &bytes[..bytes.len().min(read_word(bytes, 0)? as usize)];
    let value = |narrow, at_wide| {
        let (at, width) = if wide { (at_wide, 8) } else { (narrow, 4) };
        field(bytes, at, width, true).filter(|value| *value != 0)
    };
    let starts = |table: Option<u64>, count: Option<u64>, stride: usize| {
        let table = table
            .and_then(|table| u32::try_from(table.checked_sub(base)?).ok())
            .and_then(mapped)
            .unwrap_or_default();
        let count = count.and_then(|count| usize::try_from(count).ok());
        table
            .chunks_exact(stride)
            .take(count.unwrap_or_default())
            .filter_map(|entry| read_word(entry, 0))
            .collect::<Vec<u32>>()
    };
    let flags = read_word(bytes, if wide { 144 } else { 88 }).unwrap_or_default();
    let mut functions = Vec::new();
    if flags & TABLE_PRESENT != 0 {
        // The top bits count the bytes that follow each address.
        let stride = 4 + (flags >> 28) as usize;
        functions = starts(value(80, 128), value(84, 136), stride);
    }
    if !wide {
        functions.extend(starts(value(64, 96), value(68, 104), 4));
    }
    let guards = [
        (value(72, 112), Guard::Check),
        (value(76, 120), Guard::Dispatch),
        (value(172, 280), Guard::Check),
        (value(176, 288), Guard::Dispatch),
        (value(180, 296), Guard::Dispatch),
    ]
    .into_iter()
    .filter_map(|(slot, guard)| Some((slot?, guard)))
    .collect();
    Some(LoadConfiguration {
        cookie: value(60, 88),
        functions,
        guards,
    })
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    fn put(bytes: &mut [u8], offset: usize, value: &[u8]) {
        bytes[offset..offset + value.len()].copy_from_slice(value);
    }

    /// An image mapped as its file is, with one section and both tables.
    pub(in crate::loader) fn image(wide: bool) -> Vec<u8> {
        let mut bytes = vec![0; 0x400];
        put(&mut bytes, 0, b"MZ");
        put(&mut bytes, 0x3c, &0x40u32.to_le_bytes());
        put(&mut bytes, 0x40, b"PE\0\0");
        put(&mut bytes, 0x44, &[0x64, 0x86, 1, 0]);
        let (magic, size, tables) = if wide {
            (0x20bu16, 240u16, 112)
        } else {
            (0x10b, 224, 96)
        };
        put(&mut bytes, 0x54, &size.to_le_bytes());
        put(&mut bytes, 0x58, &magic.to_le_bytes());
        put(&mut bytes, 0x58 + 56, &0x400u32.to_le_bytes());
        put(&mut bytes, 0x58 + tables - 4, &16u32.to_le_bytes());
        for (index, address, size) in [(EXPORTS, 0x200u32, 0x60u32), (IMPORTS, 0x300, 40)] {
            put(
                &mut bytes,
                0x58 + tables + index * 8,
                &address.to_le_bytes(),
            );
            put(&mut bytes, 0x5c + tables + index * 8, &size.to_le_bytes());
        }
        let section = 0x58 + usize::from(size);
        for (offset, value) in [(8, 0x250u32), (12, 0x180), (16, 0x280), (20, 0x180)] {
            put(&mut bytes, section + offset, &value.to_le_bytes());
        }
        for (offset, value) in [
            (0x210, 7u32),
            (0x214, 2),
            (0x218, 2),
            (0x21c, 0x228),
            (0x220, 0x230),
            (0x224, 0x238),
            // One function here, one that another library has.
            (0x228, 0x380),
            (0x22c, 0x250),
            (0x230, 0x240),
            (0x234, 0x244),
        ] {
            put(&mut bytes, offset, &value.to_le_bytes());
        }
        put(&mut bytes, 0x238, &[0, 0, 1, 0]);
        put(&mut bytes, 0x240, b"one\0two\0");
        put(&mut bytes, 0x250, b"other.two\0");
        put(&mut bytes, 0x300, &0x340u32.to_le_bytes());
        put(&mut bytes, 0x30c, &0x330u32.to_le_bytes());
        put(&mut bytes, 0x310, &0x360u32.to_le_bytes());
        put(&mut bytes, 0x330, b"a.dll\0");
        put(&mut bytes, 0x338, b"\0\0f\0");
        let width = if wide { 8 } else { 4 };
        put(&mut bytes, 0x340, &0x338u32.to_le_bytes());
        put(&mut bytes, 0x340 + width, &[9]);
        put(&mut bytes, 0x340 + 2 * width - 1, &[0x80]);
        bytes
    }

    /// The image with a load configuration that names a cookie, guard routines and
    /// functions, or handlers where addresses have 32 bits.
    pub(in crate::loader) fn configured(wide: bool) -> Vec<u8> {
        let mut bytes = image(wide);
        bytes.resize(0x800, 0xcc);
        if !wide {
            put(&mut bytes, 0x44, &[0x4c, 0x01]);
        }
        put(&mut bytes, 0x58 + 56, &0x800u32.to_le_bytes());
        let (tables, header) = if wide { (112, 240) } else { (96, 224) };
        let directory = 0x58 + tables + LOAD_CONFIGURATION * 8;
        put(&mut bytes, directory, &0x400u32.to_le_bytes());
        put(&mut bytes, directory + 4, &0x140u32.to_le_bytes());
        let section = 0x58 + header;
        for (offset, value) in [(8, 0x680u32), (16, 0x680), (36, 0x6000_0020)] {
            put(&mut bytes, section + offset, &value.to_le_bytes());
        }
        bytes[0x400..0x540].fill(0);
        let fields: &[(usize, u32)] = if wide {
            &[
                (0, 0x140),
                (88, 0x700),
                (112, 0x6f0),
                (120, 0x6f8),
                (128, 0x600),
                (136, 2),
                (144, 0x1000_0400),
            ]
        } else {
            &[(0, 72), (60, 0x700), (64, 0x600), (68, 2), (72, 0x6f0)]
        };
        for (offset, value) in fields {
            put(&mut bytes, 0x400 + offset, &value.to_le_bytes());
        }
        // An entry for a call target has a byte of flags after it.
        put(&mut bytes, 0x600, &0x740u32.to_le_bytes());
        put(
            &mut bytes,
            if wide { 0x605 } else { 0x604 },
            &0x760u32.to_le_bytes(),
        );
        put(&mut bytes, 0x6f0, &0x720u64.to_le_bytes());
        put(&mut bytes, 0x6f8, &0x730u64.to_le_bytes());
        put(&mut bytes, 0x720, &[0xc3]);
        put(&mut bytes, 0x730, &[0xff, 0xe0]);
        put(&mut bytes, 0x740, &[0xc3]);
        put(&mut bytes, 0x760, &[0xc3]);
        bytes
    }

    #[test]
    fn the_load_configuration_has_the_fields_within_its_size() {
        for wide in [false, true] {
            let bytes = configured(wide);
            let mapped = |address: u32| bytes.get(address as usize..);
            let guards = if wide {
                vec![(0x6f0, Guard::Check), (0x6f8, Guard::Dispatch)]
            } else {
                Vec::new()
            };
            assert_eq!(
                load_configuration(&mapped, 0x400, 0, wide),
                Some(LoadConfiguration {
                    cookie: Some(0x700),
                    functions: vec![0x740, 0x760],
                    guards,
                })
            );
        }
    }

    #[test]
    fn headers_and_tables_are_read_in_both_widths() {
        for wide in [false, true] {
            let bytes = image(wide);
            let headers = Headers::parse(&bytes).expect("headers");
            assert_eq!((headers.wide, headers.size), (wide, 0x400));
            assert_eq!(headers.optional, 0x58);
            assert_eq!(headers.directories, if wide { 0xc8 } else { 0xb8 });
            assert_eq!(headers.sections[0].size(), 0x250);
            assert_eq!(
                headers.sections[0].data(&bytes),
                Some(&bytes[0x180..0x180 + 0x250])
            );
            let mapped = |address: u32| bytes.get(address as usize..);
            let table = headers.table(EXPORTS).expect("exports");
            assert_eq!(
                exports(&mapped, table),
                Ok(vec![Export {
                    name: "one".to_owned(),
                    address: 0x380,
                    ordinal: 7,
                }])
            );
            let (address, _) = headers.table(IMPORTS).expect("imports");
            assert_eq!(
                imports(&mapped, address, headers.width(), bytes.len()),
                Ok(vec![Import {
                    library: "a.dll".to_owned(),
                    slots: 0x360,
                    functions: vec![Imported::Name("f".to_owned()), Imported::Ordinal(9)],
                }])
            );
        }
    }

    #[test]
    fn libraries_loaded_at_the_first_call_are_listed_as_the_others() {
        let mut bytes = image(true);
        for (offset, value) in [(0x274, 0x330u32), (0x27c, 0x3b0), (0x280, 0x340)] {
            put(&mut bytes, offset, &value.to_le_bytes());
        }
        let mapped = |address: u32| bytes.get(address as usize..);
        let found = delayed_imports(&mapped, 0x270, 8, bytes.len()).expect("imports");
        assert_eq!(found[0].slots, 0x3b0);
        assert_eq!(
            Ok(&found[0].functions),
            imports(&mapped, 0x300, 8, bytes.len())
                .as_ref()
                .map(|imports| &imports[0].functions)
        );
        assert_eq!(found.len(), 1);
    }

    #[test]
    fn a_table_outside_the_image_is_an_error() {
        let mut bytes = image(true);
        assert!(Headers::parse(&bytes[..0x100]).is_err());
        let mapped = |address: u32| bytes.get(address as usize..);
        assert!(imports(&mapped, 0x300, 8, 8).is_err());
        put(&mut bytes, 0x218, &u32::MAX.to_le_bytes());
        let mapped = |address: u32| bytes.get(address as usize..);
        assert!(exports(&mapped, (0x200, 0x60)).is_err());
        assert!(exports(&mapped, (0x200, 20)).is_err());
    }
}
