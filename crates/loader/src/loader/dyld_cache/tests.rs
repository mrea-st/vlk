use std::mem::{offset_of, size_of};

use object::read::{Object, ObjectSection, ObjectSegment, ObjectSymbol};
use object::{LittleEndian as LE, macho};

use super::*;

type Header = macho::DyldCacheHeader<LE>;

const BASE: u64 = 0x1_8000_0000;
const IMAGE: u64 = BASE + 0x4000;
const TEXT: u64 = IMAGE + 0x400;
const DATA: u64 = BASE + 0x10000;
/// The image's data segment starts past a pointer of the image before it.
const SEGMENT: u64 = DATA + 0x10;
const LINKEDIT: u64 = BASE + 0x20000;
const PATH: &str = "/usr/lib/libexample.dylib";

fn put(bytes: &mut Vec<u8>, at: usize, data: &[u8]) {
    if bytes.len() < at + data.len() {
        bytes.resize(at + data.len(), 0);
    }
    bytes[at..at + data.len()].copy_from_slice(data);
}

fn put32(bytes: &mut Vec<u8>, at: usize, value: u32) {
    put(bytes, at, &value.to_le_bytes());
}

fn put64(bytes: &mut Vec<u8>, at: usize, value: u64) {
    put(bytes, at, &value.to_le_bytes());
}

#[derive(Clone, Copy, PartialEq)]
enum Slide {
    V1,
    V2,
    V3,
    V5,
}

/// The raw pointers of the data mapping's page: one of the image before at
/// `DATA`, then the image's own plain pointer and signed pointer.
fn pointers(slide: Slide) -> [u64; 3] {
    let plain = TEXT + 0x10 - BASE;
    let signed = TEXT + 0x20 - BASE;
    match slide {
        Slide::V1 => [BASE, TEXT + 0x10, TEXT + 0x20],
        Slide::V2 => {
            // Each delta counts four-byte steps in bits 40 to 55.
            [BASE, (TEXT + 0x10) | 2 << 40, TEXT + 0x20]
        }
        Slide::V3 => [
            BASE | 2 << 51,
            (TEXT + 0x10) | 0x2a << 43 | 1 << 51,
            1 << 63 | signed | 0x1234 << 32 | 1 << 48 | 2 << 49,
        ],
        Slide::V5 => [
            2 << 52 | 2,
            plain | 0x2a << 34 | 1 << 52,
            1 << 63 | signed | 0x1234 << 34 | 1 << 50 | 1 << 51,
        ],
    }
}

fn slide_info(slide: Slide) -> Vec<u8> {
    let mut info = Vec::new();
    match slide {
        Slide::V1 => {
            put32(&mut info, 0, 1);
            put32(&mut info, 4, 24);
            put32(&mut info, 8, 1);
            put32(&mut info, 12, 32);
            put32(&mut info, 16, 1);
            put32(&mut info, 20, 128);
            put(&mut info, 24, &0u16.to_le_bytes());
            // The words at 0, 0x10 and 0x18 start pointers.
            put(&mut info, 32, &[0x51]);
            info.resize(32 + 128, 0);
        }
        Slide::V2 => {
            put32(&mut info, 0, 2);
            put32(&mut info, 4, 0x4000);
            put32(&mut info, 8, 40);
            put32(&mut info, 12, 1);
            put32(&mut info, 16, 42);
            put32(&mut info, 20, 2);
            put64(&mut info, 24, 0x00ff_ff00_0000_0000);
            put64(&mut info, 32, 0);
            // Two chains through the page's extras: the first ends at the
            // image before, the second holds the image's pointers.
            put(&mut info, 40, &(0x8000u16).to_le_bytes());
            put(&mut info, 42, &0u16.to_le_bytes());
            put(&mut info, 44, &(0x8000u16 | (0x10 / 4)).to_le_bytes());
        }
        Slide::V3 | Slide::V5 => {
            put32(&mut info, 0, if slide == Slide::V3 { 3 } else { 5 });
            put32(&mut info, 4, 0x4000);
            put32(&mut info, 8, 1);
            put64(&mut info, 16, BASE);
            put(&mut info, 24, &0u16.to_le_bytes());
        }
    }
    info
}

struct Cache {
    bytes: Vec<u8>,
}

/// An exports trie with `name` at `TEXT + 0x10`.
fn exports(name: &str) -> Vec<u8> {
    let mut trie = vec![0, 1];
    trie.extend_from_slice(name.as_bytes());
    trie.extend_from_slice(&[0, name.len() as u8 + 4]);
    trie.extend_from_slice(&[3, 0, 0x90, 0x08, 0]);
    trie
}

fn nlist(name: u32, kind: u8, section: u8, value: u64) -> Vec<u8> {
    let mut entry = Vec::new();
    put32(&mut entry, 0, name);
    entry.push(kind);
    entry.push(section);
    entry.extend_from_slice(&0u16.to_le_bytes());
    entry.extend_from_slice(&value.to_le_bytes());
    entry
}

fn command(cmd: u32, body: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::new();
    put32(&mut bytes, 0, cmd);
    put32(&mut bytes, 4, (8 + body.len()) as u32);
    bytes.extend_from_slice(body);
    bytes
}

fn segment(
    name: &str,
    address: u64,
    size: u64,
    offset: u64,
    sections: &[(&str, u64, u64)],
) -> Vec<u8> {
    let mut body = Vec::new();
    let mut name16 = [0u8; 16];
    name16[..name.len()].copy_from_slice(name.as_bytes());
    body.extend_from_slice(&name16);
    for value in [address, size, offset, size] {
        body.extend_from_slice(&value.to_le_bytes());
    }
    for value in [5u32, 5, sections.len() as u32, 0] {
        body.extend_from_slice(&value.to_le_bytes());
    }
    for &(section, address, size) in sections {
        let mut name = [0u8; 16];
        name[..section.len()].copy_from_slice(section.as_bytes());
        body.extend_from_slice(&name);
        body.extend_from_slice(&name16);
        body.extend_from_slice(&address.to_le_bytes());
        body.extend_from_slice(&size.to_le_bytes());
        for value in [
            if name16.starts_with(b"__TEXT") {
                0x4000 + (address - IMAGE) as u32
            } else {
                0x8000 + (address - DATA) as u32
            },
            3,
            0,
            0,
            if name16.starts_with(b"__TEXT") {
                0x8000_0400
            } else {
                0
            },
            0,
            0,
            0,
        ] {
            body.extend_from_slice(&value.to_le_bytes());
        }
    }
    command(macho::LC_SEGMENT_64.0, &body)
}

/// A cache of one image, with its data mapping slid by `slide` and, when
/// `locals`, its local symbols kept apart from its symbol table.
fn cache(slide: Slide, locals: bool) -> Cache {
    cache_exporting(slide, locals, "_exported")
}

fn cache_exporting(slide: Slide, locals: bool, export: &str) -> Cache {
    let header_size = size_of::<Header>();
    let mut bytes = vec![0; 0x10000];
    put(&mut bytes, 0, b"dyld_v1  arm64e\0");
    put32(
        &mut bytes,
        offset_of!(Header, mapping_offset),
        header_size as u32,
    );
    put(&mut bytes, offset_of!(Header, uuid), &[7; 16]);
    let mappings = header_size;
    put32(
        &mut bytes,
        offset_of!(Header, mapping_with_slide_offset),
        mappings as u32,
    );
    put32(&mut bytes, offset_of!(Header, mapping_with_slide_count), 3);
    let slide_at = 0x10000;
    let slide_bytes = slide_info(slide);
    for (index, (address, size, offset, protection, slide)) in [
        (BASE, 0x8000u64, 0u64, 5u32, None),
        (DATA, 0x4000, 0x8000, 3, Some((slide_at, slide_bytes.len()))),
        (LINKEDIT, 0x4000, 0xc000, 1, None),
    ]
    .into_iter()
    .enumerate()
    {
        let at = mappings + index * size_of::<macho::DyldCacheMappingAndSlideInfo<LE>>();
        put64(&mut bytes, at, address);
        put64(&mut bytes, at + 8, size);
        put64(&mut bytes, at + 16, offset);
        if let Some((slide_at, size)) = slide {
            put64(&mut bytes, at + 24, slide_at as u64);
            put64(&mut bytes, at + 32, size as u64);
        }
        put32(&mut bytes, at + 48, protection);
        put32(&mut bytes, at + 52, protection);
    }
    let images = mappings + 3 * size_of::<macho::DyldCacheMappingAndSlideInfo<LE>>();
    put32(&mut bytes, offset_of!(Header, images_offset), images as u32);
    put32(&mut bytes, offset_of!(Header, images_count), 1);
    put32(
        &mut bytes,
        offset_of!(Header, sub_cache_array_offset),
        header_size as u32,
    );
    let path = images + 32;
    put64(&mut bytes, images, IMAGE);
    put32(&mut bytes, images + 24, path as u32);
    put(&mut bytes, path, PATH.as_bytes());

    // The shared string table holds a name of another image first.
    let strings = b"\0_other\0_exported\0<redacted>\0".to_vec();
    let mut symbols = Vec::new();
    symbols.extend(nlist(18, macho::N_SECT.0, 1, TEXT + 0x30));
    symbols.extend(nlist(8, macho::N_SECT.0 | macho::N_EXT.0, 1, TEXT + 0x10));
    let linkedit_strings = 0xc000 + 0x100;
    let linkedit_symbols = 0xc000 + 0x200;
    let linkedit_exports = 0xc000 + 0x300;
    let linkedit_starts = 0xc000 + 0x340;
    put(&mut bytes, linkedit_strings, &strings);
    put(&mut bytes, linkedit_symbols, &symbols);
    put(&mut bytes, linkedit_exports, &exports(export));
    put(&mut bytes, linkedit_starts, &[0x80, 0x08, 0x10, 0]);

    let mut commands = Vec::new();
    commands.extend(segment(
        "__TEXT",
        IMAGE,
        0x4000,
        0x4000,
        &[("__text", TEXT, 0x100)],
    ));
    commands.extend(segment(
        "__DATA_CONST",
        SEGMENT,
        0x18,
        0x8010,
        &[("__const", SEGMENT, 0x18)],
    ));
    commands.extend(segment("__LINKEDIT", LINKEDIT, 0x4000, 0xc000, &[]));
    let mut symtab = Vec::new();
    for value in [
        linkedit_symbols as u32,
        2,
        linkedit_strings as u32,
        strings.len() as u32,
    ] {
        symtab.extend_from_slice(&value.to_le_bytes());
    }
    commands.extend(command(macho::LC_SYMTAB.0, &symtab));
    let mut dysymtab = vec![0u8; 72];
    for (index, value) in [0u32, 1, 1, 1, 2, 0].into_iter().enumerate() {
        put32(&mut dysymtab, index * 4, value);
    }
    commands.extend(command(macho::LC_DYSYMTAB.0, &dysymtab));
    let linkedit_data = |cmd: u32, offset: usize, size: usize| {
        let mut body = Vec::new();
        body.extend_from_slice(&(offset as u32).to_le_bytes());
        body.extend_from_slice(&(size as u32).to_le_bytes());
        command(cmd, &body)
    };
    commands.extend(linkedit_data(
        macho::LC_DYLD_EXPORTS_TRIE.0,
        linkedit_exports,
        exports(export).len(),
    ));
    commands.extend(linkedit_data(
        macho::LC_FUNCTION_STARTS.0,
        linkedit_starts,
        4,
    ));
    commands.extend(linkedit_data(macho::LC_CODE_SIGNATURE.0, 0xc000, 0x10));
    let mut header = Vec::new();
    for value in [
        0xfeed_facfu32,
        macho::CPU_TYPE_ARM64.0,
        2,
        macho::MH_DYLIB.0,
        8,
        commands.len() as u32,
        MH_DYLIB_IN_CACHE,
        0,
    ] {
        header.extend_from_slice(&value.to_le_bytes());
    }
    put(&mut bytes, 0x4000, &header);
    put(&mut bytes, 0x4020, &commands);
    // Code at the start of `__text`, to tell the copy from the cache.
    put32(&mut bytes, 0x4400, 0xd65f_03c0);

    for (index, raw) in pointers(slide).into_iter().enumerate() {
        put64(
            &mut bytes,
            0x8000 + index * 8 + if index == 0 { 0 } else { 8 },
            raw,
        );
    }
    put(&mut bytes, slide_at, &slide_bytes);

    if locals {
        let at = 0x11000;
        let names = b"\0_helper\0";
        let local = nlist(1, macho::N_SECT.0, 1, TEXT + 0x30);
        let mut info = Vec::new();
        for value in [24u32, 1, 40, names.len() as u32, 52, 1] {
            info.extend_from_slice(&value.to_le_bytes());
        }
        info.extend_from_slice(&local);
        info.extend_from_slice(names);
        info.resize(52, 0);
        info.extend_from_slice(&(IMAGE - BASE).to_le_bytes());
        info.extend_from_slice(&0u32.to_le_bytes());
        info.extend_from_slice(&1u32.to_le_bytes());
        put(&mut bytes, at, &info);
        put64(
            &mut bytes,
            offset_of!(Header, local_symbols_offset),
            at as u64,
        );
        put64(
            &mut bytes,
            offset_of!(Header, local_symbols_size),
            info.len() as u64,
        );
    }
    Cache { bytes }
}

fn rebuilt(slide: Slide, locals: bool) -> Rebuilt {
    let cache = cache(slide, locals);
    match rebuild(cache.bytes.as_slice(), &[], Some(PATH), &|_| None) {
        Ok(rebuilt) => rebuilt,
        Err(error) => panic!("{error}"),
    }
}

fn word(file: &object::File<'_>, address: u64) -> u64 {
    for section in file.sections() {
        if let Some(bytes) = section.data_range(address, 8).ok().flatten() {
            return u64::from_le_bytes(bytes.try_into().unwrap());
        }
    }
    panic!("no section holds {address:#x}");
}

#[test]
fn every_slide_version_decodes_the_image_pointers_and_nothing_outside() {
    for slide in [Slide::V1, Slide::V2, Slide::V3, Slide::V5] {
        let rebuilt = rebuilt(slide, false);
        let file = object::File::parse(rebuilt.bytes.as_slice()).unwrap();
        let high = if matches!(slide, Slide::V1 | Slide::V2) {
            0
        } else {
            0x2a << 56
        };
        assert_eq!(word(&file, SEGMENT), (TEXT + 0x10) | high);
        assert_eq!(word(&file, SEGMENT + 8), TEXT + 0x20);
        let segment = file
            .segments()
            .find(|segment| segment.name() == Ok(Some("__DATA_CONST")))
            .unwrap();
        assert_eq!(segment.size(), 0x18);
    }
}

#[test]
fn the_rebuilt_file_keeps_the_image_symbols_exports_and_code() {
    let rebuilt = rebuilt(Slide::V5, false);
    let file = object::File::parse(rebuilt.bytes.as_slice()).unwrap();
    let names: Vec<_> = file
        .symbols()
        .map(|symbol| (symbol.name().unwrap().to_owned(), symbol.address()))
        .collect();
    assert_eq!(
        names,
        [
            ("<redacted>".to_owned(), TEXT + 0x30),
            ("_exported".to_owned(), TEXT + 0x10)
        ]
    );
    let exports: Vec<_> = file
        .exports()
        .unwrap()
        .map(|export| {
            let export = export.unwrap();
            let object::read::NameOrOrdinal::Name(name) = export.name() else {
                panic!("an export by ordinal");
            };
            let object::read::ExportTarget::Address { address } = export.target() else {
                panic!("an export without an address");
            };
            (name.to_vec(), address)
        })
        .collect();
    assert_eq!(exports, [(b"_exported".to_vec(), TEXT + 0x10)]);
    let text = file.section_by_name("__text").unwrap();
    assert_eq!(text.address(), TEXT);
    assert_eq!(&text.data().unwrap()[..4], &0xd65f_03c0u32.to_le_bytes());
    let object::File::MachO64(macho) = &file else {
        panic!("not a 64-bit Mach-O file");
    };
    assert_eq!(
        macho.macho_header().flags(macho.endian()).0 & MH_DYLIB_IN_CACHE,
        0
    );
    let mut commands = macho.macho_load_commands().unwrap();
    while let Some(command) = commands.next().unwrap() {
        assert_ne!(command.cmd(), macho::LC_CODE_SIGNATURE);
    }
    // Only the strings the image's symbols use are kept.
    assert!(!rebuilt.bytes.windows(6).any(|window| window == b"_other"));
    assert_eq!(rebuilt.container.format, "dyld cache");
    assert_eq!(rebuilt.container.members, [PATH]);
}

#[test]
fn local_symbols_kept_apart_replace_the_placeholders() {
    let rebuilt = rebuilt(Slide::V3, true);
    let file = object::File::parse(rebuilt.bytes.as_slice()).unwrap();
    let names: Vec<_> = file
        .symbols()
        .map(|symbol| symbol.name().unwrap().to_owned())
        .collect();
    assert_eq!(names, ["_helper", "_exported"]);
    assert!(
        file.symbol_by_name("_helper")
            .is_some_and(|symbol| symbol.is_local())
    );
    assert!(
        file.symbol_by_name("_exported")
            .is_some_and(|symbol| symbol.is_global())
    );
}

#[test]
fn a_cache_names_its_images_when_none_or_another_is_picked() {
    let cache = cache(Slide::V5, false);
    let error = rebuild(cache.bytes.as_slice(), &[], None, &|_| None)
        .err()
        .unwrap()
        .to_string();
    assert!(
        error.contains("--member") && error.contains(PATH),
        "{error}"
    );
    let error = rebuild(
        cache.bytes.as_slice(),
        &[],
        Some("/usr/lib/libnone.dylib"),
        &|_| None,
    )
    .err()
    .unwrap()
    .to_string();
    assert!(
        error.contains("no image") && error.contains(PATH),
        "{error}"
    );
}

#[test]
fn the_digest_follows_the_cache_and_the_image() {
    let first = rebuilt(Slide::V5, false);
    // Slide formats that decode to the same image give the same digest.
    assert_eq!(first.digest, rebuilt(Slide::V3, false).digest);
    let mut other = cache(Slide::V5, false);
    put(&mut other.bytes, offset_of!(Header, uuid), &[8; 16]);
    let other = rebuild(other.bytes.as_slice(), &[], Some(PATH), &|_| None)
        .ok()
        .unwrap();
    assert_ne!(first.digest, other.digest);
    let mut changed = cache(Slide::V5, false);
    let at = (TEXT - BASE) as usize;
    changed.bytes[at + 0x40] ^= 1;
    let changed = rebuild(changed.bytes.as_slice(), &[], Some(PATH), &|_| None)
        .ok()
        .unwrap();
    assert_ne!(first.digest, changed.digest);
}

#[test]
fn loading_a_cache_file_analyzes_the_member() {
    let cache = cache(Slide::V5, true);
    let directory = std::env::temp_dir().join(format!("vlk-dyld-cache-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("dyld_shared_cache_arm64e");
    std::fs::write(&path, &cache.bytes).unwrap();
    assert!(is_cache(&path.as_path().into()));
    let image = crate::loader::load(
        &path.as_path().into(),
        None,
        Some(PATH),
        None,
        &|_| None,
        |_| false,
    );
    std::fs::remove_dir_all(&directory).unwrap();
    let image = image.unwrap();
    let named = |name: &str| {
        image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .map(|function| function.addr)
    };
    assert_eq!(named("_exported"), Some(TEXT + 0x10));
    assert_eq!(named("_helper"), Some(TEXT + 0x30));
    assert!(image.functions.contains_key(&TEXT));
    assert_eq!(image.container.as_ref().unwrap().member, PATH);
}

#[test]
fn a_stub_between_images_leads_to_its_target_and_has_its_own_size() {
    let mut cache = cache(Slide::V5, false);
    let stub = (TEXT - BASE) as usize + 0x80;
    // adrp x17, DATA; add x17, x17, #0x10; ldr x16, [x17]; braa x16, x17
    for (index, word) in [0x9000_0071u32, 0x9100_4231, 0xf940_0230, 0xd71f_0a11]
        .into_iter()
        .enumerate()
    {
        put32(&mut cache.bytes, stub + index * 4, word);
    }
    // b +8
    put32(&mut cache.bytes, stub + 0x10, 0x1400_0002);
    let space = Space::new(cache.bytes.as_slice(), &[], Endianness::Little).unwrap();
    assert_eq!(
        outside::follow_stub(&space, TEXT + 0x80),
        Some((TEXT + 0x10, 16))
    );
    assert_eq!(
        outside::follow_stub(&space, TEXT + 0x90),
        Some((TEXT + 0x98, 4))
    );
    // Code that is no stub leads nowhere.
    assert_eq!(outside::follow_stub(&space, TEXT), None);
}

#[test]
fn the_pointers_of_every_slide_version_are_listed_with_their_targets() {
    for slide in [Slide::V1, Slide::V2, Slide::V3, Slide::V5] {
        let cache = cache(slide, false);
        let space = Space::new(cache.bytes.as_slice(), &[], Endianness::Little).unwrap();
        let image = rebuild_image(&space, None, IMAGE).unwrap();
        let high = if matches!(slide, Slide::V1 | Slide::V2) {
            0
        } else {
            0x2a << 56
        };
        assert_eq!(
            image.pointers.into_iter().collect::<Vec<_>>(),
            [(SEGMENT, (TEXT + 0x10) | high), (SEGMENT + 8, TEXT + 0x20)]
        );
    }
}

/// The offset in the test cache of the first section of its image's
/// `__TEXT` segment.
const FIRST_SECTION: usize = 0x4020 + size_of::<macho::SegmentCommand64<LE>>();

fn damaged(slide: Slide, locals: bool, at: usize, value: &[u8]) -> Result<Rebuilt> {
    let mut cache = cache(slide, locals);
    put(&mut cache.bytes, at, value);
    rebuild(cache.bytes.as_slice(), &[], Some(PATH), &|_| None)
}

#[test]
fn a_section_that_wraps_past_the_address_space_is_left_out() {
    let size = FIRST_SECTION + offset_of!(macho::Section64<LE>, size);
    for value in [u64::MAX, u64::MAX - 0x3ff, u64::MAX - 0x43f] {
        assert!(damaged(Slide::V5, false, size, &value.to_le_bytes()).is_ok());
    }
    let address = FIRST_SECTION + offset_of!(macho::Section64<LE>, addr);
    for value in [0, IMAGE - 1, u64::MAX] {
        assert!(damaged(Slide::V5, false, address, &value.to_le_bytes()).is_ok());
    }
}

#[test]
fn damaged_sizes_are_errors_and_end_no_process() {
    // A first segment shorter than the load commands it should hold.
    let size = 0x4020 + offset_of!(macho::SegmentCommand64<LE>, filesize);
    assert!(damaged(Slide::V5, false, size, &0x40u64.to_le_bytes()).is_err());
    // A mapping past the end of the address space.
    let mapping = size_of::<Header>();
    assert!(damaged(Slide::V5, false, mapping + 8, &u64::MAX.to_le_bytes()).is_err());
    // Local symbols past the end of the file.
    let locals = offset_of!(Header, local_symbols_offset);
    assert!(damaged(Slide::V5, true, locals, &(u64::MAX - 8).to_le_bytes()).is_err());
    // A chain step made of every bit of a pointer, and one made of none.
    for mask in [0, u64::MAX] {
        let _ = damaged(Slide::V2, false, 0x10000 + 24, &u64::to_le_bytes(mask));
    }
}

#[test]
fn damaged_bytes_anywhere_in_the_tables_end_no_process() {
    let headers = 0..size_of::<Header>() + 0x200;
    let image = 0x4000..0x4000 + 0x380;
    let slide = 0x10000..0x10000 + 0x30;
    let locals = 0x11000..0x11000 + 0x40;
    for at in headers.chain(image).chain(slide).chain(locals).step_by(4) {
        for value in [0u32, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            for slide in [Slide::V1, Slide::V2, Slide::V5] {
                let _ = damaged(slide, true, at, &value.to_le_bytes());
            }
        }
    }
}

#[test]
fn a_message_and_a_shared_pointer_between_images_are_named() {
    use super::super::argument_stubs::{ArgumentStub, Held};
    use super::super::discover::Reference;

    const USER: u64 = IMAGE + 0x2000;
    const USER_PATH: &str = "/usr/lib/libuser.dylib";
    const STUB: u64 = TEXT + 0x80;
    const SELECTOR: u64 = TEXT + 0x200;

    struct Reached;
    impl Scan for Reached {
        fn function_starts(&self, _: &super::super::Image, _: &[u8], _: u64) -> Vec<u64> {
            Vec::new()
        }
        fn opens(&self, _: &[u8]) -> bool {
            false
        }
        fn references(&self, _: &[u8], _: u64, found: &mut dyn FnMut(Reference)) {
            found(Reference::Branch(STUB));
            found(Reference::Data(SEGMENT));
        }
    }

    let mut cache = cache_exporting(Slide::V5, false, "_objc_msgSend");
    let bytes = &mut cache.bytes;
    let place = |address: u64| (address - BASE) as usize;
    // Programs cannot write to the pointers.
    let mapping = size_of::<macho::DyldCacheMappingAndSlideInfo<LE>>();
    put32(bytes, size_of::<Header>() + mapping + 52, 1);
    // adrp x1, SELECTOR; add x1, x1, #0x600; b TEXT + 0x10
    for (index, word) in [0x9000_0001u32, 0x9118_0021, 0x17ff_ffe2]
        .into_iter()
        .enumerate()
    {
        put32(bytes, place(STUB) + index * 4, word);
    }
    put(bytes, place(SELECTOR), b"count\0");

    let images = 0x1800;
    put32(bytes, offset_of!(Header, images_offset), images as u32);
    put32(bytes, offset_of!(Header, images_count), 2);
    for (index, (address, path)) in [(IMAGE, PATH), (USER, USER_PATH)].into_iter().enumerate() {
        let name = images + 0x100 * (index + 1);
        put64(bytes, images + index * 32, address);
        put32(bytes, images + index * 32 + 24, name as u32);
        put(bytes, name, path.as_bytes());
    }
    let mut library = [24u32, 0, 0, 0].map(u32::to_le_bytes).concat();
    // The image that it branches to is a copy of the library that it loads.
    library.extend_from_slice(b"/usr/lib/libother.dylib");
    library.resize(library.len().next_multiple_of(8), 0);
    let commands = [
        segment(
            "__TEXT",
            USER,
            0x1000,
            0x6000,
            &[("__text", USER + 0x400, 0x10)],
        ),
        command(macho::LC_LOAD_DYLIB.0, &library),
        segment("__LINKEDIT", LINKEDIT, 0x4000, 0xc000, &[]),
    ]
    .concat();
    let header = [
        0xfeed_facfu32,
        macho::CPU_TYPE_ARM64.0,
        2,
        macho::MH_DYLIB.0,
        3,
        commands.len() as u32,
        MH_DYLIB_IN_CACHE,
        0,
    ];
    put(bytes, place(USER), &header.map(u32::to_le_bytes).concat());
    put(bytes, place(USER) + 32, &commands);

    let rebuilt = rebuild(bytes.as_slice(), &[], Some(USER_PATH), &|_| Some(&Reached)).unwrap();
    let outside = &rebuilt.outside;
    let stub = ArgumentStub {
        arguments: vec![(1, Held::Address(SELECTOR))],
        function: Held::Address(TEXT + 0x10),
    };
    assert_eq!(outside.messages, [(STUB, stub, 12)]);
    let named = |address: u64| {
        let mut functions = outside.functions.iter();
        functions.find_map(|(at, name, _)| (*at == address).then_some(name.as_str()))
    };
    assert_eq!(named(STUB), Some("_objc_msgSend$count"));
    assert_eq!(named(TEXT + 0x10), Some("_objc_msgSend"));
    assert_eq!(outside.pointers, [(SEGMENT, "_objc_msgSend".to_owned())]);
    let copied = |name: &str| {
        let section = outside.copies.iter().find(|section| section.name == name)?;
        let start = section.file_offset? as usize;
        let bytes = &rebuilt.bytes[start..start + section.file_size as usize];
        Some((section.vaddr, bytes))
    };
    assert_eq!(copied("__cache_strings"), Some((SELECTOR, &b"count\0"[..])));
    let pointer = ((TEXT + 0x10) | (0x2a << 56)).to_le_bytes();
    assert_eq!(copied("__cache_got"), Some((SEGMENT, &pointer[..])));
}
