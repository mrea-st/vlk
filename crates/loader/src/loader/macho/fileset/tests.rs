use object::read::{Object, ObjectSection};

use super::*;

const BASE: u64 = 0xffff_fe00_0700_0000;

fn put(bytes: &mut Vec<u8>, at: usize, data: &[u8]) {
    if bytes.len() < at + data.len() {
        bytes.resize(at + data.len(), 0);
    }
    bytes[at..at + data.len()].copy_from_slice(data);
}

fn command(cmd: u32, body: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&cmd.to_le_bytes());
    bytes.extend_from_slice(&((8 + body.len()) as u32).to_le_bytes());
    bytes.extend_from_slice(body);
    bytes
}

fn name16(name: &str) -> [u8; 16] {
    let mut bytes = [0; 16];
    bytes[..name.len()].copy_from_slice(name.as_bytes());
    bytes
}

/// A segment command whose file offsets follow its addresses from
/// `BASE` at offset zero, with sections of the given names, places and
/// flags.
fn segment(name: &str, range: Range<u64>, sections: &[(&str, Range<u64>, u32)]) -> Vec<u8> {
    let mut body = Vec::new();
    body.extend_from_slice(&name16(name));
    let size = range.end - range.start;
    for value in [range.start, size, range.start - BASE, size] {
        body.extend_from_slice(&value.to_le_bytes());
    }
    for value in [7u32, 7, sections.len() as u32, 0] {
        body.extend_from_slice(&value.to_le_bytes());
    }
    for (section, place, flags) in sections {
        body.extend_from_slice(&name16(section));
        body.extend_from_slice(&name16(name));
        body.extend_from_slice(&place.start.to_le_bytes());
        body.extend_from_slice(&(place.end - place.start).to_le_bytes());
        for value in [(place.start - BASE) as u32, 2, 0, 0, *flags, 0, 0, 0] {
            body.extend_from_slice(&value.to_le_bytes());
        }
    }
    command(macho::LC_SEGMENT_64.0, &body)
}

fn header(filetype: u32, commands: &[Vec<u8>]) -> Vec<u8> {
    let size: usize = commands.iter().map(Vec::len).sum();
    let mut bytes = Vec::new();
    for value in [
        0xfeed_facfu32,
        macho::CPU_TYPE_ARM64.0,
        2,
        filetype,
        commands.len() as u32,
        size as u32,
        0,
        0,
    ] {
        bytes.extend_from_slice(&value.to_le_bytes());
    }
    for command in commands {
        bytes.extend_from_slice(command);
    }
    bytes
}

fn linkedit(cmd: u32, offset: usize, size: usize) -> Vec<u8> {
    let mut body = Vec::new();
    body.extend_from_slice(&(offset as u32).to_le_bytes());
    body.extend_from_slice(&(size as u32).to_le_bytes());
    command(cmd, &body)
}

const CODE: u32 = macho::S_ATTR_PURE_INSTRUCTIONS.0 | macho::S_ATTR_SOME_INSTRUCTIONS.0;

const SIGNATURE: &[u8] = b"signature";

/// Two entries, each with code, data, a symbol table and function starts:
/// both name a function `_start`, and the second has a datum.
fn collection() -> Vec<u8> {
    let mut bytes = vec![0; 0x10000];
    let text_exec = BASE + 0x8000;
    let data = BASE + 0xc000;
    let linkedit_at = 0xe000;
    let mut tables = 0usize;
    let mut entries = Vec::new();
    for (index, id) in ["com.example.kernel", "com.example.driver"]
        .iter()
        .enumerate()
    {
        let header_at = 0x4000 + index * 0x1000;
        let text = BASE + header_at as u64;
        let code = text_exec + index as u64 * 0x1000;
        let datum = data + index as u64 * 0x100;
        // Symbol table: `_start` in section 2 and, for the second entry,
        // `_datum` in section 3.
        let names = b"\0_start\0_datum\0";
        let mut symbols = Vec::new();
        let mut nlist = |name: u32, section: u8, value: u64| {
            symbols.extend_from_slice(&name.to_le_bytes());
            symbols.push(macho::N_SECT.0 | macho::N_EXT.0);
            symbols.push(section);
            symbols.extend_from_slice(&0u16.to_le_bytes());
            symbols.extend_from_slice(&value.to_le_bytes());
        };
        nlist(1, 2, code + 0x10);
        if index == 1 {
            nlist(8, 3, datum);
        }
        let symbols_at = linkedit_at + tables;
        put(&mut bytes, symbols_at, &symbols);
        let names_at = symbols_at + symbols.len();
        put(&mut bytes, names_at, names);
        // Function starts from the entry's `__TEXT`: `_start` and one more.
        let mut starts = Vec::new();
        super::leb128(&mut starts, code + 0x10 - text);
        super::leb128(&mut starts, 0x20);
        starts.push(0);
        let starts_at = names_at + names.len();
        put(&mut bytes, starts_at, &starts);
        tables += symbols.len() + names.len() + starts.len() + 8;
        let mut symtab = Vec::new();
        for value in [
            symbols_at as u32,
            symbols.len() as u32 / 16,
            names_at as u32,
            names.len() as u32,
        ] {
            symtab.extend_from_slice(&value.to_le_bytes());
        }
        let entry = header(
            if index == 0 {
                macho::MH_EXECUTE.0
            } else {
                macho::MH_KEXT_BUNDLE.0
            },
            &[
                segment(
                    "__TEXT",
                    text..text + 0x1000,
                    &[("__const", text + 0x800..text + 0x900, 0)],
                ),
                segment(
                    "__TEXT_EXEC",
                    code..code + 0x1000,
                    &[("__text", code..code + 0x100, CODE)],
                ),
                segment(
                    "__DATA",
                    datum..datum + 0x100,
                    &[("__data", datum..datum + 0x10, 0)],
                ),
                command(macho::LC_SYMTAB.0, &symtab),
                linkedit(macho::LC_FUNCTION_STARTS.0, starts_at, starts.len()),
            ],
        );
        put(&mut bytes, header_at, &entry);
        // Code at the start of `_start`.
        put(
            &mut bytes,
            (code + 0x10 - BASE) as usize,
            &0xd65f_03c0u32.to_le_bytes(),
        );
        entries.push((id, text, header_at));
    }
    let mut commands = vec![
        segment("__TEXT", BASE..BASE + 0x8000, &[]),
        segment("__TEXT_EXEC", text_exec..text_exec + 0x4000, &[]),
        segment("__DATA", data..data + 0x2000, &[]),
        segment("__LINKEDIT", BASE + 0xe000..BASE + 0x10000, &[]),
    ];
    for (id, text, header_at) in entries {
        let mut body = Vec::new();
        body.extend_from_slice(&text.to_le_bytes());
        body.extend_from_slice(&(header_at as u64).to_le_bytes());
        body.extend_from_slice(&32u32.to_le_bytes());
        body.extend_from_slice(&0u32.to_le_bytes());
        let mut name = id.as_bytes().to_vec();
        name.resize((name.len() + 1).next_multiple_of(8), 0);
        body.extend_from_slice(&name);
        commands.push(command(macho::LC_FILESET_ENTRY.0, &body));
    }
    put(&mut bytes, 0xf000, SIGNATURE);
    commands.push(linkedit(
        macho::LC_CODE_SIGNATURE.0,
        0xf000,
        SIGNATURE.len(),
    ));
    let top = header(macho::MH_FILESET.0, &commands);
    put(&mut bytes, 0, &top);
    bytes
}

#[test]
fn a_collection_becomes_one_file_with_every_entry_section() {
    let bytes = collection();
    assert!(is_fileset(&bytes));
    let rebuilt = rebuild(&bytes).unwrap();
    assert!(!is_fileset(&rebuilt.bytes));
    let file = object::File::parse(rebuilt.bytes.as_slice()).unwrap();
    let texts: Vec<_> = file
        .sections()
        .filter(|section| section.name() == Ok("__text"))
        .map(|section| {
            (
                section.address(),
                section.data().unwrap()[0x10..0x14].to_vec(),
            )
        })
        .collect();
    assert_eq!(
        texts,
        [
            (BASE + 0x8000, 0xd65f_03c0u32.to_le_bytes().to_vec()),
            (BASE + 0x9000, 0xd65f_03c0u32.to_le_bytes().to_vec()),
        ]
    );
    assert_eq!(file.sections().count(), 6);
    let ids: Vec<_> = rebuilt
        .entries
        .iter()
        .map(|entry| entry.id.as_str())
        .collect();
    assert_eq!(ids, ["com.example.kernel", "com.example.driver"]);
    assert!(
        rebuilt.entries[1]
            .ranges
            .contains(&(BASE + 0x9000..BASE + 0xa000))
    );
    assert_eq!(
        rebuilt.symbols,
        [
            Symbol {
                address: BASE + 0x8010,
                name: "_start".to_owned(),
                code: true,
            },
            Symbol {
                address: BASE + 0x9010,
                name: "_start".to_owned(),
                code: true,
            },
            Symbol {
                address: BASE + 0xc100,
                name: "_datum".to_owned(),
                code: false,
            },
        ]
    );
}

#[test]
fn loading_a_collection_finds_every_entry_function_and_keeps_to_a_member() {
    let directory = std::env::temp_dir().join(format!("vlk-fileset-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("kernelcache");
    std::fs::write(&path, collection()).unwrap();
    let load = |member| {
        crate::loader::load(
            &path.as_path().into(),
            None,
            member,
            None,
            &|_| None,
            |_| false,
        )
    };
    let whole = load(None);
    let driver = load(Some("com.example.driver"));
    let missing = load(Some("com.example.none"));
    std::fs::remove_dir_all(&directory).unwrap();
    let whole = whole.unwrap();
    for address in [BASE + 0x8010, BASE + 0x8030, BASE + 0x9010, BASE + 0x9030] {
        assert!(whole.functions.contains_key(&address), "{address:#x}");
    }
    assert_eq!(
        whole.functions[&(BASE + 0x9010)].name.as_deref(),
        Some("_start")
    );
    assert_eq!(whole.data_symbols[&(BASE + 0xc100)], "_datum");
    assert_eq!(
        whole
            .module_at(BASE + 0x9010)
            .map(|module| module.name.as_str()),
        Some("com.example.driver")
    );
    assert!(whole.container.is_none());
    assert!(whole.in_scope(BASE + 0x8010));
    let driver = driver.unwrap();
    assert!(driver.in_scope(BASE + 0x9010));
    assert!(!driver.in_scope(BASE + 0x8010));
    assert_eq!(driver.container.as_ref().unwrap().members.len(), 2);
    let error = missing.err().unwrap().to_string();
    assert!(error.contains("com.example.kernel"), "{error}");
}

#[test]
fn entries_that_share_a_header_are_refused() {
    let mut bytes = collection();
    let second: Vec<u8> = [0x5000u64.to_le_bytes(), 32u64.to_le_bytes()].concat();
    let at = bytes
        .windows(second.len())
        .position(|window| window == second)
        .unwrap();
    put(&mut bytes, at, &0x4000u64.to_le_bytes());
    assert!(rebuild(&bytes).is_err());
}

#[test]
fn damaged_bytes_in_the_headers_end_no_process() {
    let bytes = collection();
    for start in [0, 0x4000, 0x5000] {
        for at in start..start + 0x400 {
            for value in [0xff, 0x80] {
                let mut damaged = bytes.clone();
                damaged[at] = value;
                _ = rebuild(&damaged);
            }
        }
    }
}

#[test]
fn a_kept_command_still_points_to_its_data() {
    use object::read::macho::MachHeader as _;
    let rebuilt = rebuild(&collection()).unwrap().bytes;
    let header = macho::MachHeader64::<object::Endianness>::parse(&*rebuilt, 0).unwrap();
    let endian = object::Endianness::Little;
    let mut commands = header.load_commands(endian, &*rebuilt, 0).unwrap();
    let signature = std::iter::from_fn(|| commands.next().unwrap())
        .find(|command| command.cmd() == macho::LC_CODE_SIGNATURE)
        .unwrap();
    let data: &macho::LinkeditDataCommand<object::Endianness> = signature.data().unwrap();
    let at = data.dataoff.get(endian) as usize;
    assert_eq!(&rebuilt[at..][..SIGNATURE.len()], SIGNATURE);
}
