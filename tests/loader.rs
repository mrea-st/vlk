//! What the loader reads where the program reads it: pointers a dynamic
//! loader fills, and data a damaged header places out of reach.

use crate::common;

use vlk::service::Binary;

#[test]
fn macho_function_starts_separate_adjacent_leaf_functions() {
    for fixture in ["rust_probe_arm64", "rust_probe_arm64_stripped"] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        assert_eq!(binary.image().entry, Some(0x10000094c), "{fixture}");
        let first = &binary.image().functions[&0x10002e658];
        assert_eq!(first.size, Some(20), "{fixture}");
        assert!(
            first
                .sources
                .contains(&vlk::loader::NameSource::FunctionStarts)
        );
        assert!(binary.image().functions.contains_key(&0x10002e66c));
        let code = binary.decompile(0x10002e658, None).unwrap();
        assert!(!code.contains("L_10002e66c"), "{code}");
        let next = binary.decompile(0x10002e66c, None).unwrap();
        assert!(next.contains("a0"), "{next}");
    }
}

#[test]
fn malformed_macho_function_start_deltas_do_not_panic() {
    let mut bytes =
        std::fs::read(common::fixtures_dir().join("rust_probe_arm64_stripped")).unwrap();
    let object::File::MachO64(file) = object::File::parse(bytes.as_slice()).unwrap() else {
        panic!("Mach-O fixture");
    };
    let mut commands = file.macho_load_commands().unwrap();
    let mut range = None;
    while let Some(command) = commands.next().unwrap() {
        if let object::read::macho::LoadCommandVariant::LinkeditData(command) =
            command.variant().unwrap()
            && command.cmd.get(file.endian()) == object::macho::LC_FUNCTION_STARTS
        {
            let start = command.dataoff.get(file.endian()) as usize;
            range = Some(start..start + command.datasize.get(file.endian()) as usize);
            break;
        }
    }
    bytes[range.expect("function starts")].fill(0xff);
    let directory = common::scratch("malformed-macho-starts");
    let path = directory.join("malformed");
    std::fs::write(&path, bytes).unwrap();
    Binary::open(&path).expect("damaged start deltas leave other function sources usable");
}

#[test]
fn debug_members_keep_their_declared_types_and_widths() {
    for isa in ["aarch64", "x86_64"] {
        for level in ["O0", "O2"] {
            let fixture = format!("metrics/structs.{isa}.{level}.debug.elf");
            let binary = Binary::open(&common::fixtures_dir().join(&fixture))
                .unwrap_or_else(|error| panic!("{fixture}: {error}"));
            let function = binary.find("rect_area").expect("rect_area");
            let types = vlk::loader::dwarf::function_types(binary.image(), function.addr)
                .expect("debug types");
            let unit = vlk::loader::dwarf::unit_types(binary.image(), &types);
            for (name, offset) in [("min.x", 0), ("min.y", 4), ("max.x", 8), ("max.y", 12)] {
                let member = unit
                    .members
                    .iter()
                    .find(|member| member.structure == "rect" && member.name == name)
                    .unwrap_or_else(|| panic!("{fixture}: rect.{name}"));
                assert_eq!(member.offset, offset, "{fixture}: {name}");
                assert_eq!(member.width, 4, "{fixture}: {name}");
                assert_eq!(member.ty.integer(), Some((32, true)), "{fixture}: {name}");
            }
            let count = unit
                .members
                .iter()
                .find(|member| member.structure == "record" && member.name == "count")
                .expect("record.count");
            assert_eq!(count.offset, 16, "{fixture}");
            assert_eq!(count.width, 2, "{fixture}");
            assert_eq!(count.ty.integer(), Some((16, true)), "{fixture}");
            let word = unit
                .members
                .iter()
                .find(|member| member.structure == "word")
                .expect("word member");
            assert_eq!(word.name, "u", "{fixture}");
            assert_eq!(word.width, 4, "{fixture}");
            assert_eq!(word.ty.integer(), Some((32, false)), "{fixture}");
            assert!(
                unit.members
                    .iter()
                    .all(|member| member.structure != "flags"),
                "{fixture}"
            );
        }
    }
}

#[test]
fn nested_debug_types_leave_later_members_with_their_parent() {
    for isa in ["a64", "x64"] {
        let fixture = format!("member_types_{isa}.elf");
        let binary = Binary::open(&common::fixtures_dir().join(&fixture))
            .unwrap_or_else(|error| panic!("{fixture}: {error}"));
        let function = binary.find("read_outer").expect("read_outer");
        let types =
            vlk::loader::dwarf::function_types(binary.image(), function.addr).expect("debug types");
        let unit = vlk::loader::dwarf::unit_types(binary.image(), &types);
        let member = |structure: &str, name: &str| {
            unit.members
                .iter()
                .find(|member| member.structure == structure && member.name == name)
                .unwrap_or_else(|| panic!("{fixture}: {structure}.{name}"))
        };
        let head = member("outer", "first.head");
        assert_eq!(head.offset, 0, "{fixture}");
        assert_eq!(head.width, 4, "{fixture}");
        assert_eq!(head.ty.integer(), Some((32, false)), "{fixture}");
        let next = member("outer", "next");
        assert_eq!(next.offset, 8, "{fixture}");
        assert_eq!(next.width, 8, "{fixture}");
        let vlk::types::CType::Pointer(target) = &next.ty else {
            panic!("{fixture}: next is not a pointer: {:?}", next.ty);
        };
        assert_eq!(target.integer(), Some((32, true)), "{fixture}");
        let count = member("outer", "count");
        assert_eq!(count.offset, 16, "{fixture}");
        assert_eq!(count.width, 2, "{fixture}");
        assert_eq!(count.ty.integer(), Some((16, true)), "{fixture}");
        assert_eq!(member("inner", "head").width, 4, "{fixture}");
        assert!(
            unit.members
                .iter()
                .filter(|member| member.structure == "inner")
                .all(|member| member.name == "head"),
            "{fixture}"
        );
    }
}

#[test]
fn file_metadata_does_not_occupy_virtual_memory() {
    for (fixture, metadata) in [("go_probe", ".shstrtab"), ("rust_probe", ".debug_info")] {
        let binary = Binary::open(&common::fixtures_dir().join(fixture))
            .unwrap_or_else(|error| panic!("{error}"));
        let image = binary.image();
        let section = image
            .sections
            .iter()
            .find(|section| section.name == metadata)
            .expect("file metadata");
        assert_eq!(section.vaddr, 0, "{fixture}");
        assert!(section.size > 0, "{fixture}");
        assert!(!section.loaded, "{fixture}");
        assert!(image.section_data(metadata).is_some(), "{fixture}");
        assert!(image.section_at(0).is_none(), "{fixture}");
        assert!(image.read_vaddr(0, 1).is_none(), "{fixture}");
        assert!(
            vlk::render::data_ranges(image)
                .iter()
                .all(|(start, _)| *start != 0),
            "{fixture}"
        );
    }
}

#[test]
fn relocated_objects_keep_their_loaded_sections_at_zero() {
    for fixture in ["l4_memory_a64.o", "l4_memory_x64.o", "pe64.obj"] {
        let binary = Binary::open(&common::fixtures_dir().join(fixture))
            .unwrap_or_else(|error| panic!("{error}"));
        let image = binary.image();
        let text = image.section_at(0).expect("code mapped at zero");
        assert_eq!(text.name, ".text", "{fixture}");
        assert!(text.loaded, "{fixture}");
        assert!(image.read_vaddr(0, 1).is_some(), "{fixture}");
        let data_section = image
            .sections
            .iter()
            .find(|section| section.name == ".data" && section.size > 0)
            .expect("loaded data");
        assert!(data_section.loaded, "{fixture}");
        assert!(vlk::render::data_ranges(image).contains(&(data_section.vaddr, data_section.size)));
    }
}

/// Dynamic relocations name symbols by their place in the dynamic symbol
/// table, which the full table, with static functions in it, numbers apart.
#[test]
fn dynamic_relocations_fill_the_symbols_they_name() {
    let binary = Binary::open(&common::fixtures_dir().join("shared_pointers_x64.so"))
        .unwrap_or_else(|error| panic!("{error}"));
    let image = binary.image();
    let address = |name: &str| {
        image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .map(|function| function.addr)
            .or_else(|| {
                image
                    .data_symbols
                    .iter()
                    .find(|(_, symbol)| *symbol == name)
                    .map(|(addr, _)| *addr)
            })
            .unwrap_or_else(|| panic!("no symbol {name}"))
    };
    let word = |addr: u64| {
        u64::from_le_bytes(
            image
                .read_vaddr(addr, 8)
                .expect("readable")
                .try_into()
                .expect("8 bytes"),
        )
    };
    let (target, pointer) = (address("target"), address("table_ptr"));
    assert_eq!(word(pointer), target, "table_ptr holds target");
    let got = image
        .sections
        .iter()
        .find(|section| section.name == ".got")
        .expect("a .got");
    assert!(
        (got.vaddr..got.vaddr + got.size)
            .step_by(8)
            .any(|slot| word(slot) == pointer),
        "a .got slot holds table_ptr"
    );
}

fn place_section(bytes: &mut [u8], name: &[u8], addr: u64) {
    let read = |bytes: &[u8], at: usize, size: usize| {
        bytes[at..at + size]
            .iter()
            .rev()
            .fold(0u64, |value, byte| value << 8 | u64::from(*byte))
    };
    let headers = read(bytes, 0x28, 8) as usize;
    let entry = read(bytes, 0x3a, 2) as usize;
    let count = read(bytes, 0x3c, 2) as usize;
    let names = read(bytes, 0x3e, 2) as usize;
    let strings = read(bytes, headers + names * entry + 0x18, 8) as usize;
    for index in 0..count {
        let header = headers + index * entry;
        let start = strings + read(bytes, header, 4) as usize;
        if bytes[start..].starts_with(name) && bytes[start + name.len()] == 0 {
            bytes[header + 0x10..header + 0x18].copy_from_slice(&addr.to_le_bytes());
        }
    }
}

#[test]
fn a_section_past_the_address_space_is_left_out() {
    for fixture in ["cpp_virtual_x64.elf", "l5_switch.elf", "cold_gcc"] {
        let mut bytes = std::fs::read(common::fixtures_dir().join(fixture)).expect("a fixture");
        place_section(&mut bytes, b".text", 0xffff_ffff_ffff_fff0);
        let directory = common::scratch("placed");
        let path = directory.join(fixture);
        std::fs::write(&path, &bytes).expect("a scratch file");
        let mut binary = Binary::open(&path).unwrap_or_else(|error| panic!("{fixture}: {error}"));
        let sections = &binary.image().sections;
        assert!(sections.iter().all(|section| section.name != ".text"));
        assert!(sections.iter().any(|section| section.loaded), "{fixture}");
        let addrs: Vec<u64> = binary.image().functions.keys().copied().collect();
        for addr in addrs {
            let _ = binary.decompile(addr, None);
        }
    }
}

const MACHO_BASE: u64 = 0x1_0000_0000;
const MACHO_TEXT: u64 = 0x1000;
const MACHO_F: u64 = 0;
const MACHO_LOOP: u64 = 0x28;
const MACHO_LARGE: u64 = 0x30;
/// Past the 16 KB a size estimate between two unnamed starts may take.
const MACHO_LARGE_SIZE: u64 = 0x4008;
const MACHO_CALLER: u64 = MACHO_LARGE + MACHO_LARGE_SIZE;
const MACHO_STUBS: u64 = MACHO_CALLER + 0x24;
const MACHO_GOT: u64 = MACHO_STUBS + 0xc;

/// A linked arm64 Mach-O executable: `_f` calls `memset_pattern16` through
/// its stub, `_loop` is `b .`, `_large` is larger than 16 KB and returns 1
/// from its end, and `_caller` keeps its result in its frame.
fn macho_executable(import: &str) -> Vec<u8> {
    let at = |offset: u64| MACHO_BASE + MACHO_TEXT + offset;
    let bl = |from: u64, to: u64| {
        0x9400_0000 | ((at(to).wrapping_sub(at(from)) >> 2) as u32 & 0x03ff_ffff)
    };
    let mut code: Vec<u32> = vec![
        0xa9bf_7bfd, // stp x29, x30, [sp, #-0x10]!
        0x9100_03fd, // mov x29, sp
        0xd100_83ff, // sub sp, sp, #0x20
        0x9100_03e0, // mov x0, sp
        0xd280_0001, // mov x1, #0
        0xd280_0402, // mov x2, #0x20
        bl(MACHO_F + 0x18, MACHO_STUBS),
        0x9100_83ff, // add sp, sp, #0x20
        0xa8c1_7bfd, // ldp x29, x30, [sp], #0x10
        0xd65f_03c0, // ret
        0x1400_0000, // b .
        0xd503_201f, // nop
    ];
    code.push(0x1400_0000 | ((MACHO_LARGE_SIZE - 8) >> 2) as u32);
    code.resize(
        ((MACHO_LARGE + MACHO_LARGE_SIZE - 8) / 4) as usize,
        0xd503_201f,
    );
    code.extend([0x5280_0020, 0xd65f_03c0]); // mov w0, #1; ret
    code.extend([
        0xd100_83ff, // sub sp, sp, #0x20
        0xa901_7bfd, // stp x29, x30, [sp, #0x10]
        0x9100_43fd, // add x29, sp, #0x10
        bl(MACHO_CALLER + 0xc, MACHO_LARGE),
        0xb900_0fe0, // str w0, [sp, #0xc]
        0xb940_0fe0, // ldr w0, [sp, #0xc]
        0xa941_7bfd, // ldp x29, x30, [sp, #0x10]
        0x9100_83ff, // add sp, sp, #0x20
        0xd65f_03c0, // ret
    ]);
    let pages = ((at(MACHO_GOT) >> 12) - (at(MACHO_STUBS) >> 12)) as u32;
    code.extend([
        0x9000_0010 | (pages & 3) << 29 | (pages >> 2) << 5, // adrp x16, got
        0xf940_0210 | ((at(MACHO_GOT) & 0xfff) as u32 / 8) << 10, // ldr x16, [x16, got]
        0xd61f_0200,                                         // br x16
        0,
        0,
    ]);
    assert_eq!(code.len() as u64 * 4, MACHO_GOT + 8);

    let symbols: [(&str, u8, u8, u64); 5] = [
        (import, 0x01, 0, 0),
        ("_f", 0x0f, 1, at(MACHO_F)),
        ("_loop", 0x0f, 1, at(MACHO_LOOP)),
        ("_large", 0x0f, 1, at(MACHO_LARGE)),
        ("_caller", 0x0f, 1, at(MACHO_CALLER)),
    ];
    let symoff = MACHO_TEXT + MACHO_GOT + 8;
    let indirect = symoff + 16 * symbols.len() as u64;
    let stroff = indirect + 8;
    let mut strings = vec![0u8];
    let mut table = Vec::new();
    for (name, kind, section, value) in symbols {
        table.extend((strings.len() as u32).to_le_bytes());
        table.extend([kind, section]);
        table.extend(0u16.to_le_bytes());
        table.extend(value.to_le_bytes());
        strings.extend(name.as_bytes());
        strings.push(0);
    }

    let mut bytes = Vec::new();
    let words = |bytes: &mut Vec<u8>, values: &[u32]| {
        for value in values {
            bytes.extend(value.to_le_bytes());
        }
    };
    let name = |bytes: &mut Vec<u8>, text: &str| {
        let mut field = [0u8; 16];
        field[..text.len()].copy_from_slice(text.as_bytes());
        bytes.extend(field);
    };
    let segment = 72 + 3 * 80;
    // mach_header_64: arm64, MH_EXECUTE, three load commands.
    words(
        &mut bytes,
        &[0xfeed_facf, 0x0100_000c, 0, 2, 3, segment + 24 + 80, 0, 0],
    );
    // LC_SEGMENT_64 __TEXT over the whole file.
    words(&mut bytes, &[0x19, segment]);
    name(&mut bytes, "__TEXT");
    for value in [
        MACHO_BASE,
        stroff + strings.len() as u64,
        0,
        stroff + strings.len() as u64,
    ] {
        bytes.extend(value.to_le_bytes());
    }
    words(&mut bytes, &[5, 5, 3, 0]);
    // section_64: the code, the stubs (S_SYMBOL_STUBS, 12 bytes each, from
    // indirect entry 0) and the slots (S_NON_LAZY_SYMBOL_POINTERS, from 1).
    for (section, start, size, flags, first, stub) in [
        ("__text", 0, MACHO_STUBS, 0x8000_0400, 0, 0),
        ("__stubs", MACHO_STUBS, 0xc, 0x8000_0408, 0, 0xc),
        ("__got", MACHO_GOT, 8, 0x6, 1, 0),
    ] {
        name(&mut bytes, section);
        name(&mut bytes, "__TEXT");
        bytes.extend(at(start).to_le_bytes());
        bytes.extend(size.to_le_bytes());
        words(
            &mut bytes,
            &[(MACHO_TEXT + start) as u32, 2, 0, 0, flags, first, stub, 0],
        );
    }
    // LC_SYMTAB
    words(
        &mut bytes,
        &[
            2,
            24,
            symoff as u32,
            symbols.len() as u32,
            stroff as u32,
            strings.len() as u32,
        ],
    );
    // LC_DYSYMTAB: only the two indirect symbol entries.
    let mut dysymtab = [0u32; 20];
    dysymtab[..2].copy_from_slice(&[0xb, 80]);
    dysymtab[14..16].copy_from_slice(&[indirect as u32, 2]);
    words(&mut bytes, &dysymtab);
    bytes.resize(MACHO_TEXT as usize, 0);
    words(&mut bytes, &code);
    bytes.extend(table);
    words(&mut bytes, &[0, 0]);
    bytes.extend(strings);
    bytes
}

fn open_macho(test: &str) -> Binary {
    let directory = common::scratch(&format!("macho-{test}"));
    let path = directory.join("program");
    std::fs::write(&path, macho_executable("_memset_pattern16")).expect("a scratch file");
    Binary::open(&path).unwrap_or_else(|error| panic!("{error}"))
}

fn decompiled(binary: &mut Binary, name: &str) -> String {
    let addr = binary.find(name).expect("a function").addr;
    binary
        .decompile(addr, None)
        .unwrap_or_else(|error| panic!("{error}"))
}

fn compiles(code: &str) -> bool {
    let output = common::compiler::run(
        std::process::Command::new("clang").args([
            "-std=gnu11",
            "-fsyntax-only",
            "-Werror=implicit-function-declaration",
            "-w",
            "-x",
            "c",
            "-",
        ]),
        Some(code),
    );
    if !output.status.success() {
        eprintln!("{code}\n{}", String::from_utf8_lossy(&output.stderr));
    }
    output.status.success()
}

/// Mach-O names its stubs and slots by the indirect symbol table, so a call
/// to an import that returns nothing is a statement.
#[test]
fn macho_thread_variables_are_loaded() {
    let mut binary = common::fixture("rust_demo_arm64");
    let code = binary.decompile(0x100021ed4, None).unwrap();
    assert!(
        code.contains("return _tlv_bootstrap(&_tlv_bootstrap_100048c80);"),
        "{code}"
    );
}

#[test]
fn macho_stubs_name_their_imports() {
    let mut binary = open_macho("stubs");
    let image = binary.image();
    let stub = MACHO_BASE + MACHO_TEXT + MACHO_STUBS;
    let got = MACHO_BASE + MACHO_TEXT + MACHO_GOT;
    assert_eq!(
        image.functions[&stub].name.as_deref(),
        Some("_memset_pattern16")
    );
    assert_eq!(
        image.imports.get(&got).map(String::as_str),
        Some("_memset_pattern16")
    );
    let code = decompiled(&mut binary, "_f");
    assert!(code.contains("void f("), "{code}");
    assert!(code.contains("    memset_pattern16(local_"), "{code}");
    assert!(!code.contains("= memset_pattern16"), "{code}");
    assert!(!code.contains("return memset_pattern16"), "{code}");
    assert!(compiles(&code));
}

#[test]
fn c_symbol_prefixes_depend_on_the_binary_format() {
    let path = common::fixtures_dir().join("arm64_macho.o");
    let mut program = vlk::program::Program::new(vlk::lift::load(&path).unwrap());
    let address = program
        .image()
        .functions
        .values()
        .find(|f| f.name.as_deref() == Some("_sum3"))
        .unwrap()
        .addr;
    program
        .image_mut()
        .imports
        .insert(0x10000, "_memcpy".to_owned());
    program
        .image_mut()
        .data_symbols
        .insert(0x20000, "_object".to_owned());
    for (format, prefix) in [
        (vlk::target::Format::MachO, ""),
        (vlk::target::Format::Elf, "_"),
        (vlk::target::Format::Pe, "_"),
    ] {
        program.image_mut().format = format;
        let symbols = vlk::render::callee_names(&program);
        assert_eq!(symbols.functions[&address], format!("{prefix}sum3"));
        assert_eq!(symbols.import_slots[&0x10000], format!("{prefix}memcpy"));
        assert_eq!(symbols.data[&0x20000], format!("{prefix}object"));
    }
}

#[test]
fn macho_library_calls_compile_with_c_headers() {
    let dir = common::scratch("macho-c-names");
    let executable = dir.join("calls");
    for call in ["memcpy", "memset"] {
        std::fs::write(&executable, macho_executable(&format!("_{call}"))).unwrap();
        let mut binary = Binary::open(&executable).unwrap();
        let name = "f";
        let address = binary.find(name).unwrap().addr;
        assert_eq!(binary.find(&format!("_{name}")).unwrap().addr, address);
        assert_eq!(
            binary.image().functions[&address].name.as_deref(),
            Some(format!("_{name}").as_str())
        );
        let code = decompiled(&mut binary, name);
        assert!(code.contains(&format!("{call}(")), "{code}");
        assert!(!code.contains(&format!("_{call}(")), "{code}");
        common::compiler::compiles(
            "macho-library-calls",
            &format!("#include <stdint.h>\n#include <string.h>\n{code}"),
        );
    }
}

#[test]
fn void_stub_clobbered_register_is_undefined() {
    let mut bytes = macho_executable("_memset_pattern16");
    let at = |offset: u64| (MACHO_TEXT + MACHO_F + offset) as usize;
    // The frame pointer is not set, so the call moves up and leaves room behind it.
    bytes.copy_within(at(0x8)..at(0x1c), at(0x4));
    bytes[at(0x14)] += 1;
    // str x0, [x19]
    bytes[at(0x18)..at(0x1c)].copy_from_slice(&0xf900_0260u32.to_le_bytes());
    let directory = common::scratch("macho-void-read");
    let path = directory.join("program");
    std::fs::write(&path, bytes).expect("a scratch file");
    let mut binary = Binary::open(&path).expect("a Mach-O executable");
    let code = decompiled(&mut binary, "_f");
    assert!(code.contains("0 /* undefined */"), "{code}");
    assert!(!code.contains("also returned by the call"), "{code}");
    assert!(!code.contains("= x0;"), "{code}");
    assert!(compiles(&code));
}

#[test]
fn a_linked_branch_to_itself_loops() {
    let code = decompiled(&mut open_macho("loop"), "_loop");
    assert!(code.contains("for (;;) {"), "{code}");
    assert!(!code.contains("sub_<dynamic>"), "{code}");
    assert!(compiles(&code));
}

/// A function larger than 16 KB between two symbols is lifted whole, so
/// its callers see it return and settle their own frames.
#[test]
fn a_large_function_between_symbols_returns() {
    let mut binary = open_macho("large");
    let large = binary.find("_large").expect("a function");
    assert_eq!(large.size, Some(MACHO_LARGE_SIZE));
    let code = decompiled(&mut binary, "_large");
    assert!(code.contains("return 1;"), "{code}");
    let code = decompiled(&mut binary, "_caller");
    let statements: String = code
        .lines()
        .map(|line| line.split("/*").next().unwrap_or(line))
        .collect();
    assert!(
        !statements
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .any(|word| word == "sp"),
        "{code}"
    );
    assert!(code.contains("large()"), "{code}");
    assert!(compiles(&code));
}

/// The linker for 64-bit PowerPC gives its stubs symbols of their own.
#[test]
fn a_stub_with_a_symbol_is_named_after_its_import() {
    let object = common::compiler::assembled_file(
        "named-stub-object",
        "powerpc64le-linux-gnu",
        ".abiversion 2\n.globl run\n.type run,@function\nrun:\n\
         .Lentry: addis 2, 12, .TOC.-.Lentry@ha\naddi 2, 2, .TOC.-.Lentry@l\n\
         .localentry run, .-run\nmflr 0\nstd 0, 16(1)\nstdu 1, -32(1)\n\
         bl outside\nnop\naddi 1, 1, 32\nld 0, 16(1)\nmtlr 0\nblr\n.size run, .-run\n",
    );
    let path = common::compiler::link("named-stub", &["-shared"], &[&object]);
    let binary = Binary::open(&path).unwrap();
    let stub = binary
        .image()
        .functions
        .values()
        .find(|function| function.is_import_stub())
        .unwrap();
    assert_eq!(stub.name.as_deref(), Some("outside"));
    assert_eq!(stub.aliases, ["__plt_outside"]);
}

/// The program writes nothing to its constants that hold addresses or to the
/// global offset table, whether or not the program headers ask for protection;
/// they add what only they tell.
#[test]
fn constants_that_hold_addresses_are_read_only_in_every_linked_file() {
    let object = common::compiler::assembled_file(
        "relocated-object",
        "x86_64-linux-gnu",
        ".globl run\n.type run,@function\nrun: jmp *table+8(%rip)\n.size run, .-run\n\
         .globl read\nread: movq outside@GOTPCREL(%rip), %rax\nret\n\
         .type first,@function\nfirst: movl $1, %eax\nret\n.size first, .-first\n\
         .type second,@function\nsecond: movl $2, %eax\nret\n.size second, .-second\n\
         .section .data.rel.ro,\"aw\"\ntable: .quad first, second\n\
         .section .init_array,\"aw\"\n.quad first\n.data\n.quad 1\n",
    );
    for (flag, protected) in [("relro", true), ("norelro", false)] {
        let path = common::compiler::link(
            &format!("relocated-{flag}"),
            &["-shared", "-z", flag],
            &[&object],
        );
        let mut binary = Binary::open(&path).unwrap();
        for (name, read_only) in [
            (".data.rel.ro", true),
            (".got", true),
            (".init_array", protected),
            (".data", false),
        ] {
            let mut sections = binary.image().sections.iter();
            let section = sections.find(|section| section.name == name).unwrap();
            assert_eq!(section.read_only, read_only, "{flag} {name}");
        }
        let address = binary.find("run").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(
            code.contains("return (uint32_t)second();"),
            "{flag}: {code}"
        );
    }
}

#[test]
fn constant_sections_leave_out_data_the_loader_writes() {
    let names = |fixture: &str| {
        let binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let image = binary.image();
        let names: Vec<String> = image
            .constant_sections
            .iter()
            .map(|region| {
                let section = image.section_at(region.start).unwrap();
                assert!(!section.executable && section.read_only, "{fixture}");
                assert!(region.end <= section.vaddr + section.file_size, "{fixture}");
                section.name.clone()
            })
            .collect();
        names
    };
    let elf = names("calls_a64.elf");
    assert!(elf.iter().any(|name| name == ".rodata"), "{elf:?}");
    assert!(!elf.iter().any(|name| name == ".data.rel.ro"), "{elf:?}");
    let pe = names("com_x86_64.dll");
    assert!(pe.iter().any(|name| name == ".rdata"), "{pe:?}");
    // Only `__TEXT`, below 0x4000, and not `__DATA_CONST`, whose `__got`
    // and `__const` the dynamic loader binds and rebases.
    let binary =
        Binary::open(&common::root().join("tests/metadata/chained/arm64.classic.dylib")).unwrap();
    let regions = &binary.image().constant_sections;
    assert!(
        regions.iter().any(|region| region.start == 0xf58),
        "{regions:?}"
    );
    assert!(
        regions.iter().all(|region| region.end <= 0x4000),
        "{regions:?}"
    );
    assert!(names("alt.o").is_empty());
}

/// A Mach-O object leaves calls, string addresses, table loads and imported
/// data to relocations, and names its debug sections after its own scheme.
#[test]
fn macho_objects_apply_their_relocations_and_read_their_debug_types() {
    for fixture in [
        "apple_object_references_arm64.o",
        "apple_object_references_x86_64.o",
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let mut code = |name: &str| {
            let function = binary.find(name).unwrap();
            binary.decompile(function.addr, None).unwrap()
        };
        let counter = code("counter_plus");
        assert!(
            ["shared_counter + delta", "delta + shared_counter"]
                .iter()
                .any(|sum| counter.contains(sum)),
            "{fixture}: {counter}"
        );
        let greet = code("greet");
        assert!(
            greet.contains("printf(\"hello %s\\n\", who);"),
            "{fixture}: {greet}"
        );
        assert!(greet.contains("return strlen(who);"), "{fixture}: {greet}");
        let name_of = code("name_of");
        assert!(name_of.contains("names"), "{fixture}: {name_of}");
        let narrow = code("narrow_sum");
        assert!(
            narrow.contains("int narrow_sum(signed char a, unsigned short b)"),
            "{fixture}: {narrow}"
        );
    }
}

/// An ELF object's read-only data that no relocation writes holds its
/// final bytes, as the constants a compiler pools there; the relocations of
/// its debug information write none of them. Skipped without a compiler for
/// the target.
#[test]
fn object_constants_that_no_relocation_writes_are_read() {
    let text = "double scaled(double x) { return x * 3.3; }\n";
    for (target, debug) in [
        ("x86_64-unknown-linux-gnu", "-g0"),
        ("x86_64-unknown-linux-gnu", "-g"),
        ("riscv64-unknown-linux-gnu", "-g0"),
        ("riscv64-unknown-linux-gnu", "-g"),
    ] {
        let Some(mut binary) = common::compiler::object(
            "object-constants-no",
            &[&format!("--target={target}"), debug, "-O2"],
            text,
        ) else {
            continue;
        };
        let address = binary.find("scaled").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("3.3e0"), "{target} {debug}: {code}");
    }
}

/// A conditional jump of an x86 object to a function of another file is a call whose
/// result is returned. Skipped for a target the compiler does not have.
#[test]
fn a_conditional_jump_out_of_an_object_is_a_call() {
    let text = "long outside(long); long out(long v) { return v ? outside(v) : 0; }\n\
         __attribute__((noinline)) long inside(long v) { return outside(v) * 3; }\n\
         long in(long v) { return v ? inside(v) : 0; }\n";
    for target in [
        "x86_64-linux-gnu",
        "x86_64-apple-macos",
        "x86_64-pc-windows-msvc",
    ] {
        let Some(mut binary) = common::compiler::object(
            "conditional-jump-out",
            &[&format!("--target={target}"), "-O2", "-ffunction-sections"],
            text,
        ) else {
            continue;
        };
        let prefix = if target.contains("apple") { "_" } else { "" };
        for (name, callee) in [("out", "outside("), ("in", "inside(")] {
            let address = binary.find(&format!("{prefix}{name}")).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let body = &code[code.find("vlk pseudo-C").unwrap()..];
            assert!(body.contains(callee), "{target}: {code}");
        }
    }
}

/// The linker fills in where a branch to another section goes: to a function, to a label
/// after its start, or to a function of another module.
#[test]
fn a_conditional_branch_to_another_section_goes_where_its_relocation_says() {
    // The branch on a first argument of zero, how a function returns a number, and what
    // comes first in the file.
    let cases = [
        ("aarch64-linux-gnu", "cbz w0, {}", "mov w0, #{}; ret", ""),
        (
            "aarch64-linux-gnu",
            "tbz w0, #3, {}",
            "mov w0, #{}; ret",
            "",
        ),
        (
            "aarch64_be-linux-gnu",
            "cmp w0, #0; b.eq {}",
            "mov w0, #{}; ret",
            "",
        ),
        (
            "armv7-linux-gnueabi",
            "cmp r0, #0; beq {}",
            "mov r0, #{}; bx lr",
            ".syntax unified; .arm",
        ),
        (
            "armv7-linux-gnueabi",
            "cmp r0, #0; beq.w {}",
            "movs r0, #{}; bx lr",
            ".syntax unified; .thumb",
        ),
        (
            "riscv64-linux-gnu",
            "beqz a0, {}",
            "li a0, {}; ret",
            ".option norelax; .option norvc",
        ),
        (
            "riscv32-linux-gnu",
            "beqz a0, {}",
            "li a0, {}; ret",
            ".option norelax; .option norvc",
        ),
        (
            "powerpc-linux-gnu",
            "cmpwi 3, 0; beq {}",
            "li 3, {}; blr",
            "",
        ),
        (
            "powerpc64le-linux-gnu",
            "cmpwi 3, 0; beq {}",
            "li 3, {}; blr",
            "",
        ),
        (
            "mips-linux-gnu",
            "beqz $4, {}; nop",
            "li $2, {}; jr $31; nop",
            ".set noreorder",
        ),
        (
            "mipsel-linux-gnu",
            "beqzl $4, {}; nop",
            "li $2, {}; jr $31; nop",
            ".set noreorder; .set mips2",
        ),
        (
            "mips64-linux-gnuabi64",
            "beqz $4, {}; nop",
            "li $2, {}; jr $31; nop",
            ".set noreorder",
        ),
        (
            "mipsisa32r6-linux-gnu",
            "beqzc $4, {}; nop",
            "li $2, {}; jr $31; nop",
            ".set noreorder",
        ),
        (
            "x86_64-linux-gnu",
            "test %edi, %edi; je {}",
            "mov ${}, %eax; ret",
            "",
        ),
    ];
    for (target, branch, returned, first) in cases {
        let kind = if target.starts_with("arm") { "%" } else { "@" };
        let thumb = if first.contains(".thumb") {
            ".thumb_func"
        } else {
            ""
        };
        let function = |name: &str, body: &str| {
            format!(
                ".section .text.{name},\"ax\",{kind}progbits\n.globl {name}\n\
                 .type {name},{kind}function\n{thumb}\n{name}:\n{body}\n"
            )
        };
        let returned = |value: &str| returned.replace("{}", value);
        let branching = |name: &str, goal: &str| {
            let body = format!("{}\n{}", branch.replace("{}", goal), returned("1"));
            function(name, &body)
        };
        let text = [
            format!("{first}\n"),
            branching("near", "two"),
            branching("within", ".Llabel"),
            branching("far", "outside"),
            function(
                "two",
                &format!("{}\n.Llabel:\n{}", returned("2"), returned("3")),
            ),
        ]
        .concat()
        .replace("; ", "\n");
        let mut binary = common::compiler::assembled("branch-to-section", target, &text);
        for (name, goal) in [
            ("near", "two("),
            ("within", "return 3;"),
            ("far", "outside("),
        ] {
            let code = common::printed(&mut binary, name);
            let body = &code[code.find("vlk pseudo-C").unwrap()..];
            assert!(body.contains(goal), "{target} {branch} {name}: {code}");
            assert!(
                body.contains("return 1;"),
                "{target} {branch} {name}: {code}"
            );
        }
    }
}

/// The code of a shared library starts low, yet a function's address takes a whole
/// pointer once the library is loaded. Skipped for a target the compiler does not have.
#[test]
fn a_function_address_in_a_shared_library_is_held_whole() {
    let scratch = common::scratch("low-functions");
    let source = scratch.join("low.c");
    std::fs::write(
        &source,
        "typedef int (*call)(int); int take(int); int hand(call);\n\
         #define FUNCTION __attribute__((noinline, visibility(\"hidden\"))) int\n\
         FUNCTION one(int x) { return take(x) + 1; }\n\
         FUNCTION two(int x) { return take(x) + 2; }\n\
         int pick(int c) { call f = c ? one : two; take(3); hand(f); return hand(f); }\n\
         call back(int c) { take(4); return c ? one : two; }\n\
         call only(void) { return one; }\n",
    )
    .unwrap();
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let library = scratch.join(format!("{target}.so"));
        let compiled = std::process::Command::new("clang")
            .arg(format!("--target={target}"))
            .args(["-O2", "-fPIC", "-shared", "-nostdlib", "-fuse-ld=lld"])
            .args(["-Wl,--image-base=0", "-Wl,-z,max-page-size=4096"])
            .arg(&source)
            .arg("-o")
            .arg(&library)
            .output()
            .is_ok_and(|output| output.status.success());
        if !compiled {
            vlk_base::skip_test(format!("low functions: no compiler for {target}"));
            continue;
        }
        let mut binary = Binary::open(&library).unwrap();
        for name in ["pick", "back", "only"] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains("(uintptr_t)one"), "{target}: {code}");
            for narrow in [
                "int8_t v",
                "int16_t v",
                "int32_t v",
                "int32_t back",
                "int32_t only",
            ] {
                assert!(!code.contains(narrow), "{target}: {code}");
            }
        }
    }
}

/// The code of an object starts low, where numbers are the addresses of functions
/// too: one stays a number, while a function whose address is taken keeps its name,
/// with a relocation or, in the same section, without. Skipped for a target the
/// compiler does not have.
#[test]
fn numbers_in_an_object_are_not_named_after_the_functions_at_them() {
    let text = "int take(int); int hand(int (*)(int));\n\
         #define AT_256 __attribute__((aligned(256), noinline))\n\
         AT_256 int first(int x) { return take(x) + 1; }\n\
         AT_256 int shown(int x) { return take(x) + 2; }\n\
         AT_256 static int hidden(int x) { return take(x) + 3; }\n\
         #define AT_8192(name) __attribute__((aligned(8192), noinline)) int name(int x) { return take(x) + 4; }\n\
         AT_8192(a) AT_8192(b) AT_8192(c) AT_8192(d) AT_8192(e) AT_8192(f) AT_8192(g) AT_8192(h)\n\
         AT_256 int far(int x) { return take(x) + 5; }\n\
         int number(void) { return take(256); }\n\
         int built(void) { return take(65792); }\n\
         int large(void) { return take(65536); }\n\
         int named(void) { return hand(shown); }\n\
         int local(int x) { return hand(hidden) + hidden(x); }\n";
    for target in [
        "x86_64-linux-gnu",
        "i386-linux-gnu",
        "aarch64-linux-gnu",
        "arm64-apple-macos",
        "armv7-linux-gnueabihf",
        "thumbv7m-none-eabi",
        "riscv64-linux-gnu",
        "mipsel-linux-gnu",
        "powerpc-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        for (level, pic) in [("-O0", "-fno-pic"), ("-O2", "-fno-pic"), ("-O2", "-fPIC")] {
            if pic == "-fPIC" && target.contains("windows") {
                continue;
            }

            let Some(mut binary) = common::compiler::object(
                "numbers-object-not",
                &[&format!("--target={target}"), level, pic],
                text,
            ) else {
                continue;
            };
            let prefix = if target.contains("apple") { "_" } else { "" };
            for (name, text) in [
                ("number", "take(0x100"),
                ("large", "take(0x10000"),
                ("built", "take(0x10100"),
                ("local", "hand(hidden"),
            ] {
                let address = binary.find(&format!("{prefix}{name}")).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
                assert!(code.contains(text), "{target} {level} {pic}: {code}");
            }
            let address = binary.find(&format!("{prefix}named")).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(
                code.contains("hand(") && code.contains("shown"),
                "{target} {level} {pic}: {code}"
            );
        }
    }
}

/// The address of a datum, of a part of one and of a label takes a whole pointer in a
/// shared library and in an object, with symbols or without, while a number that equals an
/// address stays a number. Skipped for a target the compiler does not have.
#[test]
fn a_low_address_is_held_whole_and_a_number_at_it_is_not() {
    let scratch = common::root().join("target/low-addresses");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("low.c");
    std::fs::write(
        &source,
        "int use(const void *); int take(int); int put(long); extern int outside;\n\
         #define HIDDEN __attribute__((visibility(\"hidden\")))\n\
         HIDDEN int first = 11, second = 22, table[16] = {5, 6, 7};\n\
         int pick(int c) { const int *p = c ? &first : &second; use(p); return use(p); }\n\
         int part(int c) { const int *p = c ? &table[3] : &table[6]; use(p); return use(p); }\n\
         int turn(int c) { const int *p = &first; while (take(c)) { use(p); p = &second; } return use(p); }\n\
         const void *back(int c) { take(4); return c ? &first : &second; }\n\
         const void *only(void) { return &first; }\n\
         const void *inner(void) { return &table[3]; }\n\
         const void *linked(void) { take(5); return &outside; }\n\
         const void *label(int c) { void *p = c ? &&x : &&y; use(p); goto *p; x: take(1); y: return p; }\n\
         int number(int c) { long v = c ? NUMBER : NUMBER + 4; put(v); return put(v); }\n\
         int plain(void) { return NUMBER; }\n",
    )
    .unwrap();
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "riscv64-linux-gnu",
        "powerpc64le-linux-gnu",
        "mips64-linux-gnuabi64",
    ] {
        for (level, kind) in [("-O0", "so"), ("-O2", "so"), ("-O2", "o")] {
            let file = scratch.join(format!("{target}{level}.{kind}"));
            let compile = |number: u64, more: &[&str]| {
                let mut command = std::process::Command::new("clang");
                command
                    .arg(format!("--target={target}"))
                    .args([level, "-fPIC", &format!("-DNUMBER={number:#x}")])
                    .args(if kind == "so" {
                        &[
                            "-shared",
                            "-nostdlib",
                            "-fuse-ld=lld",
                            "-Wl,--image-base=0",
                            "-Wl,-z,max-page-size=4096",
                        ][..]
                    } else {
                        &["-c"]
                    })
                    .args(more)
                    .arg(&source)
                    .arg("-o")
                    .arg(&file);
                command.output().is_ok_and(|output| output.status.success())
            };
            let datum = || {
                let binary = Binary::open(&file).unwrap();
                let symbols = &binary.program().image().data_symbols;
                // The two may be merged into one datum, whose name stands at the first.
                let second = symbols.iter().find(|(_, name)| *name == "second").unwrap();
                *second.0 - 4
            };
            // The number is the address of the datum, which its own code may move.
            let mut number = 0x3000;
            let mut compiled = compile(number, &[]);
            for _ in 0..4 {
                if !compiled || datum() == number {
                    break;
                }
                number = datum();
                compiled = compile(number, &[]);
            }
            if !compiled {
                vlk_base::skip_test(format!("low addresses: no compiler for {target}"));
                continue;
            }
            assert_eq!(datum(), number, "{target}{level}.{kind}");
            for stripped in [false, true] {
                if stripped && (kind != "so" || !compile(number, &["-s"])) {
                    continue;
                }
                let mut binary = Binary::open(&file).unwrap();
                let mut decompile = |name: &str| {
                    let address = binary.find(name).unwrap().addr;
                    binary.decompile(address, None).unwrap()
                };
                for name in ["pick", "part", "turn"] {
                    let code = decompile(name);
                    for argument in code.split("use(").skip(1) {
                        let variable = argument.split(')').next().unwrap();
                        for narrow in ["int8_t", "int16_t", "int32_t"] {
                            let declared = format!("{narrow} {variable}");
                            assert!(
                                !variable.starts_with('v')
                                    || !code.contains(&format!("{declared} ="))
                                        && !code.contains(&format!("{declared};")),
                                "{target}{level}.{kind}: {code}"
                            );
                        }
                    }
                }
                for name in ["back", "only", "inner", "linked", "label"] {
                    let code = decompile(name);
                    assert!(
                        !code.contains(&format!("int32_t {name}(")),
                        "{target}{level}.{kind}: {code}"
                    );
                }
                for name in ["number", "plain"] {
                    let code = decompile(name);
                    assert!(!code.contains("&first"), "{target}{level}.{kind}: {code}");
                    // Without optimization the code keeps the number as the long it is.
                    assert!(
                        level == "-O0"
                            || !code.contains("int64_t v")
                                && (name == "number" || code.contains("int32_t plain(")),
                        "{target}{level}.{kind}: {code}"
                    );
                }
            }
        }
    }
}

/// The first function of an object is at zero, where a relocation tells its address from
/// a number.
#[test]
fn the_function_at_the_start_of_an_object_is_named_where_its_address_is_taken() {
    let scratch = common::root().join("target/object-start");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("start.c");
    std::fs::write(
        &source,
        "int hand(int (*)(int), int);\n\
         __attribute__((noinline)) int first(int x) { return x * 3; }\n\
         int passed(int x) { return hand(first, x) + 1; }\n\
         int none(int x) { return hand(0, x) + 1; }\n\
         int tested(int x) { return x == 0 ? hand(first, x) : 7; }\n\
         int (*given(void))(int) { return first; }\n",
    )
    .unwrap();
    for target in [
        "x86_64-linux-gnu",
        "i386-linux-gnu",
        "aarch64-linux-gnu",
        "arm64-apple-macos",
        "riscv64-linux-gnu",
        "powerpc64le-linux-gnu",
        "mips64-linux-gnuabi64",
        "x86_64-pc-windows-msvc",
    ] {
        for level in ["-O0", "-O2"] {
            let object = scratch.join(format!("{target}{level}.o"));
            let compiled = std::process::Command::new("clang")
                .arg(format!("--target={target}"))
                .args([level, "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object)
                .output()
                .is_ok_and(|output| output.status.success());
            if !compiled {
                vlk_base::skip_test(format!("object start: no compiler for {target}"));
                continue;
            }
            let mut binary = Binary::open(&object).unwrap();
            let prefix = if target.contains("apple") { "_" } else { "" };
            for (name, text) in [
                ("passed", "hand(first, a0"),
                ("none", "hand(0, a0"),
                ("given", "return (uintptr_t)first;"),
            ] {
                let address = binary.find(&format!("{prefix}{name}")).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
                assert!(code.contains(text), "{target} {level}: {code}");
            }
            let address = binary.find(&format!("{prefix}tested")).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(!code.contains(", first)"), "{target} {level}: {code}");
        }
    }
}
