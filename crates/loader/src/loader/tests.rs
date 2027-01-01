use super::*;
use object::Endianness;
use vlk_base::target::Isa;

#[test]
fn pointer_and_word_decoding() {
    let mut image = Image::from_code(Isa::AArch64, 0x1000, (1..=8).collect());
    assert!(matches!(
        image.read_pointer(0x1000),
        Some(Pointer::Address(0x0807_0605_0403_0201))
    ));
    assert_eq!(image_reads::word(&image, 0x1000, 4), Some(0x0403_0201));
    assert_eq!(image_reads::word(&image, 0x1000, 9), None);
    assert!(image.read_pointer(0x1001).is_none());
    image.byte_order = Some(Endianness::Big);
    assert!(matches!(
        image.read_pointer(0x1000),
        Some(Pointer::Address(0x0102_0304_0506_0708))
    ));
    image.byte_order = None;
    assert!(image.read_pointer(0x1000).is_none());
}

#[test]
fn a_branch_relocation_to_a_thumb_function_targets_its_first_instruction() {
    use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::Arm,
        Endianness::Little,
    );
    // callee: bx lr; caller: bl callee, pop {pc}.
    let text = object.section_id(StandardSection::Text);
    let code = [0x70, 0x47, 0x00, 0xbf, 0xff, 0xf7, 0xfe, 0xff, 0x00, 0xbd];
    object.append_section_data(text, &code, 4);
    // The value of a Thumb function's symbol has its low bit set.
    for (name, value, size) in [("callee", 1, 4), ("caller", 5, 6)] {
        object.add_symbol(Symbol {
            name: name.as_bytes().to_vec(),
            value,
            size,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(text),
            flags: object::SymbolFlags::None,
        });
    }
    let callee = object.symbol_id(b"callee").expect("callee");
    object
        .add_relocation(
            text,
            Relocation {
                offset: 4,
                symbol: callee,
                addend: 0,
                flags: object::RelocationFlags::Elf {
                    r_type: object::elf::R_ARM_THM_PC22,
                },
            },
        )
        .expect("call relocation");
    let path = std::env::temp_dir().join(format!("vlk-thumb-call-{}.o", std::process::id()));
    std::fs::write(&path, object.write().expect("ELF object")).expect("scratch object");
    let image = crate::loader::load_file(&path);
    std::fs::remove_file(&path).expect("remove scratch object");
    let image = image.expect("parsed ELF object");
    let start = |name: &str| {
        image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .map(|function| function.addr)
            .expect(name)
    };
    let (callee, caller) = (start("callee"), start("caller"));
    assert_eq!(callee % 2, 0);
    assert_eq!(image.relocations.get(&caller), Some(&callee));
}

/// A local entry of the table is fixed whatever it holds: the page entry
/// of a small shared object holds the page at zero.
#[test]
fn local_table_entries_that_hold_zero_are_fixed() {
    let mut image = Image::from_code(Isa::Mips32, 0x1000, vec![0; 16]);
    image.sections[0].name = ".got".to_owned();
    image.sections[0].executable = false;
    image.local_table = Some(0x1008..0x100c);
    assert_eq!(image.fixed_table_entry(0x1000), None);
    assert_eq!(image.fixed_table_entry(0x100c), None);
    assert_eq!(image.fixed_table_entry(0x1008), Some(0));
    assert_eq!(
        image
            .fixed_data()
            .into_iter()
            .map(|(start, bytes)| (start, bytes.len()))
            .collect::<Vec<_>>(),
        [(0x1008, 4)]
    );
}

#[test]
fn fixed_data_holds_the_table_entries_fixed_before_the_image_runs() {
    let mut table = vec![0; 4];
    table.extend([
        0x00, 0x40, 0x10, 0x00, 0x00, 0x40, 0x20, 0x00, 0x00, 0x40, 0x30, 0x00,
    ]);
    let mut image = Image::from_code(Isa::Mips32, 0x1000, table);
    image.sections[0].name = ".got".to_owned();
    image.sections[0].executable = false;
    image.imports.insert(0x1008, "imported".to_owned());
    // The zero entry the loader may fill and the import slot are left out.
    let fixed: Vec<(u64, Vec<u8>)> = image
        .fixed_data()
        .into_iter()
        .map(|(start, bytes)| (start, bytes.to_vec()))
        .collect();
    assert_eq!(
        fixed,
        [
            (0x1004, vec![0x00, 0x40, 0x10, 0x00]),
            (0x100c, vec![0x00, 0x40, 0x30, 0x00])
        ]
    );
    assert_eq!(image.fixed_table_entry(0x1004), Some(0x0010_4000));
    assert_eq!(image.fixed_table_entry(0x1000), None);
    // Elsewhere, a section of another name holds no such table.
    image.sections[0].name = ".data".to_owned();
    assert!(image.fixed_data().is_empty());
}

/// Two weak functions, each called, and one that another module may define.
#[test]
fn a_weak_external_of_a_coff_object_is_its_default() {
    use object::write::{Object, Relocation, StandardSection, Symbol, SymbolSection};
    let mut object = Object::new(
        object::BinaryFormat::Coff,
        object::Architecture::X86_64,
        Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    // both: ret; first: ret; used: call both, call first, call gone, ret
    let mut code = [0xcc; 32];
    for at in [16, 21, 26] {
        code[at..at + 5].copy_from_slice(&[0xe8, 0, 0, 0, 0]);
    }
    for at in [0, 8, 31] {
        code[at] = 0xc3;
    }
    object.append_section_data(text, &code, 16);
    let defined = SymbolSection::Section(text);
    let mut symbol = |name: &str, value, weak, section| {
        object.add_symbol(Symbol {
            name: name.as_bytes().to_vec(),
            value,
            size: 0,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak,
            section,
            flags: object::SymbolFlags::None,
        })
    };
    symbol("used", 16, false, defined);
    let called = [
        symbol("both", 0, true, defined),
        symbol("first", 8, true, defined),
        symbol("gone", 0, true, SymbolSection::Undefined),
    ];
    for (offset, symbol) in [17, 22, 27].into_iter().zip(called) {
        let relocation = Relocation {
            offset,
            symbol,
            addend: -4,
            flags: object::RelocationFlags::Coff {
                typ: object::pe::IMAGE_REL_AMD64_REL32,
            },
        };
        object
            .add_relocation(text, relocation)
            .expect("call relocation");
    }
    let typed_external = object.write().expect("COFF object");
    // Other compilers give the default the type of a function, and none to the external.
    let mut typed_default = typed_external.clone();
    let word = |at: usize| u32::from_le_bytes(typed_external[at..at + 4].try_into().unwrap());
    let (table, count) = (word(8) as usize, word(12) as usize);
    for record in (0..count).map(|index| table + 18 * index) {
        if typed_external[record + 16] == 0x69 {
            let default = table + 18 * word(record + 18) as usize;
            typed_default[record + 14] = 0;
            if typed_external[default + 12..default + 14] == [1, 0] {
                typed_default[default + 14] = 0x20;
            }
        }
    }
    for (form, bytes) in [typed_external, typed_default].into_iter().enumerate() {
        let path = std::env::temp_dir().join(format!("vlk-weak-{form}-{}.obj", std::process::id()));
        std::fs::write(&path, bytes).expect("scratch object");
        let image = crate::loader::load_file(&path);
        std::fs::remove_file(&path).expect("remove scratch object");
        let image = image.expect("parsed COFF object");
        let start = |name: &str| {
            image
                .functions
                .values()
                .find(|function| function.name.as_deref() == Some(name))
                .unwrap_or_else(|| panic!("{form}: {name}"))
                .addr
        };
        let base = start("both");
        assert_eq!(start("first"), base + 8);
        assert!(start("gone") >= base + 32);
        for (call, name) in [(16, "both"), (21, "first"), (26, "gone")] {
            assert_eq!(
                image.relocations[&(base + call)],
                start(name),
                "{form}: {name}"
            );
        }
    }
}

#[test]
fn the_addresses_relocations_put_into_code_are_known() {
    use object::write::{Object, Relocation, StandardSection};
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    // mov edi, text; lea rdi, [rip + text]; mov esi, 1; ret
    let code = [
        0xbf, 0, 0, 0, 0, 0x48, 0x8d, 0x3d, 0, 0, 0, 0, 0xbe, 1, 0, 0, 0, 0xc3,
    ];
    object.append_section_data(text, &code, 4);
    let data = object.section_id(StandardSection::ReadOnlyData);
    object.append_section_data(data, b"first\0second\0", 1);
    let symbol = object.section_symbol(data);
    for (offset, addend, r_type) in [
        (1, 6, object::elf::R_X86_64_32),
        (8, -4, object::elf::R_X86_64_PC32),
    ] {
        let flags = object::RelocationFlags::Elf { r_type };
        object
            .add_relocation(
                text,
                Relocation {
                    offset,
                    symbol,
                    addend,
                    flags,
                },
            )
            .expect("relocation");
    }
    let path = std::env::temp_dir().join(format!("vlk-addresses-{}.o", std::process::id()));
    std::fs::write(&path, object.write().expect("ELF object")).expect("scratch object");
    let image = crate::loader::load_file(&path);
    std::fs::remove_file(&path).expect("remove scratch object");
    let image = image.expect("parsed ELF object");
    let section = |name: &str| {
        image
            .sections
            .iter()
            .find(|section| section.name == name)
            .expect(name)
            .vaddr
    };
    let (text, data) = (section(".text"), section(".rodata"));
    assert_eq!(
        image.relocated.addresses,
        [(text + 1, data + 6), (text + 8, data)].into()
    );
}

#[test]
fn the_table_made_for_an_object_holds_addresses() {
    use object::write::{Object, Relocation, StandardSection};
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    // mov rdi, [rip + text@GOTPCREL]; ret
    object.append_section_data(text, &[0x48, 0x8b, 0x3d, 0, 0, 0, 0, 0xc3], 4);
    let symbol = object.section_symbol(text);
    let flags = object::RelocationFlags::Elf {
        r_type: object::elf::R_X86_64_REX_GOTPCRELX,
    };
    object
        .add_relocation(
            text,
            Relocation {
                offset: 3,
                symbol,
                addend: -4,
                flags,
            },
        )
        .expect("relocation");
    let path = std::env::temp_dir().join(format!("vlk-entries-{}.o", std::process::id()));
    std::fs::write(&path, object.write().expect("ELF object")).expect("scratch object");
    let image = crate::loader::load_file(&path);
    std::fs::remove_file(&path).expect("remove scratch object");
    let image = image.expect("parsed ELF object");
    let [text, table] = [".text", ".got"].map(|name| {
        image
            .sections
            .iter()
            .find(|section| section.name == name)
            .expect(name)
            .vaddr
    });
    assert_eq!(image.relocated.addresses, [(table, text)].into());
}

#[test]
fn an_address_held_as_a_distance_from_the_table_is_known() {
    use object::write::{Object, Relocation, StandardSection};
    let mut object = Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::I386,
        Endianness::Little,
    );
    let text = object.section_id(StandardSection::Text);
    // lea eax, [ebx + second@GOTOFF]; ret
    object.append_section_data(text, &[0x8d, 0x83, 6, 0, 0, 0, 0xc3], 4);
    let data = object.section_id(StandardSection::ReadOnlyData);
    object.append_section_data(data, b"first\0second\0", 1);
    let symbol = object.section_symbol(data);
    let flags = object::RelocationFlags::Elf {
        r_type: object::elf::R_386_GOTOFF,
    };
    object
        .add_relocation(
            text,
            Relocation {
                offset: 2,
                symbol,
                addend: 6,
                flags,
            },
        )
        .expect("relocation");
    let path = std::env::temp_dir().join(format!("vlk-table-{}.o", std::process::id()));
    std::fs::write(&path, object.write().expect("ELF object")).expect("scratch object");
    let image = crate::loader::load_file(&path);
    std::fs::remove_file(&path).expect("remove scratch object");
    let image = image.expect("parsed ELF object");
    let [text, data] = [".text", ".rodata"].map(|name| {
        image
            .sections
            .iter()
            .find(|section| section.name == name)
            .expect(name)
            .vaddr
    });
    assert_eq!(image.relocated.addresses, [(text + 2, data + 6)].into());
}

#[test]
fn the_load_configuration_of_a_pe_image_gives_functions_and_names_the_cookie() {
    use crate::loader::{NameSource, pe};
    for wide in [false, true] {
        let name = format!("vlk-load-config-{wide}-{}.dll", std::process::id());
        let path = std::env::temp_dir().join(name);
        std::fs::write(&path, pe::tests::configured(wide)).expect("scratch image");
        let image = crate::loader::load_file(&path);
        std::fs::remove_file(&path).expect("remove scratch image");
        let image = image.expect("parsed PE image");
        for start in [0x740, 0x760] {
            let sources = &image.functions[&start].sources;
            assert!(sources.contains(&NameSource::LoadConfiguration));
        }
        assert_eq!(image.data_symbols[&0x700], "__security_cookie");
        let guard = |slot| {
            image
                .guard_at(slot)
                .and_then(|routine| image.guard(routine))
        };
        assert_eq!(guard(0x6f0), wide.then_some(pe::Guard::Check));
        assert_eq!(guard(0x6f8), wide.then_some(pe::Guard::Dispatch));
    }
}

#[test]
fn code_for_a_microcontroller_is_thumb_at_every_address() {
    use object::write::{Object, StandardSection, Symbol, SymbolSection};
    for (profile, mode) in [(b'M', ArmMode::Thumb), (b'A', ArmMode::Arm)] {
        let mut object = Object::new(
            object::BinaryFormat::Elf,
            object::Architecture::Arm,
            Endianness::Little,
        );
        // movs r0, #0; bx lr, by a symbol that does not mark it.
        let text = object.section_id(StandardSection::Text);
        object.append_section_data(text, &[0x00, 0x20, 0x70, 0x47], 4);
        object.add_symbol(Symbol {
            name: b"zero".to_vec(),
            value: 0,
            size: 4,
            kind: object::SymbolKind::Text,
            scope: object::SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(text),
            flags: object::SymbolFlags::None,
        });
        let kind = object::SectionKind::Metadata;
        let attributes = object.add_section(Vec::new(), b".ARM.attributes".to_vec(), kind);
        let recorded = [
            b"A\x11\0\0\0aeabi\0\x01\x07\0\0\0\x07".as_slice(),
            &[profile],
        ];
        object.append_section_data(attributes, &recorded.concat(), 1);
        let path = std::env::temp_dir().join(format!("vlk-profile-{}.o", std::process::id()));
        std::fs::write(&path, object.write().expect("ELF object")).expect("scratch object");
        let image = crate::loader::load_file(&path);
        std::fs::remove_file(&path).expect("remove scratch object");
        let mut image = image.expect("parsed ELF object");
        let zero = *image.functions.keys().next().expect("the function");
        assert_eq!(image.arm_mode(zero), mode);
        image.note_arm_mode(zero + 2);
        assert_eq!(image.arm_mode(zero + 2), mode);
    }
}

#[test]
fn linkage_stubs_after_thumb_code_are_arm_code() {
    // The Thumb code before them marks what follows it, too.
    let mut image = Image::from_code(Isa::Arm32, 0x1000, vec![0; 32]);
    let stubs = Section {
        name: ".plt".to_owned(),
        vaddr: 0x1010,
        size: 16,
        ..image.sections[0].clone()
    };
    image.sections.push(stubs);
    image.arm_modes.insert(0x1000, ArmMode::Thumb);
    image.mark_arm_stubs();
    assert_eq!(image.arm_mode(0x1010), ArmMode::Thumb);
    let stub = Function {
        addr: 0x1010,
        size: Some(16),
        size_estimated: false,
        name: Some("puts".to_owned()),
        aliases: Vec::new(),
        library: None,
        sources: vec![NameSource::Plt],
    };
    image.functions.insert(0x1010, stub);
    image.mark_arm_stubs();
    assert_eq!(image.arm_mode(0x1010), ArmMode::Arm);
    assert_eq!(image.arm_mode(0x100e), ArmMode::Thumb);
}

#[test]
fn functions_without_a_symbol_beside_exported_ones_are_read_in_their_mode() {
    let halves =
        |code: &[u16]| -> Vec<u8> { code.iter().flat_map(|half| half.to_le_bytes()).collect() };
    let words =
        |code: &[u32]| -> Vec<u8> { code.iter().flat_map(|word| word.to_le_bytes()).collect() };
    // push {r4, lr}; mov r4, r0; movs r0, #1; adds r0, #1; add r0, r4; lsls r0, r0, #1;
    // subs r0, #1; pop {r4, pc}
    let thumb = halves(&[
        0xb510, 0x4604, 0x2001, 0x3001, 0x4420, 0x0040, 0x3801, 0xbd10,
    ]);
    // push {r4, lr}; mov r4, r0; add r0, r0, #1; pop {r4, pc}
    let arm = words(&[0xe92d_4010, 0xe1a0_4000, 0xe280_0001, 0xe8bd_8010]);
    let parts = [
        (thumb, ArmMode::Thumb),
        // movs r0, #0; b .
        (halves(&[0x2000, 0xe7fe]), ArmMode::Thumb),
        (arm.clone(), ArmMode::Arm),
        // moveq r0, #0; bx lr
        (words(&[0x03a0_0000, 0xe12f_ff1e]), ArmMode::Arm),
        // bx lr
        (halves(&[0x4770]), ArmMode::Thumb),
        // The exported one: adds r0, #1; bx lr; nop
        (halves(&[0x3001, 0x4770, 0xbf00]), ArmMode::Thumb),
        (arm, ArmMode::Arm),
    ];
    let (mut code, mut expected) = (Vec::new(), Vec::new());
    for (part, mode) in parts {
        expected.push((0x1000 + code.len() as u64, mode));
        code.extend(part);
    }
    let mut image = Image::from_code(Isa::Arm32, 0x1000, code);
    image.arm_modes.clear();
    image.arm_modes.insert(expected[5].0, ArmMode::Thumb);
    let starts: Vec<u64> = expected.iter().map(|(start, _)| *start).collect();
    image.find_arm_modes(&starts);
    let found: Vec<_> = starts
        .iter()
        .map(|&start| (start, image.arm_mode(start)))
        .collect();
    assert_eq!(found, expected);
}
