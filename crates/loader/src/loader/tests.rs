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
