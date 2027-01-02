use super::*;
use object::Object;

fn fixture(format: &str) -> Image {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join(format!("tests/fixtures/cpp/rtti.stripped.{format}"));
    crate::loader::load_file(&path).unwrap()
}

fn patch(image: &mut Image, address: u64, bytes: &[u8]) {
    let offset = image.virtual_offset(address).unwrap() as usize;
    image.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
}

#[test]
fn bad_itanium_counts_and_base_pointers_preserve_later_classes() {
    let image = fixture("elf");
    let multiple = image
        .classes()
        .iter()
        .find(|class| class.name == "Multiple")
        .unwrap()
        .type_info;
    for count in [u32::MAX, 4097] {
        let mut image = fixture("elf");
        patch(&mut image, multiple + 20, &count.to_le_bytes());
        let classes = itanium::read(&image);
        assert!(!classes.iter().any(|class| class.name == "Multiple"));
        assert!(classes.iter().any(|class| class.name == "Virtual"));
        assert!(classes.iter().any(|class| class.name == "Error"));
    }
    let mut image = fixture("elf");
    patch(&mut image, multiple + 24, &u64::MAX.to_le_bytes());
    let classes = itanium::read(&image);
    assert!(!classes.iter().any(|class| class.name == "Multiple"));
    assert!(classes.iter().any(|class| class.name == "Virtual"));
}

#[test]
fn invalid_locator_and_hierarchy_counts_do_not_attach_pe_tables() {
    let image = fixture("dll");
    let multiple = image
        .classes()
        .iter()
        .find(|class| class.name == "Multiple")
        .unwrap();
    let point = multiple.vtables[0].address;
    let locator = word(&image, point - 8, 8).unwrap();
    let base = object::File::parse(image.bytes.as_slice())
        .unwrap()
        .relative_address_base();
    let hierarchy = base + word(&image, locator + 16, 4).unwrap();
    for (at, value) in [
        (locator, 0),
        (locator + 20, u32::MAX),
        (hierarchy + 8, u32::MAX),
    ] {
        let mut image = fixture("dll");
        patch(&mut image, at, &value.to_le_bytes());
        let classes = msvc::read(&image);
        assert!(
            classes
                .iter()
                .all(|class| class.vtables.iter().all(|table| table.address != point))
        );
        assert!(
            classes
                .iter()
                .any(|class| class.name == "Single" && !class.vtables.is_empty())
        );
    }
}

#[test]
fn truncated_and_overflowing_type_names_are_unknown() {
    let mut image = Image::from_code(Isa::X86_64, u64::MAX - 16, vec![0; 16]);
    assert_eq!(itanium::type_name(&image, u64::MAX), None);
    assert_eq!(msvc::type_name(&image, u64::MAX), None);
    image.bytes.fill(b'a');
    assert_eq!(text(&image, u64::MAX - 16), None);
}

#[test]
fn pe_classes_keep_names_that_are_no_plain_ones() {
    for (decorated, expected) in [
        (".?AU?$A@H@n@@\0", "n::A<int>"),
        (".?AUM@?1??f@@\0", "?AUM@?1??f@@"),
    ] {
        let mut image = fixture("dll");
        let class = |image: &Image, name: &str| {
            let classes = msvc::read(image);
            classes.into_iter().find(|class| class.name == name)
        };
        let before = class(&image, "Multiple").unwrap();
        patch(&mut image, before.type_info + 16, decorated.as_bytes());
        let after = class(&image, expected).unwrap();
        assert_eq!(after.type_info, before.type_info);
        assert_eq!(after.bases.len(), before.bases.len());
        assert_eq!(after.vtables.len(), before.vtables.len());
    }
}

#[test]
fn malformed_32_bit_descriptors_do_not_hide_later_classes() {
    for architecture in ["i386", "arm", "thumb"] {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join(
            format!("tests/metadata/cpp32/rtti.{architecture}.stripped.elf"),
        );
        let image = crate::loader::load_file(&path).unwrap();
        let info = image
            .classes()
            .iter()
            .find(|class| class.name == "Multiple")
            .unwrap()
            .type_info;
        for (offset, value) in [(12, u32::MAX), (12, 4097), (16, u32::MAX)] {
            let mut image = crate::loader::load_file(&path).unwrap();
            patch(&mut image, info + offset, &value.to_le_bytes());
            let classes = itanium::read(&image);
            assert!(!classes.iter().any(|class| class.name == "Multiple"));
            assert!(classes.iter().any(|class| class.name == "Virtual"));
        }
    }
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/metadata/cpp32/rtti.x86.stripped.dll");
    let image = crate::loader::load_file(&path).unwrap();
    let table = image
        .classes()
        .iter()
        .find(|class| class.name == "Multiple")
        .unwrap()
        .vtables[0]
        .address;
    let locator = word(&image, table - 4, 4).unwrap();
    let hierarchy = word(&image, locator + 16, 4).unwrap();
    for (at, value) in [
        (locator, 1u32),
        (locator + 12, u32::MAX),
        (hierarchy + 8, u32::MAX),
    ] {
        let mut image = crate::loader::load_file(&path).unwrap();
        patch(&mut image, at, &value.to_le_bytes());
        let classes = msvc::read(&image);
        assert!(
            !classes
                .iter()
                .any(|class| class.vtables.iter().any(|vtable| vtable.address == table))
        );
        assert!(
            classes
                .iter()
                .any(|class| class.name == "Single" && !class.vtables.is_empty())
        );
    }
}

#[test]
fn elf32_type_names_keep_the_high_address_bit() {
    let mut image = Image::from_code(Isa::I386, 0x8000_0000, vec![0; 128]);
    image.sections[0].executable = false;
    patch(&mut image, 0x8000_0004, &0x8000_0040u32.to_le_bytes());
    patch(&mut image, 0x8000_0040, b"4Root\0");
    assert_eq!(
        itanium::type_name(&image, 0x8000_0000),
        Some("Root".to_owned())
    );
}

#[test]
fn virtual_targets_follow_the_base_subobject_offset() {
    use rustc_hash::FxHashSet;

    let image = fixture("elf");
    let mut classes = image.classes().to_vec();
    let target = |name: &str, offset| {
        classes
            .iter()
            .find(|class| class.name == name)
            .unwrap()
            .vtables
            .iter()
            .find(|table| table.offset == offset)
            .unwrap()
            .methods[0]
            .address
    };
    let expected = FxHashSet::from_iter([
        target("Root", 0),
        target("Single", 0),
        target("Multiple", 0),
        target("Virtual", 16),
    ]);
    assert_eq!(
        Classes::from(classes.clone()).virtual_targets("Root", 0),
        expected
    );
    assert_eq!(
        Classes::from(classes.clone()).virtual_targets("Other", 0),
        FxHashSet::from_iter([target("Other", 0), target("Multiple", 16),])
    );
    let virtual_class = classes
        .iter_mut()
        .find(|class| class.name == "Virtual")
        .unwrap();
    virtual_class.bases[0].offset = None;
    let possible: Vec<_> = virtual_class
        .vtables
        .iter()
        .map(|table| table.methods[0].address)
        .collect();
    let targets = Classes::from(classes.clone()).virtual_targets("Root", 0);
    assert!(possible.iter().all(|target| targets.contains(target)));
    let virtual_class = classes
        .iter_mut()
        .find(|class| class.name == "Virtual")
        .unwrap();
    virtual_class.bases[0].offset = Some(16);
    let multiple = classes
        .iter_mut()
        .find(|class| class.name == "Multiple")
        .unwrap();
    multiple.bases[0].name = "Virtual".to_owned();
    multiple.bases[0].offset = Some(8);
    let secondary = multiple
        .vtables
        .iter()
        .find(|table| table.offset == 16)
        .unwrap()
        .methods[0]
        .address;
    assert!(
        Classes::from(classes.clone())
            .virtual_targets("Root", 0)
            .contains(&secondary)
    );
}

/// An image whose data at 0x2000 are `words`, with code at 0x1000.
fn made_up(words: &[u64]) -> Image {
    let mut bytes = vec![0; 16];
    bytes.extend(words.iter().flat_map(|word| word.to_le_bytes()));
    let mut image = Image::from_code(Isa::X86_64, 0x1000, bytes);
    image.sections[0].size = 16;
    let size = words.len() as u64 * 8;
    image.sections.push(crate::loader::Section {
        name: ".rdata".to_owned(),
        vaddr: 0x2000,
        size,
        file_offset: Some(16),
        file_size: size,
        executable: false,
        loaded: true,
        read_only: true,
    });
    image
}

#[test]
fn itanium_type_information_inside_a_list_of_bases_is_not_read() {
    const TABLE: u64 = 0x9000;
    // A name, and what makes it the type information of a base.
    let name = u64::from_le_bytes(*b"3Abc\0\0\0\0");
    let mut words = vec![name, 0x2000];
    // Each four words begin a class of sixteen bases that the next ones overlap.
    for _ in 0..64 {
        words.extend([TABLE, 0x2000, 16 << 32, 0x2000]);
    }
    let mut image = made_up(&words);
    let table = "_ZTVN10__cxxabiv121__vmi_class_type_infoE".to_owned();
    image.data_symbols.insert(TABLE - 16, table);
    let classes = itanium::read(&image);
    let bases: usize = classes.iter().map(|class| class.bases.len()).sum();
    assert!(bases >= 16 && bases * 2 <= words.len(), "{bases}");
}

#[test]
fn a_class_may_derive_from_one_of_another_library() {
    const TABLE: u64 = 0x9000;
    const COPY: u64 = 0xa000;
    let name = u64::from_le_bytes(*b"3Abc\0\0\0\0");
    let base = "_ZTISt9exception".to_owned();
    for copied in [false, true] {
        let pointer = if copied { COPY } else { 0 };
        // Its name, its type information, and a table with a method of the base in the middle.
        let words = [name, TABLE, 0x2000, pointer, 0, 0x2008, 0x1000, 0, 0x1008];
        let mut image = made_up(&words);
        let table = "_ZTVN10__cxxabiv120__si_class_type_infoE".to_owned();
        image.data_symbols.insert(TABLE - 16, table);
        if copied {
            image.data_symbols.insert(COPY, base.clone());
        } else {
            image.imports.insert(0x2018, base.clone());
        }
        let what = "_ZNKSt9exception4whatEv".to_owned();
        image.imports.insert(0x2038, what);
        let classes = itanium::read(&image);
        let [class] = classes.as_slice() else {
            panic!("{classes:?}");
        };
        assert_eq!(
            (&*class.name, &*class.bases[0].name),
            ("Abc", "std::exception")
        );
        let methods = &class.vtables[0].methods;
        let addresses: Vec<_> = methods.iter().map(|method| method.address).collect();
        assert_eq!(addresses, [0x1000, 0, 0x1008]);
        assert_eq!(
            methods[1].name.as_deref(),
            Some("std::exception::what() const")
        );
    }
}

#[test]
fn the_place_of_a_virtual_base_is_read_in_front_of_its_own_table() {
    const TABLE: u64 = 0x9000;
    let name = u64::from_le_bytes(*b"3Abc\0\0\0\0");
    let base = |offset: i64| [0x2000, (offset << 8) as u64 | 3];
    let mut words = vec![name, 0x2000, TABLE, 0x2000, 2 << 32];
    words.extend(base(-24));
    // Behind the address point of the first table, seen from the second.
    words.extend(base(-40));
    for _ in 0..2 {
        words.extend([16, 0, 0x2010, 0x1000]);
    }
    let mut image = made_up(&words);
    let table = "_ZTVN10__cxxabiv121__vmi_class_type_infoE".to_owned();
    image.data_symbols.insert(TABLE - 16, table);
    let classes = itanium::read(&image);
    let class = classes.iter().find(|class| class.type_info == 0x2010);
    let class = class.expect("a class");
    assert_eq!(class.vtables.len(), 2);
    let places: Vec<_> = class.bases.iter().map(|base| base.offset).collect();
    assert_eq!(places, [Some(16), None]);
}

#[test]
fn decorated_classes_do_not_share_a_part_of_their_lists() {
    let mut words = vec![0u64; 80];
    let mut put = |at: usize, value: u64, size: usize| {
        let mut bytes = words[at / 8].to_le_bytes();
        bytes[at % 8..][..size].copy_from_slice(&value.to_le_bytes()[..size]);
        words[at / 8] = u64::from_le_bytes(bytes);
    };
    // Per class: the type, its description as a base, the hierarchy and the locator.
    for (index, letter) in (0..3).zip(*b"ABC") {
        let at = 0x80 * index;
        let place = |offset: usize| 0x2000 + (at + offset) as u64;
        put(
            at + 0x10,
            u64::from_le_bytes(*b".?AVA@@\0") + (u64::from(letter - b'A') << 32),
            8,
        );
        put(at + 0x20, place(0), 4);
        put(at + 0x24, 2 - index as u64, 4);
        put(at + 0x2c, u32::MAX.into(), 4);
        put(at + 0x48, 3 - index as u64, 4);
        put(at + 0x4c, 0x2200 + 4 * index as u64, 4);
        put(at + 0x50, 1, 4);
        put(at + 0x5c, place(0), 4);
        put(at + 0x60, place(0x40), 4);
        put(at + 0x64, place(0x50), 4);
        put(0x200 + 4 * index, place(0x20), 4);
    }
    // Two tables of the first class and one of the second.
    for (slot, locator) in [(0, 0x2050), (3, 0x2050), (6, 0x20d0)] {
        put(0x210 + slot * 8, locator, 8);
        put(0x218 + slot * 8, 0x1000, 8);
    }
    let image = made_up(&words);
    let classes = msvc::read(&image);
    let found: Vec<_> = classes
        .iter()
        .filter(|class| !class.vtables.is_empty())
        .map(|class| (class.name.as_str(), class.bases.len(), class.vtables.len()))
        .collect();
    assert_eq!(found, [("A", 1, 2)]);
}
