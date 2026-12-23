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
