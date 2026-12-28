use std::path::Path;

fn fixture() -> crate::loader::Image {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/swift_shapes_arm64.dylib");
    crate::loader::load(&path.into(), None, None, None, &|_| None, |_| false).unwrap()
}

#[test]
fn stripped_types_name_their_metadata_accessors() {
    let image = fixture();
    let named = |name: &str| {
        image
            .functions
            .values()
            .any(|function| function.name.as_deref() == Some(name))
    };
    // Internal types, whose symbols the strip removed.
    assert!(named("type metadata accessor for shapes.Tally"));
    assert!(named("type metadata accessor for shapes.Ledger"));
}

#[test]
fn descriptors_are_named_with_their_module() {
    let image = fixture();
    let names: Vec<&str> = image.data_symbols.values().map(String::as_str).collect();
    // Exported descriptors keep their symbols; the others take the names.
    assert!(names.contains(&"_$s6shapes5PointVMn"));
    for name in [
        "nominal type descriptor for shapes.Tally",
        "nominal type descriptor for shapes.Ledger",
        "reflection metadata field descriptor shapes.Point",
        "reflection metadata field descriptor shapes.Shape",
        "reflection metadata field descriptor shapes.Counter",
    ] {
        assert!(names.contains(&name), "{name}: {names:?}");
    }
}

#[test]
fn the_list_of_types_ends_with_the_file_and_names_each_once() {
    use crate::loader::{Image, Section};
    use vlk_base::target::{Format, Isa};

    // The list, a module's descriptor and its name.
    let mut bytes = vec![0; 0x2c];
    for (at, value) in [
        (0x20usize, 0x10i32 - 0x20),
        (0x24, 0x10 - 0x24),
        (0x28, 0x10 - 0x28),
    ] {
        bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    bytes[0x18..0x1c].copy_from_slice(&(-0x10i32).to_le_bytes());
    bytes[0x8..0xc].copy_from_slice(b"Lib\0");
    let mut image = Image::from_code(Isa::AArch64, 0x1000, bytes);
    image.format = Format::MachO;
    // At this size a walk over what the header states would not end.
    let stated = 1 << 40;
    image.sections = [("__const", 0, 0x20), ("__swift5_types", 0x20, stated)]
        .map(|(name, offset, size)| Section {
            name: name.to_owned(),
            vaddr: 0x1000 + offset,
            size,
            file_offset: Some(offset),
            file_size: size,
            executable: false,
            loaded: true,
            read_only: true,
        })
        .to_vec()
        .into();
    super::read(&mut image);
    let names: Vec<_> = image.data_symbols.into_iter().collect();
    assert_eq!(
        names,
        [(0x1010, "nominal type descriptor for Lib".to_owned())]
    );
}
