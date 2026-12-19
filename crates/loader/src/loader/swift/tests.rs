use std::path::Path;

fn fixture() -> crate::loader::Image {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/swift_shapes_arm64.dylib");
    crate::loader::load(&path, None, None, None, &|_| None, |_| false).unwrap()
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
