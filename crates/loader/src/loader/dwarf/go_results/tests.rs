#[test]
fn go_results_fill_the_registers_their_types_take() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/data/cgo/cgo_probe");
    let image = crate::loader::load_file(&path).unwrap();
    let registers = |name: &str| {
        let address = image
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(name))
            .unwrap_or_else(|| panic!("{name}"))
            .addr;
        super::result_registers(&image, address)
    };
    for (name, expected) in [
        ("main.add", 1),
        ("main.scale", 1),
        ("main.checksum", 1),
        // A string is a pointer and a length.
        ("main.greeting", 2),
        // A slice is a pointer, a length and a capacity.
        ("runtime.growslice", 3),
        ("runtime.printunlock", 0),
        ("main.main", 0),
    ] {
        assert_eq!(registers(name), Some(expected), "{name}");
    }
    // A function of C, which cgo links in, keeps the platform's convention.
    let c = image
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some("c_scale"))
        .expect("c_scale")
        .addr;
    assert_eq!(super::result_registers(&image, c), None);
}
