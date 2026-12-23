use super::*;

fn fixture() -> Image {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/seh.O2.dll");
    crate::loader::load_file(&path).unwrap()
}

fn write_word(image: &mut Image, address: u64, value: u32) {
    let offset = image.virtual_offset(address).unwrap() as usize;
    image.bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

#[test]
fn bad_scope_rows_and_counts_preserve_later_tables() {
    let original = fixture();
    let first = &original.exception_handlers[0];
    let table = first.data;
    let function = first.function;
    let later = original.exception_handlers[1].function;
    assert_eq!(first.scopes.len(), 1);
    for (offset, value) in [
        (0, u32::MAX),
        (4, 0),
        (8, u32::MAX),
        (12, 0x7fff_ffff),
        (16, u32::MAX),
    ] {
        let mut image = fixture();
        write_word(&mut image, table + offset, value);
        let handlers = read(&image, &unwind::frames(&image), &mut Rows::of(&image));
        assert!(
            handlers
                .iter()
                .find(|h| h.function == function)
                .is_none_or(|h| h.scopes.is_empty()),
            "offset {offset}"
        );
        assert_eq!(
            handlers
                .iter()
                .find(|h| h.function == later)
                .unwrap()
                .scopes
                .len(),
            1
        );
    }
}

#[test]
fn malformed_cpp_tables_are_bounded() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/seh_cpp.O2.dll");
    for offset in [0, 12, 16] {
        let mut image = crate::loader::load_file(&path).unwrap();
        let function_info_address = image.exception_handlers[0].data;
        write_word(&mut image, function_info_address + offset, u32::MAX);
        let handlers = read(&image, &unwind::frames(&image), &mut Rows::of(&image));
        assert!(!handlers.is_empty());
        assert!(handlers.iter().all(|h| h.catches.is_empty()));
    }
}

#[test]
fn cpp_tables_are_known_by_their_number_and_version_2_unwind_data_is_read() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/seh_cpp.O2.dll");
    let mut image = crate::loader::load_file(&path).unwrap();
    let expected: Vec<_> = image
        .exception_handlers
        .iter()
        .map(|handler| (handler.function, handler.catches.clone()))
        .collect();
    assert!(expected.iter().any(|(_, catches)| !catches.is_empty()));
    let frames = unwind::frames(&image).len();
    for handler in image.exception_handlers.clone() {
        image.functions.get_mut(&handler.address).unwrap().name = None;
    }
    let (base, entries) = exception_directory(&image).unwrap();
    let records: Vec<u64> = entries
        .as_chunks::<12>()
        .0
        .iter()
        .map(|entry| base + u64::from(word(entry, 8)))
        .collect();
    for record in records {
        let offset = image.virtual_offset(record).unwrap() as usize;
        if image.bytes[offset] & 7 == 1 {
            image.bytes[offset] += 1;
        }
    }
    let found: Vec<_> = read(&image, &unwind::frames(&image), &mut Rows::of(&image))
        .into_iter()
        .map(|handler| (handler.function, handler.catches))
        .collect();
    assert_eq!(found, expected);
    assert_eq!(unwind::frames(&image).len(), frames);
}

#[test]
fn frames_that_share_a_table_give_a_limited_number_of_regions() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/seh_cpp.O2.dll");
    let image = crate::loader::load_file(&path).unwrap();
    let (base, _) = exception_directory(&image).unwrap();
    let frames = unwind::frames(&image)
        .into_iter()
        .map(|frame| (frame.start, frame.size))
        .collect();
    let handler = &image.exception_handlers[0];
    let mut left = Rows::new(1000);
    let regions =
        |left: &mut Rows| cpp_regions(&image, base, handler.data, handler.function, &frames, left);
    assert_eq!(regions(&mut left).len(), handler.regions.len());
    let total: usize = (0..1000).map(|_| regions(&mut left).len()).sum();
    assert!(total <= 1000);
    assert!(regions(&mut left).is_empty());
    assert!(left.exceeded);
}

#[test]
fn the_table_of_an_unknown_personality_is_not_read() {
    let mut image = fixture();
    let table = image.exception_handlers[0].data;
    let address = image.exception_handlers[0].address;
    image.functions.get_mut(&address).unwrap().name = Some("unknown_personality".to_owned());
    let handlers = read(&image, &unwind::frames(&image), &mut Rows::of(&image));
    assert!(handlers.iter().all(|h| h.scopes.is_empty()));
    write_word(&mut image, table, u32::MAX);
    let with_bad_count = read(&image, &unwind::frames(&image), &mut Rows::of(&image));
    assert_eq!(with_bad_count.len(), handlers.len());
}

#[test]
fn only_one_is_a_constant_filter() {
    for value in [0, 1, u32::MAX] {
        let mut image = fixture();
        let table = image.exception_handlers[0].data;
        write_word(&mut image, table + 12, value);
        let frames = unwind::frames(&image);
        let handlers = read(&image, &frames, &mut Rows::of(&image));
        let filters: Vec<u32> = handlers[0].scopes.iter().map(|s| s.filter).collect();
        assert_eq!(filters, if value == 1 { vec![1] } else { Vec::new() });
        image.exception_handlers = handlers;
        let filter_name = "seh_except__except_filter_0";
        image
            .functions
            .retain(|_, f| f.name.as_deref() != Some(filter_name));
        discover(&mut image, &frames);
        assert!(
            !image
                .functions
                .values()
                .any(|f| f.name.as_deref() == Some(filter_name))
        );
    }
}
