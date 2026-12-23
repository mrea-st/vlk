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
    let header = function_info(&image, handler.data).unwrap();
    let regions = |left: &mut Rows| {
        let tries = tries(&image, base, header, left);
        cpp_regions(
            &image,
            base,
            header,
            handler.function,
            &tries,
            &frames,
            left,
        )
    };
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

#[test]
fn every_handler_that_checks_scopes_has_its_table_read() {
    let mut image = fixture();
    let expected = image.exception_handlers[0].scopes.len();
    let address = image.exception_handlers[0].address;
    for (name, scopes) in [("__GSHandlerCheck_SEH", expected), ("__GSHandlerCheck", 0)] {
        image.functions.get_mut(&address).unwrap().name = Some(name.to_owned());
        let handlers = read(&image, &unwind::frames(&image), &mut Rows::of(&image));
        assert_eq!(handlers[0].scopes.len(), scopes, "{name}");
    }
}

#[test]
fn a_catch_of_a_type_without_a_readable_name_is_kept() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("tests/fixtures/seh_cpp.O2.dll");
    let mut image = crate::loader::load_file(&path).unwrap();
    let handler = image
        .exception_handlers
        .iter()
        .find(|handler| !handler.regions.is_empty())
        .unwrap()
        .clone();
    let at = |address| image.base + u64::from(word(image.read_vaddr(address, 4).unwrap(), 0));
    let first = at(at(handler.data + 16) + 16);
    write_word(&mut image, first + 4, 1);
    let handlers = read(&image, &unwind::frames(&image), &mut Rows::of(&image));
    let changed = handlers
        .iter()
        .find(|found| found.function == handler.function)
        .unwrap();
    assert_eq!(changed.regions.len(), handler.regions.len());
    assert!(
        changed
            .regions
            .iter()
            .any(|region| region.catches[0].starts_with("unknown type at 0x1"))
    );
}

#[test]
fn chained_unwind_data_describes_a_fragment() {
    let mut image = fixture();
    let (base, table) = exception_directory(&image).unwrap();
    let [start, _, record] = entries(table).next().unwrap();
    let (start, record) = (base + u64::from(start), base + u64::from(record));
    let kind = |image: &Image| {
        let frames = unwind::frames(image);
        let frame = frames.iter().find(|frame| frame.start == start);
        frame.unwrap().kind
    };
    assert_eq!(kind(&image), unwind::FrameKind::Entry);
    let offset = image.virtual_offset(record).unwrap() as usize;
    image.bytes[offset] = image.bytes[offset] & 7 | 4 << 3;
    assert_eq!(kind(&image), unwind::FrameKind::Fragment);
}
