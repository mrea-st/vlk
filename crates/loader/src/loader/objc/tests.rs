use super::*;

fn image() -> Image {
    let mut image = Image::from_code(vlk_base::target::Isa::AArch64, 0x2000, vec![0; 1024]);
    image.sections[0].size = 16;
    image.sections.push(super::super::Section {
        name: "__objc_methname".into(),
        vaddr: 0x2010,
        size: 1008,
        file_offset: Some(16),
        file_size: 1008,
        loaded: true,
        executable: false,
        read_only: true,
    });
    image.bytes[0x100..0x105].copy_from_slice(b"test\0");
    image
}

#[test]
fn method_list_formats_and_invalid_entries() {
    for flags in [24u32, 0x8000_000c, 0xc000_000c] {
        let mut image = image();
        image.bytes[0x20..0x24].copy_from_slice(&flags.to_le_bytes());
        image.bytes[0x24..0x28].copy_from_slice(&2u32.to_le_bytes());
        for index in 0..2 {
            let small = flags & 0x8000_0000 != 0;
            let entry = 0x28 + index * if small { 12 } else { 24 };
            let implementation_address = if index == 0 { 0x2300u64 } else { 0x2000 };
            if small {
                // Selector offsets count from the base a cache gives; other
                // lists point at a selector reference.
                let name = if flags & 0x4000_0000 != 0 {
                    image.objc_selector_base = Some(0x1000);
                    0x1100
                } else {
                    0x2200 - (0x2000 + entry) as i64
                };
                image.bytes[0x200..0x208].copy_from_slice(&0x2100u64.to_le_bytes());
                image.bytes[entry..entry + 4].copy_from_slice(&(name as i32).to_le_bytes());
                image.bytes[entry + 8..entry + 12].copy_from_slice(
                    &((implementation_address as i64 - (0x2000 + entry + 8) as i64) as i32)
                        .to_le_bytes(),
                );
            } else {
                image.bytes[entry..entry + 8].copy_from_slice(&0x2100u64.to_le_bytes());
                image.bytes[entry + 16..entry + 24]
                    .copy_from_slice(&implementation_address.to_le_bytes());
            }
        }
        methods(&mut image, 0x2020, "Example", '-');
        assert_eq!(
            image.functions[&0x2000].name.as_deref(),
            Some("-[Example test]")
        );
        assert_eq!(image.functions.len(), 1);
        image.functions.clear();
        image.bytes[0x24..0x28].copy_from_slice(&u32::MAX.to_le_bytes());
        methods(&mut image, 0x2020, "Example", '-');
        assert!(image.functions.is_empty());
    }
}

#[test]
fn selector_offsets_need_the_cache_base() {
    let mut image = image();
    image.bytes[0x20..0x24].copy_from_slice(&0xc000_000cu32.to_le_bytes());
    image.bytes[0x24..0x28].copy_from_slice(&1u32.to_le_bytes());
    image.bytes[0x28..0x2c].copy_from_slice(&0x100u32.to_le_bytes());
    image.bytes[0x30..0x34].copy_from_slice(&((0x2000 - 0x2030) as i32).to_le_bytes());
    methods(&mut image, 0x2020, "Example", '-');
    assert!(image.functions.is_empty());
    image.objc_selector_base = Some(0x2000);
    methods(&mut image, 0x2020, "Example", '-');
    assert_eq!(
        image.functions[&0x2000].name.as_deref(),
        Some("-[Example test]")
    );
}

#[test]
fn selector_comments_reject_control_text_and_unterminated_strings() {
    let mut image = image();
    image.bytes[0x100..0x105].copy_from_slice(b"*/x\0\0");
    assert!(string(&image, 0x2100, true).is_none());
    image.bytes[0x100..].fill(b'x');
    assert!(string(&image, 0x2100, true).is_none());
    assert!(word(&image, u64::MAX, 8, 8).is_none());
}

#[test]
fn categories_of_imported_classes_take_the_import_name() {
    let mut image = image();
    image.format = Format::MachO;
    image.sections.push(super::super::Section {
        name: "__objc_catlist".into(),
        vaddr: 0x2380,
        size: 8,
        file_offset: Some(0x380),
        file_size: 8,
        loaded: true,
        executable: false,
        read_only: true,
    });
    image.bytes[0x380..0x388].copy_from_slice(&0x2340u64.to_le_bytes());
    // The category's class pointer is bound to another module's class.
    image.bytes[0x350..0x358].copy_from_slice(&0x2020u64.to_le_bytes());
    image
        .imports
        .insert(0x2348, "_OBJC_CLASS_$_NSString".to_owned());
    image.bytes[0x20..0x24].copy_from_slice(&0x8000_000cu32.to_le_bytes());
    image.bytes[0x24..0x28].copy_from_slice(&1u32.to_le_bytes());
    image.bytes[0x28..0x2c].copy_from_slice(&((0x2200 - 0x2028) as i32).to_le_bytes());
    image.bytes[0x30..0x34].copy_from_slice(&((0x2000 - 0x2030) as i32).to_le_bytes());
    image.bytes[0x200..0x208].copy_from_slice(&0x2100u64.to_le_bytes());
    read(&mut image);
    assert_eq!(
        image.functions[&0x2000].name.as_deref(),
        Some("-[NSString test]")
    );
}
