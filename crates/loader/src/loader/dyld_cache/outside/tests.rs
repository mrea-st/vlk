use super::*;

#[test]
fn a_function_of_another_image_ends_at_the_next_start_or_its_code() {
    let index = Index {
        code: vec![(0x1000..0x1100, "/usr/lib/libexample.dylib".to_owned())],
        starts: vec![0x1000, 0x1040],
        ..Index::default()
    };
    assert_eq!(index.size(0x1000), Some(0x40));
    assert_eq!(index.size(0x1040), Some(0xc0));
    assert_eq!(index.size(0x1020), Some(0x20));
    assert_eq!(index.size(0x2000), None);
}

#[test]
fn function_starts_read_as_unsigned_numbers() {
    assert_eq!(uleb128(&[0x80, 0x08]), Some((0x400, 2)));
    assert_eq!(uleb128(&[0x10, 0]), Some((0x10, 1)));
    assert_eq!(uleb128(&[0x80]), None);
}

#[test]
fn a_page_and_an_offset_address_data() {
    let pc = 0x1_8000_4000;
    let mut pages = [None; 32];
    // adrp x8, +0x10000
    assert_eq!(addressed(0x9000_0088, pc, &mut pages), None);
    assert_eq!(pages[8], Some(0x1_8001_4000));
    // ldr x0, [x8, #0x18]
    assert_eq!(
        addressed(0xf940_0d00, pc + 4, &mut pages),
        Some(0x1_8001_4018)
    );
    // ldr w1, [x8, #0x18]
    assert_eq!(
        addressed(0xb940_1901, pc + 8, &mut pages),
        Some(0x1_8001_4018)
    );
    // ldr q2, [x8, #0x20]
    assert_eq!(
        addressed(0x3dc0_0902, pc + 12, &mut pages),
        Some(0x1_8001_4020)
    );
    // add x8, x8, #0x30, which leaves x8 holding no page
    assert_eq!(
        addressed(0x9100_c108, pc + 16, &mut pages),
        Some(0x1_8001_4030)
    );
    assert_eq!(pages[8], None);
    assert_eq!(addressed(0xf940_0d00, pc + 20, &mut pages), None);
}
