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

#[test]
fn x86_64_code_reaches_its_branch_targets_and_rip_relative_places() {
    let start = 0x7ff8_0000_1000;
    let code = [
        // call +0x100
        &[0xe8, 0x00, 0x01, 0x00, 0x00][..],
        // mov rax, [rip + 0x2000]
        &[0x48, 0x8b, 0x05, 0x00, 0x20, 0x00, 0x00],
        // lea rdi, [rip - 0x10]
        &[0x48, 0x8d, 0x3d, 0xf0, 0xff, 0xff, 0xff],
        // mov rax, [rbx + 8]
        &[0x48, 0x8b, 0x43, 0x08],
        // jmp -2
        &[0xeb, 0xfe],
    ]
    .concat();
    assert_eq!(
        x86_64_references(&code, start),
        [
            start + 5 + 0x100,
            start + 12 + 0x2000,
            start + 19 - 0x10,
            start + 23,
        ]
    );
}

#[test]
fn a_pair_and_a_written_back_base_leave_no_page() {
    let pc = 0x1_8000_4000;
    let page = Some(0x1_8001_4000);
    let mut pages = [None; 32];
    pages[8] = page;
    pages[9] = page;
    // ldp x10, x9, [x8, #0x10]
    assert_eq!(addressed(0xa941_250a, pc, &mut pages), None);
    assert_eq!((pages[8], pages[9]), (page, None));
    // ldr x0, [x8], #8
    assert_eq!(addressed(0xf840_8500, pc, &mut pages), None);
    assert_eq!(pages[8], None);
}

#[test]
fn a_method_list_ends_with_its_section() {
    let mut list = Vec::new();
    for word in [0xc000_000cu32, u32::MAX, 0x10, 0, 0, 0x20] {
        list.extend_from_slice(&word.to_le_bytes());
    }
    let mut addresses = Vec::new();
    method_list_selectors(Endianness::Little, &list, 0x1000, &mut addresses);
    assert_eq!(addresses, [0x1010, 0x1020]);
}
