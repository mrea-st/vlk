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
fn a_method_list_ends_with_its_section() {
    let mut list = Vec::new();
    for word in [0xc000_000cu32, u32::MAX, 0x10, 0x100, 0, 0x20] {
        list.extend_from_slice(&word.to_le_bytes());
    }
    let mut addresses = Vec::new();
    method_list_strings(Endianness::Little, 0x4000, &list, 0x1000, &mut addresses);
    assert_eq!(addresses, [0x1010, 0x410c, 0x1020]);
}

#[test]
fn method_lists_follow_each_other_after_padding() {
    let types_too = 0xe000_000cu32;
    let lists = [
        types_too, 1, 0x10, 0x100, 0, 0, types_too, 1, 0x20, 0x200, 0,
    ];
    let bytes = lists.map(u32::to_le_bytes).concat();
    let mut addresses = Vec::new();
    method_list_strings(Endianness::Little, 0x4000, &bytes, 0x1000, &mut addresses);
    assert_eq!(addresses, [0x1010, 0x1100, 0x1020, 0x1200]);
}
