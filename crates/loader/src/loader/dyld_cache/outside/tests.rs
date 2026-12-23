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
    for word in [0xc000_000cu32, u32::MAX, 0x10, 0, 0, 0x20] {
        list.extend_from_slice(&word.to_le_bytes());
    }
    let mut addresses = Vec::new();
    method_list_selectors(Endianness::Little, &list, 0x1000, &mut addresses);
    assert_eq!(addresses, [0x1010, 0x1020]);
}
