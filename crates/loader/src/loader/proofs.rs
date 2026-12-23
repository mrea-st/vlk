#[kani::proof]
#[kani::unwind(17)]
fn image_ranges() {
    let bytes: [u8; 16] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let offset: u64 = kani::any();
    let size: u64 = kani::any();
    let slice_offset: u64 = kani::any();
    let result = super::read_range(&bytes[..len], slice_offset, offset, size);
    let relative = offset.checked_sub(slice_offset);
    assert_eq!(
        result.is_some(),
        relative.is_some_and(|offset| offset <= len as u64 && size <= len as u64 - offset)
    );
    if let Some(range_bytes) = result {
        assert_eq!(range_bytes.len() as u64, size);
        let start = relative.unwrap() as usize;
        assert_eq!(range_bytes, &bytes[start..start + size as usize]);
    }
    kani::cover!(
        result.is_some() && size == 16,
        "the entire image range is read"
    );
    kani::cover!(
        offset < slice_offset && result.is_none(),
        "an address below the base is rejected"
    );
    kani::cover!(
        offset == u64::MAX && result.is_none(),
        "a maximal address is rejected"
    );
}
