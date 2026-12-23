#[test]
fn a_sequence_from_zero_starts_as_the_reference_one() {
    let mut state = 0;
    assert_eq!(super::next(&mut state), 0xe220_a839_7b1d_cdaf);
    assert_eq!(super::next(&mut state), 0x6e78_9e6a_a1b9_65f4);
}
