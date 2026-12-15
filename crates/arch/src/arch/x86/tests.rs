#[test]
fn vector_slots_are_distinct_and_invert() {
    let mut seen = std::collections::BTreeSet::new();
    for number in 0..32 {
        for part in 0..8 {
            let slot = super::vector_slot(number, part).expect("a slot");
            assert!((super::XMM0..super::K0).contains(&slot));
            assert!(seen.insert(slot));
            assert_eq!(super::vector_part(slot), Some((number, part)));
        }
    }
    assert_eq!(seen.len(), usize::from(super::K0 - super::XMM0));
    assert_eq!(super::vector_slot(32, 0), None);
    assert_eq!(super::vector_slot(0, 8), None);
    for number in 0..16 {
        let low = super::vector_slot(number, 0).expect("a slot");
        assert_eq!(
            super::upper(low),
            super::vector_slot(number, 2).expect("a slot")
        );
    }
}
