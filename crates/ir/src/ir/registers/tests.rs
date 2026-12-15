use vlk_types::types::Registers;

#[test]
fn iterates_set_bits_in_order() {
    assert!(Registers::default().iter().next().is_none());
    let mut registers = Registers::default();
    for index in [127, 0, 64, 63, 127, 128, 300, 383, 384, u16::MAX] {
        registers.insert(index);
    }
    assert_eq!(
        registers.iter().collect::<Vec<_>>(),
        [0, 63, 64, 127, 128, 300, 383]
    );
    assert!(registers.contains(300) && !registers.contains(384));
}

#[test]
fn names_every_x86_vector_and_mask_slot() {
    use vlk_arch::arch::x86::{K0, ZMM_UPPER, ZMM16, vector_slot};
    let name = |slot| super::reg_name(vlk_base::target::Isa::X86_64, slot, 64);
    assert_eq!(name(vector_slot(0, 0).expect("a slot")), "xmm0");
    assert_eq!(name(vector_slot(15, 3).expect("a slot")), "ymm15_192");
    assert_eq!(name(ZMM_UPPER), "zmm0_256");
    assert_eq!(name(vector_slot(15, 7).expect("a slot")), "zmm15_448");
    assert_eq!(name(ZMM16), "xmm16");
    assert_eq!(name(ZMM16 + 1), "xmm16_hi");
    assert_eq!(name(vector_slot(31, 2).expect("a slot")), "ymm31_128");
    assert_eq!(name(vector_slot(31, 7).expect("a slot")), "zmm31_448");
    assert_eq!(name(K0), "k0");
    assert_eq!(name(K0 + 7), "k7");
}
