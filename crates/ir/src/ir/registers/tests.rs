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

#[test]
fn registers_without_32_bit_names_read_as_casts() {
    use vlk_base::target::Isa;
    assert_eq!(super::reg_name(Isa::X86_64, 9, 32), "r9d");
    assert_eq!(super::reg_name(Isa::X86_64, 20, 32), "(uint32_t)xmm1");
}
