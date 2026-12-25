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

#[test]
fn a_block_added_at_the_entry_starts_where_no_branch_leads() {
    use crate::ir::{Block, Cond, Expr, FunctionIr, Stmt};
    // It leads back to itself, and to code outside the function.
    let back = |target| Stmt::brif(Cond::Ne, Expr::reg(1, 64), Expr::number(0), target);
    let mut ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, vec![back(1)]);
    ir.code.blocks.push(Block {
        start: 4,
        stmts: vec![back(0)],
    });
    ir.entry_statements();
    assert_eq!(ir.code.blocks.len(), 3);
    assert_ne!(ir.code.blocks[0].start, 1);
}
