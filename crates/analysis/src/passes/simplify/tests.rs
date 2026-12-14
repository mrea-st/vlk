use super::simplify;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt};

#[test]
fn result_groups_keep_every_value_when_their_children_fold() {
    use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Stmt};
    for last in [2, 3] {
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![Stmt::Ret {
                value: Expr::apply(
                    Operation::Results,
                    vec![
                        Expr::Const(7),
                        Expr::Bin {
                            op: BinOp::Add,
                            lhs: Box::new(Expr::Const(last)),
                            rhs: Box::new(Expr::Const(4)),
                        },
                    ],
                ),
                at: None,
            }],
        );
        simplify(&mut ir);
        assert!(
            matches!(
                &ir.blocks[0].stmts[0],
                Stmt::Ret { value: Expr::Apply { op: Operation::Results, args }, .. }
                    if *args == vec![Expr::Const(7), Expr::Const(last + 4)]
            ),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn stores_discard_preserved_register_bits_outside_the_access() {
    for width in [1, 2, 4, 8] {
        let low = vlk_ir::ir::semantics::mask(u32::from(width) * 8);
        for overlap in [false, true] {
            for reversed in [false, true] {
                let preserved = Expr::bin(
                    BinOp::And,
                    Expr::reg(3, 64),
                    Expr::Const(!low | u64::from(overlap)),
                );
                let incoming = Expr::reg(7, 64);
                let value = if reversed {
                    Expr::bin(BinOp::Or, incoming, preserved)
                } else {
                    Expr::bin(BinOp::Or, preserved, incoming)
                };
                let original = FunctionIr::single_block(
                    Isa::X86_64,
                    vec![
                        Stmt::Store {
                            addr: Expr::Const(0x1000),
                            value,
                            width,
                            at: None,
                        },
                        Stmt::Ret {
                            value: Expr::Load {
                                addr: Box::new(Expr::Const(0x1000)),
                                width,
                                signed: false,
                            },
                            at: None,
                        },
                    ],
                );
                let mut simplified = original.clone();
                simplify(&mut simplified);
                let Stmt::Store { value, .. } = &simplified.blocks[0].stmts[0] else {
                    panic!("the store remains");
                };
                let mut reads = rustc_hash::FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut reads);
                assert_eq!(
                    reads.contains(&3),
                    overlap,
                    "{width} {overlap} {reversed}: {}",
                    simplified.render()
                );
                for seed in 0..16 {
                    let setup = vlk_eval::eval::Setup {
                        seed,
                        convention: vlk_eval::eval::Convention {
                            arguments: &[],
                            clobbered: &[],
                        },
                        registers: &[],
                        memory: &[],
                        step_limit: 16,
                    };
                    assert_eq!(
                        vlk_eval::eval::run(&original, &setup),
                        vlk_eval::eval::run(&simplified, &setup),
                        "{width} {overlap} {reversed} {seed}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_store_does_not_discard_a_real_wide_load_of_preserved_bits() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Store {
            addr: Expr::Const(0x1000),
            width: 1,
            value: Expr::bin(
                BinOp::Or,
                Expr::bin(
                    BinOp::And,
                    Expr::Load {
                        addr: Box::new(Expr::Const(0x2000)),
                        width: 8,
                        signed: false,
                    },
                    Expr::Const(!0xff),
                ),
                Expr::reg(7, 64),
            ),
            at: None,
        }],
    );
    simplify(&mut ir);
    let Stmt::Store { value, .. } = &ir.blocks[0].stmts[0] else {
        panic!("the store remains");
    };
    let Expr::Bin {
        op: BinOp::Or, lhs, ..
    } = value
    else {
        panic!("the real load remains in its merge");
    };
    let Expr::Bin {
        op: BinOp::And,
        lhs,
        ..
    } = lhs.as_ref()
    else {
        panic!("the real load keeps its mask");
    };
    assert!(matches!(lhs.as_ref(), Expr::Load { width: 8, .. }));
}

#[test]
fn a_mask_drops_the_bits_a_partial_write_kept() {
    // ((rcx & ~0xff) | v) & 0xff is v & 0xff.
    let value = Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(0xff));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Ret {
            value: Expr::bin(
                BinOp::And,
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::Const(!0xff)),
                    value,
                ),
                Expr::Const(0xff),
            ),
            at: None,
        }],
    );

    simplify(&mut ir);

    let Stmt::Ret {
        value: simplified, ..
    } = &ir.blocks[0].stmts[0]
    else {
        panic!("the return stays");
    };
    let mut reads = rustc_hash::FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(simplified, &mut reads);
    assert!(!reads.contains(&1), "{}", ir.render());
}

#[test]
fn folds_an_offset_from_a_subtracted_base() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![Stmt::Ret {
            value: Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::Const(0x20)),
                Expr::Const(8),
            ),
            at: None,
        }],
    );

    simplify(&mut ir);

    let Stmt::Ret { value, .. } = &ir.blocks[0].stmts[0] else {
        panic!("the return stays");
    };
    let expected = Expr::bin(
        BinOp::Add,
        Expr::reg(31, 64),
        Expr::Const(0x18u64.wrapping_neg()),
    );
    assert_eq!(*value, expected, "{}", ir.render());
}

#[test]
fn a_narrow_read_of_a_constant_keeps_its_low_bits() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::Assign {
                dest: RegRef {
                    index: 8,
                    width: 64,
                },
                value: Expr::Const(0x1_0000_0001),
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(8, 32),
                at: None,
            },
        ],
    );

    simplify(&mut ir);

    assert!(
        matches!(
            ir.blocks[0].stmts[1],
            Stmt::Ret {
                value: Expr::Const(1),
                ..
            }
        ),
        "{}",
        ir.render()
    );
}

#[test]
fn folds_constant_register_uses() {
    let x10 = RegRef {
        index: 10,
        width: 64,
    };
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::Assign {
                dest: x10,
                value: Expr::Const(0x5556),
                at: None,
            },
            Stmt::Assign {
                dest: x10,
                value: Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, Expr::reg(10, 64), Expr::Const(0xffff_ffff)),
                    Expr::Const(0x5555_0000),
                ),
                at: None,
            },
            Stmt::Ret {
                value: Expr::reg(10, 64),
                at: None,
            },
        ],
    );

    simplify(&mut ir);

    let rendered = ir.render();
    assert!(rendered.contains("ret #0x55555556"), "{rendered}");
}

fn word_load(offset: u64) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(13, 64),
            Expr::Const(offset),
        )),
        width: 4,
        signed: false,
    }
}

fn joined_words(low: Expr, high: Expr) -> Expr {
    Expr::bin(BinOp::Or, low, Expr::bin(BinOp::Shl, high, Expr::Const(32)))
}

#[test]
fn loads_of_adjacent_words_become_one_load_on_a_little_endian_target() {
    for (low, high, big_endian, joined) in [
        (8, 12, false, true),
        (8, 16, false, false),
        (12, 8, false, false),
        (8, 12, true, false),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            vec![Stmt::Ret {
                value: joined_words(word_load(low), word_load(high)),
                at: None,
            }],
        );
        ir.big_endian = big_endian;
        super::join_words(&mut ir);
        let expected = if joined {
            Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(13, 64), Expr::Const(8))),
                width: 8,
                signed: false,
            }
        } else {
            joined_words(word_load(low), word_load(high))
        };
        assert!(
            matches!(&ir.blocks[0].stmts[0], Stmt::Ret { value, .. } if *value == expected),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn adjacent_stores_of_the_words_of_one_value_become_one_store() {
    let address = |offset| Expr::bin(BinOp::Add, Expr::reg(13, 64), Expr::Const(offset));
    let store = |offset, value| Stmt::Store {
        addr: address(offset),
        value,
        width: 4,
        at: None,
    };
    let high = Stmt::Assign {
        dest: RegRef {
            index: 1,
            width: 32,
        },
        value: Expr::bin(BinOp::Shr, Expr::reg(4, 64), Expr::Const(32)),
        at: None,
    };
    for (stores, big_endian, joined) in [
        (
            vec![store(8, Expr::reg(4, 64)), store(12, Expr::reg(1, 32))],
            false,
            true,
        ),
        (
            vec![store(12, Expr::reg(1, 32)), store(8, Expr::reg(4, 64))],
            false,
            true,
        ),
        (
            vec![store(8, Expr::reg(1, 32)), store(12, Expr::reg(4, 64))],
            false,
            false,
        ),
        (
            vec![store(8, Expr::reg(4, 64)), store(16, Expr::reg(1, 32))],
            false,
            false,
        ),
        (
            vec![store(8, Expr::reg(4, 64)), store(12, Expr::reg(1, 32))],
            true,
            false,
        ),
        (
            vec![store(8, Expr::Const(0)), store(12, Expr::Const(0))],
            false,
            false,
        ),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            [
                vec![high.clone()],
                stores,
                vec![Stmt::Ret {
                    value: Expr::Const(0),
                    at: None,
                }],
            ]
            .concat(),
        );
        ir.big_endian = big_endian;
        super::join_words(&mut ir);
        let wide: Vec<_> = ir.blocks[0]
            .stmts
            .iter()
            .filter(|stmt| matches!(stmt, Stmt::Store { .. }))
            .collect();
        if joined {
            assert!(
                matches!(wide.as_slice(), [Stmt::Store { addr, value, width: 8, .. }]
                    if *addr == address(8) && *value == Expr::reg(4, 64)),
                "{}",
                ir.render()
            );
        } else {
            assert_eq!(wide.len(), 2, "{}", ir.render());
        }
    }
}
