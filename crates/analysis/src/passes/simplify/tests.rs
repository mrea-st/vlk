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
fn a_store_of_the_lower_word_drops_the_one_joined_above_it() {
    let low = Expr::bin(BinOp::And, Expr::reg(3, 64), Expr::Const(0xffff_ffff));
    let stored = |shift, width| {
        let high = Expr::bin(BinOp::Shl, Expr::reg(7, 64), Expr::Const(shift));
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            vec![Stmt::Store {
                addr: Expr::Const(0x1000),
                value: Expr::bin(BinOp::Or, low.clone(), high),
                width,
                at: None,
            }],
        );
        simplify(&mut ir);
        let Stmt::Store { value, .. } = &ir.blocks[0].stmts[0] else {
            panic!("a store");
        };
        value.clone()
    };
    assert_eq!(stored(32, 4), Expr::reg(3, 64));
    assert!(matches!(stored(32, 8), Expr::Bin { op: BinOp::Or, .. }));
    assert!(matches!(stored(31, 4), Expr::Bin { op: BinOp::Or, .. }));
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

/// `sub $-0x80, %rax` adds 0x80.
#[test]
fn subtracting_a_negative_constant_adds_its_magnitude() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Ret {
            value: Expr::bin(
                BinOp::Sub,
                Expr::reg(7, 64),
                Expr::Const(0x80u64.wrapping_neg()),
            ),
            at: None,
        }],
    );

    simplify(&mut ir);

    let Stmt::Ret { value, .. } = &ir.blocks[0].stmts[0] else {
        panic!("the return stays");
    };
    let expected = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::Const(0x80));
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

fn word_load_from(base: u16, offset: u64) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(base, 64),
            Expr::Const(offset),
        )),
        width: 4,
        signed: false,
    }
}

fn joined_words(low: Expr, high: Expr) -> Expr {
    Expr::bin(BinOp::Or, low, Expr::bin(BinOp::Shl, high, Expr::Const(32)))
}

/// A big-endian target holds the high word first; there only words on the
/// stack, which the printed C keeps in variables, join.
#[test]
fn loads_of_adjacent_words_become_one_load_in_the_target_byte_order() {
    for (base, low, high, big_endian, joined) in [
        (13, 8, 12, false, true),
        (13, 8, 16, false, false),
        (13, 12, 8, false, false),
        (4, 8, 12, false, true),
        (13, 8, 12, true, false),
        (13, 12, 8, true, true),
        (4, 12, 8, true, false),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            vec![Stmt::Ret {
                value: joined_words(word_load_from(base, low), word_load_from(base, high)),
                at: None,
            }],
        );
        ir.big_endian = big_endian;
        super::join_words(&mut ir);
        let expected = if joined {
            Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(8))),
                width: 8,
                signed: false,
            }
        } else {
            joined_words(word_load_from(base, low), word_load_from(base, high))
        };
        assert!(
            matches!(&ir.blocks[0].stmts[0], Stmt::Ret { value, .. } if *value == expected),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn the_words_of_a_result_returned_in_memory_join_on_a_big_endian_target() {
    use vlk_types::types::{
        AbiLocation, AbiProfile, CType, DeclaredSignature, Passing, SignatureAbi, ValueAbi,
    };
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let store = |base, offset, value| Stmt::Store {
        addr: Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::Const(offset)),
        value,
        width: 4,
        at: None,
    };
    // r4 holds the address r0 brought; r5 is another pointer.
    let stores = |ir: &mut FunctionIr, base| {
        let whole = Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::reg(7, 64));
        ir.blocks[0].stmts = vec![
            assign(4, Expr::reg(0, 64)),
            store(
                base,
                8,
                Expr::bin(BinOp::Shr, whole.clone(), Expr::Const(32)),
            ),
            store(base, 12, whole),
        ];
        super::join_words(ir);
        ir.blocks[0].stmts.len() - 1
    };
    let mut ir = FunctionIr::single_block(Isa::Arm32, Vec::new());
    ir.big_endian = true;
    assert_eq!(stores(&mut ir, 4), 2);
    ir.declared_signature = Some(DeclaredSignature {
        params: Vec::new(),
        ret: CType::Named("struct d3".to_owned()),
        variadic: false,
        abi: Ok(SignatureAbi {
            profile: AbiProfile::Aapcs32,
            arguments: Vec::new(),
            result: Some(ValueAbi {
                aggregate: true,
                size: 24,
                alignment: 8,
                defined_bits: vec![(0, 192)],
                passing: Passing::Indirect {
                    pointer: AbiLocation::Register(0),
                    returned_pointer: None,
                },
            }),
        }),
    });
    assert_eq!(stores(&mut ir, 4), 1);
    assert_eq!(stores(&mut ir, 0), 1);
    assert_eq!(stores(&mut ir, 5), 2);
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
            vec![store(12, Expr::reg(4, 64)), store(8, Expr::reg(1, 32))],
            true,
            true,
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

#[test]
fn a_word_of_a_register_holding_two_joined_words_reads_as_that_word() {
    let word = |index| {
        Expr::bin(
            BinOp::And,
            Expr::reg(index, 64),
            Expr::constant(0xffff_ffff),
        )
    };
    let joined = |low: Expr, high: Expr| {
        Expr::bin(
            BinOp::Or,
            low,
            Expr::bin(BinOp::Shl, high, Expr::constant(32)),
        )
    };
    let assign = |index, value| Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    };
    let reads = Expr::bin(
        BinOp::Add,
        Expr::bin(
            BinOp::Mul,
            Expr::bin(BinOp::And, Expr::reg(64, 64), Expr::constant(0xffff_ffff)),
            Expr::reg(64, 32),
        ),
        Expr::bin(BinOp::Shr, Expr::reg(64, 64), Expr::constant(32)),
    );
    let ret = |value| Stmt::Ret { value, at: None };
    let cases = [
        // Both words read apart.
        (
            vec![assign(64, joined(word(1), word(2))), ret(reads.clone())],
            Some(Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Mul, word(1), word(1)),
                word(2),
            )),
        ),
        // A high word wider than 32 bits keeps only its low word.
        (
            vec![
                assign(64, joined(word(1), Expr::reg(2, 64))),
                ret(Expr::bin(BinOp::Shr, Expr::reg(64, 64), Expr::constant(32))),
            ],
            Some(word(2)),
        ),
        // A constant gives either word, and a mask keeps what it keeps of
        // each; a loaded word moves to its reads while memory stays.
        (
            vec![
                assign(
                    64,
                    Expr::bin(BinOp::Or, Expr::constant(0x4000_0000_0000_0000), word(1)),
                ),
                ret(Expr::bin(BinOp::Shr, Expr::reg(64, 64), Expr::constant(32))),
            ],
            Some(Expr::constant(0x4000_0000)),
        ),
        (
            vec![
                assign(
                    64,
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Shl, word(2), Expr::constant(32)),
                            Expr::constant(0xffff_ffff_0000_0000),
                        ),
                        Expr::Load {
                            addr: Box::new(Expr::reg(13, 64)),
                            width: 4,
                            signed: false,
                        },
                    ),
                ),
                assign(3, Expr::constant(1)),
                ret(reads.clone()),
            ],
            Some(Expr::bin(
                BinOp::Add,
                Expr::bin(
                    BinOp::Mul,
                    Expr::Load {
                        addr: Box::new(Expr::reg(13, 64)),
                        width: 4,
                        signed: false,
                    },
                    Expr::Load {
                        addr: Box::new(Expr::reg(13, 64)),
                        width: 4,
                        signed: false,
                    },
                ),
                word(2),
            )),
        ),
        // A store between leaves a loaded word alone.
        (
            vec![
                assign(
                    64,
                    joined(
                        Expr::Load {
                            addr: Box::new(Expr::reg(13, 64)),
                            width: 4,
                            signed: false,
                        },
                        word(2),
                    ),
                ),
                Stmt::Store {
                    addr: Expr::reg(13, 64),
                    value: Expr::constant(0),
                    width: 4,
                    at: None,
                },
                ret(reads.clone()),
            ],
            None,
        ),
        // A low word that may be wider leaves the reads alone.
        (
            vec![
                assign(64, joined(Expr::reg(1, 64), word(2))),
                ret(reads.clone()),
            ],
            None,
        ),
        // So does a write of a word's source in between.
        (
            vec![
                assign(64, joined(word(1), word(2))),
                assign(1, Expr::constant(5)),
                ret(reads),
            ],
            None,
        ),
    ];
    let mut proofs = vlk_smt::smt::Proofs::default();
    for (position, (stmts, expected)) in cases.into_iter().enumerate() {
        let mut ir = FunctionIr::single_block(Isa::Arm32, stmts);
        let before = ir.clone();
        simplify(&mut ir);
        let Some(Stmt::Ret { value, .. }) = ir.blocks[0].stmts.last() else {
            panic!("{}", ir.render());
        };
        match expected {
            Some(expected) => assert_eq!(*value, expected, "{}", ir.render()),
            None => {
                let mut read = rustc_hash::FxHashSet::default();
                vlk_ir::ir::visit::expr_reads(value, &mut read);
                assert!(read.contains(&64), "{}", ir.render());
            }
        }
        if vlk_smt::smt::Proofs::available() {
            proofs.function(format!("joined words/{position}"), &before, &ir);
        }
    }
    proofs.check();
}

#[test]
fn comparisons_of_shifted_values_with_zero_test_the_bits_before_the_shift() {
    use super::shifted_bits_test;
    use vlk_ir::ir::Cond;
    use vlk_ir::ir::semantics::{mask, operand_width};
    use vlk_smt::smt::{self, Proofs};
    let available = Proofs::available();
    let mut proofs = Proofs::default();
    let mut rewritten = 0;
    for bits in [8u8, 16, 32, 64] {
        let viewed = Expr::Bin {
            op: BinOp::And,
            lhs: Box::new(Expr::reg(0, 64)),
            rhs: Box::new(Expr::constant(mask(u32::from(bits)))),
        };
        for value in [Expr::reg(0, bits), Expr::reg(0, 64), viewed] {
            for op in [BinOp::Shl, BinOp::Shr] {
                for count in [1, 3, u64::from(bits) - 1, u64::from(bits), 63] {
                    let shifted = Expr::Bin {
                        op,
                        lhs: Box::new(value.clone()),
                        rhs: Box::new(Expr::constant(count)),
                    };
                    let masks = [
                        None,
                        Some(mask(u32::from(bits))),
                        Some(0x0ff0_0f0f_f0f0_ff00),
                        Some(1),
                        Some(0x10),
                    ];
                    for kept in masks {
                        let lhs = match kept {
                            None => shifted.clone(),
                            Some(kept) => Expr::Bin {
                                op: BinOp::And,
                                lhs: Box::new(shifted.clone()),
                                rhs: Box::new(Expr::constant(kept)),
                            },
                        };
                        let zero = Expr::constant(0);
                        for cond in [Cond::Lt, Cond::Ge, Cond::Eq, Cond::Ne, Cond::Gt] {
                            let Some((tested, masked)) = shifted_bits_test(cond, &lhs, &zero)
                            else {
                                continue;
                            };
                            rewritten += 1;
                            assert!(matches!(tested, Cond::Eq | Cond::Ne));
                            assert!(
                                matches!(&masked, Expr::Bin { op: BinOp::And, lhs, .. }
                                    if !matches!(lhs.as_ref(), Expr::Bin { op: BinOp::Shl | BinOp::Shr, .. })),
                                "{lhs:?} -> {masked:?}"
                            );
                            if !available {
                                continue;
                            }
                            let name = format!(
                                "shifted bits/{bits}/{value:?}/{op:?}/{count}/{kept:?}/{cond:?}"
                            );
                            let before = smt::condition(
                                cond,
                                &smt::term(&lhs),
                                &smt::term(&zero),
                                operand_width(&lhs, &zero),
                            );
                            let after = smt::condition(
                                tested,
                                &smt::term(&masked),
                                &smt::term(&zero),
                                operand_width(&masked, &zero),
                            );
                            proofs.predicate(name.clone(), &before, &after);
                            proofs.counterexample(
                                name,
                                &before,
                                &smt::condition(
                                    tested.invert(),
                                    &smt::term(&masked),
                                    &smt::term(&zero),
                                    operand_width(&masked, &zero),
                                ),
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(rewritten > 100, "{rewritten}");
    proofs.check();
}

#[test]
fn a_branch_on_the_sign_of_a_left_shift_tests_one_bit() {
    use vlk_ir::ir::Cond;
    // The N flag of `lsls r3, r1, #23` reads bit 8 of r1, and its Z flag the low nine bits.
    for (cond, tested, bit) in [
        (Cond::Lt, Cond::Ne, 0x100),
        (Cond::Ge, Cond::Eq, 0x100),
        (Cond::Eq, Cond::Eq, 0x1ff),
        (Cond::Ne, Cond::Ne, 0x1ff),
    ] {
        let shifted = Expr::Bin {
            op: BinOp::And,
            lhs: Box::new(Expr::Bin {
                op: BinOp::Shl,
                lhs: Box::new(Expr::reg(1, 64)),
                rhs: Box::new(Expr::constant(23)),
            }),
            rhs: Box::new(Expr::constant(0xffff_ffff)),
        };
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            vec![Stmt::Brif {
                cond,
                lhs: shifted,
                rhs: Expr::constant(0),
                target: 0x100,
                at: None,
            }],
        );
        simplify(&mut ir);
        let Stmt::Brif { cond, lhs, rhs, .. } = &ir.blocks[0].stmts[0] else {
            panic!("{}", ir.render());
        };
        assert_eq!(*cond, tested, "{}", ir.render());
        assert_eq!(
            *lhs,
            Expr::bin(BinOp::And, Expr::reg(1, 32), Expr::constant(bit)),
            "{}",
            ir.render()
        );
        assert_eq!(*rhs, Expr::constant(0));
    }
}

#[test]
fn a_select_on_a_shifted_bit_tests_it_in_place() {
    // `(x >> 9 & 1) != 0 ? 3 : 5` tests bit 9 of x.
    let select = Expr::Select {
        cond: vlk_ir::ir::Cond::Ne,
        lhs: Box::new(Expr::Bin {
            op: BinOp::And,
            lhs: Box::new(Expr::Bin {
                op: BinOp::Shr,
                lhs: Box::new(Expr::reg(0, 32)),
                rhs: Box::new(Expr::constant(9)),
            }),
            rhs: Box::new(Expr::constant(1)),
        }),
        rhs: Box::new(Expr::constant(0)),
        then: Box::new(Expr::constant(3)),
        els: Box::new(Expr::constant(5)),
    };
    let mut ir = FunctionIr::single_block(
        Isa::Arm32,
        vec![Stmt::Ret {
            value: select,
            at: None,
        }],
    );
    let before = ir.clone();
    simplify(&mut ir);
    let Stmt::Ret {
        value: Expr::Select { lhs, .. },
        ..
    } = &ir.blocks[0].stmts[0]
    else {
        panic!("{}", ir.render());
    };
    assert_eq!(
        **lhs,
        Expr::bin(BinOp::And, Expr::reg(0, 32), Expr::constant(0x200)),
        "{}",
        ir.render()
    );
    if vlk_smt::smt::Proofs::available() {
        let mut proofs = vlk_smt::smt::Proofs::default();
        proofs.function("shifted bit select".to_owned(), &before, &ir);
        proofs.check();
    }
}

#[test]
fn a_multiply_by_a_magic_number_and_a_shift_is_a_division() {
    // (magic, shift, divisor) as compilers divide an unsigned 32-bit value,
    // and a multiplier one off the magic number for 3, which divides no value
    // exactly.
    let value = Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::Const(0xffff_ffff));
    for (magic, shift, divisor) in [
        (0xaaaa_aaab, 33, Some(3)),
        (0xcccc_cccd, 35, Some(10)),
        (6_700_417, 32, Some(641)),
        (0xaaaa_aaac, 33, None),
    ] {
        let before = Expr::bin(
            BinOp::Shr,
            Expr::bin(BinOp::Mul, value.clone(), Expr::Const(magic)),
            Expr::Const(shift),
        );
        let after = super::algebraic(before.clone());
        let divided = Expr::bin(
            BinOp::DivU,
            value.clone(),
            Expr::Const(divisor.unwrap_or(0)),
        );
        assert_eq!(
            after == divided,
            divisor.is_some(),
            "{magic:#x} >> {shift}: {after:?}"
        );
        for x in [
            0u64,
            1,
            2,
            640,
            641,
            0x7fff_ffff,
            0xffff_fffe,
            0xffff_ffff,
            u64::MAX,
        ] {
            let run = |expr: &Expr| vlk_ir::ir::semantics::evaluate(expr, &|_| Some(x));
            assert_eq!(run(&after), run(&before), "{magic:#x} >> {shift} at {x:#x}");
        }
    }
}

#[test]
fn a_byte_written_into_an_undefined_register_keeps_its_value() {
    use vlk_ir::ir::Operation;
    let undefined = || Expr::apply(Operation::Undefined, Vec::new());
    let mask = |value: Expr, mask: u64| Expr::Bin {
        op: BinOp::And,
        lhs: Box::new(value),
        rhs: Box::new(Expr::Const(mask)),
    };
    // A byte write into a register a call left undefined: the byte is known.
    let written = Expr::Bin {
        op: BinOp::Or,
        lhs: Box::new(mask(undefined(), !0xff)),
        rhs: Box::new(Expr::Const(0)),
    };
    let read = mask(written, 0xff);
    assert_eq!(super::algebraic(super::algebraic(read)), Expr::Const(0));
    assert_eq!(super::algebraic(mask(undefined(), !0xff)), Expr::Const(0));
    assert_eq!(super::algebraic(mask(undefined(), 0xff00)), Expr::Const(0));
    // Masked to its low bits it stays undefined.
    for low in [0xff, 0xffff_ffff, u64::MAX] {
        assert_eq!(super::algebraic(mask(undefined(), low)), undefined());
    }
}

#[test]
fn a_store_of_what_its_stack_bytes_hold_goes() {
    let sp = vlk_arch::arch::stack_pointer(Isa::Arm32);
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset));
    let load = |addr: Expr, width| Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    };
    let store = |addr: Expr, value, width| Stmt::Store {
        addr,
        value,
        width,
        at: None,
    };
    let kept = vec![
        // Other bytes, a narrower read, or memory not on the stack.
        store(at(4), load(at(0), 4), 4),
        store(at(0), load(at(0), 2), 4),
        store(Expr::reg(1, 64), load(Expr::reg(1, 64), 4), 4),
    ];
    let mut stmts = vec![
        store(Expr::reg(sp, 64), load(Expr::reg(sp, 64), 4), 4),
        store(at(8), load(at(8), 8), 8),
    ];
    stmts.extend(kept.iter().cloned());
    let mut ir = FunctionIr::single_block(Isa::Arm32, stmts);
    simplify(&mut ir);
    assert_eq!(ir.blocks[0].stmts, kept);
}

#[test]
fn a_double_made_of_an_integer_word_is_the_integer_converted() {
    use vlk_ir::ir::Operation;
    use vlk_types::types::Precision;
    let flipped = |value: Expr| Expr::bin(BinOp::Xor, value, Expr::Const(0x8000_0000));
    let low = |value: Expr| Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff));
    let x = Expr::reg(3, 32);
    let wide = Expr::reg(4, 64);
    let (two_52, signed_bias) = (0x4330_0000_0000_0000, 0x4330_0000_8000_0000);
    for (word, high, bias, expected) in [
        (x.clone(), 0x4330_0000, two_52, Some((false, x.clone()))),
        (
            flipped(x.clone()),
            0x4330_0000,
            signed_bias,
            Some((true, x.clone())),
        ),
        (
            low(flipped(wide.clone())),
            0x4330_0000,
            signed_bias,
            Some((true, wide.clone())),
        ),
        // Where the word was set with the sign flipped, it is flipped back;
        // other constants leave another value.
        (
            x.clone(),
            0x4330_0000,
            signed_bias,
            Some((true, flipped(x.clone()))),
        ),
        (x.clone(), 0x4340_0000, two_52, None),
        (x, 0x4330_0000, two_52 + 1, None),
        (wide, 0x4330_0000, two_52, None),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::PowerPc,
            vec![Stmt::Ret {
                value: Expr::apply(
                    Operation::FloatSub(Precision::Double),
                    vec![joined_words(word, Expr::Const(high)), Expr::Const(bias)],
                ),
                at: None,
            }],
        );
        let before = ir.clone();
        simplify(&mut ir);
        let Stmt::Ret { value, .. } = &ir.blocks[0].stmts[0] else {
            panic!("return");
        };
        let conversion = |signed| Operation::IntToFloat {
            signed,
            bits: 32,
            to: Precision::Double,
        };
        match expected {
            Some((signed, from)) => {
                assert_eq!(*value, Expr::apply(conversion(signed), vec![from]));
            }
            None => assert!(!ir.render().contains("int"), "{}", ir.render()),
        }
        for word in [0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 0x1234_5678] {
            let registers = [(3, word), (4, word | 0xabcd << 32)];
            let run = |ir: &FunctionIr| {
                vlk_eval::eval::run(
                    ir,
                    &vlk_eval::eval::Setup {
                        seed: 1,
                        convention: vlk_eval::eval::Convention {
                            arguments: &[],
                            clobbered: &[],
                        },
                        registers: &registers,
                        memory: &[],
                        step_limit: 8,
                    },
                )
            };
            let (
                vlk_eval::eval::Outcome::Return { value: a, .. },
                vlk_eval::eval::Outcome::Return { value: b, .. },
            ) = (run(&before), run(&ir))
            else {
                panic!("return");
            };
            assert_eq!(a, b, "{word:x}");
        }
    }
}

#[test]
fn flips_by_constants_are_one_flip() {
    let x = Expr::reg(3, 64);
    let flip = |value: Expr, bits: u64| Expr::Bin {
        op: BinOp::Xor,
        lhs: Box::new(value),
        rhs: Box::new(Expr::Const(bits)),
    };
    for (value, expected) in [
        (flip(flip(x.clone(), 0x8000_0000), 0x8000_0000), x.clone()),
        (flip(flip(x.clone(), 0xff), 0x0f), flip(x.clone(), 0xf0)),
        (flip(flip(flip(x.clone(), 1), 2), 3), x.clone()),
        (
            flip(Expr::bin(BinOp::Add, x.clone(), Expr::Const(1)), 1),
            flip(Expr::bin(BinOp::Add, x, Expr::Const(1)), 1),
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::PowerPc, vec![Stmt::Ret { value, at: None }]);
        simplify(&mut ir);
        let Stmt::Ret { value, .. } = &ir.blocks[0].stmts[0] else {
            panic!("return");
        };
        assert_eq!(*value, expected);
    }
}

#[test]
fn sums_of_multiples_of_one_term_are_its_multiple() {
    let word = |expr| Expr::bin(BinOp::And, expr, Expr::constant(0xffff_ffff));
    let shl = |expr, by| Expr::bin(BinOp::Shl, expr, Expr::constant(by));
    let times = |expr, by| Expr::bin(BinOp::Mul, expr, Expr::constant(by));
    let add = |a, b| Expr::bin(BinOp::Add, a, b);
    let sub = |a, b| Expr::bin(BinOp::Sub, a, b);
    let load = |width| Expr::Load {
        addr: Box::new(Expr::reg(29, 64)),
        width,
        signed: false,
    };
    let simplified = |value: Expr| {
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::Mips32,
            vec![Stmt::Ret { value, at: None }],
        );
        super::simplify(&mut ir);
        let Stmt::Ret { value, .. } = ir.blocks[0].stmts.pop().unwrap() else {
            panic!("return remains");
        };
        value
    };
    let sum = add(Expr::reg(4, 64), Expr::reg(5, 64));
    for x in [
        Expr::reg(4, 32),
        Expr::reg(4, 64),
        word(Expr::reg(4, 64)),
        sum,
    ] {
        assert_eq!(
            simplified(add(shl(x.clone(), 2), x.clone())),
            times(x.clone(), 5)
        );
        assert_eq!(
            simplified(sub(shl(x.clone(), 3), x.clone())),
            times(x.clone(), 7)
        );
        let eleven = add(shl(x.clone(), 3), add(shl(x.clone(), 1), x.clone()));
        assert_eq!(simplified(eleven), times(x.clone(), 11));
    }
    // Each step wrapped to 32 bits, deep inside a sum only the low word of
    // which is read.
    for x in [Expr::reg(4, 32), Expr::reg(4, 64)] {
        let eleven = add(
            word(shl(x.clone(), 3)),
            word(add(word(shl(x.clone(), 1)), x.clone())),
        );
        assert_eq!(simplified(word(eleven.clone())), word(times(x.clone(), 11)));
        assert_eq!(
            simplified(word(add(add(eleven, Expr::reg(5, 32)), Expr::reg(6, 32)))),
            word(add(add(times(x, 11), Expr::reg(5, 32)), Expr::reg(6, 32)))
        );
    }
    // The bits a wrapped shift drops count where the sum is read whole.
    let kept = add(word(shl(Expr::reg(4, 32), 2)), Expr::reg(4, 32));
    assert_eq!(simplified(kept.clone()), kept);
    // Different terms stay as they are, and so does each load, which may be
    // volatile.
    for other in [
        add(shl(Expr::reg(4, 64), 2), Expr::reg(5, 64)),
        word(add(shl(load(4), 2), load(2))),
        add(load(4), load(4)),
        sub(shl(load(4), 3), load(4)),
    ] {
        assert_eq!(simplified(other.clone()), other);
    }
}
