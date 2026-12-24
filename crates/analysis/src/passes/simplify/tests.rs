use super::simplify;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};

#[test]
fn result_groups_keep_every_value_when_their_children_fold() {
    use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, Stmt, StmtKind};
    for count in 1..=4 {
        let sum = |last| Expr::unfolded(BinOp::Add, Expr::number(last), Expr::number(4));
        let mut ir = FunctionIr::single_block(
            vlk_base::target::Isa::X86_64,
            vec![Stmt::ret(Expr::apply(
                Operation::Results,
                (0..count).map(sum).collect(),
            ))],
        );
        simplify(&mut ir);
        assert!(
            matches!(
                &ir.blocks[0].stmts[0].kind,
                StmtKind::Ret { value: Expr::Apply { op: Operation::Results, args }, .. }
                    if *args == (0..count).map(|last| Expr::number(last + 4)).collect::<Vec<_>>()
            ),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn a_shift_that_drops_what_an_extension_adds_shifts_the_value() {
    for (count, kept) in [(32, false), (31, true)] {
        let extended = Expr::SignExtend {
            value: Box::new(Expr::reg(0, 32)),
            width: 4,
        };
        let up = Expr::unfolded(BinOp::Shl, extended, Expr::number(count));
        let back = Expr::unfolded(BinOp::Shr, up, Expr::number(count));
        let mut ir = FunctionIr::single_block(Isa::RiscV64, vec![Stmt::ret(back.clone())]);
        simplify(&mut ir);
        let expected = if kept { back } else { Expr::reg(0, 32) };
        assert_eq!(ir.blocks[0].stmts[0], Stmt::ret(expected), "{count}");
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
                    Expr::number(!low | u64::from(overlap)),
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
                        Stmt::store(Expr::number(0x1000), value, width),
                        Stmt::ret(Expr::Load {
                            addr: Box::new(Expr::number(0x1000)),
                            width,
                            signed: false,
                        }),
                    ],
                );
                let mut simplified = original.clone();
                simplify(&mut simplified);
                let StmtKind::Store { value, .. } = &simplified.blocks[0].stmts[0].kind else {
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
        vec![Stmt {
            at: None,
            kind: StmtKind::Store {
                addr: Expr::number(0x1000),
                width: 1,
                value: Expr::bin(
                    BinOp::Or,
                    Expr::bin(
                        BinOp::And,
                        Expr::Load {
                            addr: Box::new(Expr::number(0x2000)),
                            width: 8,
                            signed: false,
                        },
                        Expr::number(!0xff),
                    ),
                    Expr::reg(7, 64),
                ),
            },
        }],
    );
    simplify(&mut ir);
    let StmtKind::Store { value, .. } = &ir.blocks[0].stmts[0].kind else {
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
    let low = Expr::bin(BinOp::And, Expr::reg(3, 64), Expr::number(0xffff_ffff));
    let stored = |shift, width| {
        let high = Expr::bin(BinOp::Shl, Expr::reg(7, 64), Expr::number(shift));
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            vec![Stmt::store(
                Expr::number(0x1000),
                Expr::bin(BinOp::Or, low.clone(), high),
                width,
            )],
        );
        simplify(&mut ir);
        let StmtKind::Store { value, .. } = &ir.blocks[0].stmts[0].kind else {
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
    let value = Expr::bin(BinOp::And, Expr::reg(7, 64), Expr::number(0xff));
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::bin(
            BinOp::And,
            Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(!0xff)),
                value,
            ),
            Expr::number(0xff),
        ))],
    );

    simplify(&mut ir);

    let StmtKind::Ret {
        value: simplified, ..
    } = &ir.blocks[0].stmts[0].kind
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
        vec![Stmt::ret(Expr::bin(
            BinOp::Add,
            Expr::bin(BinOp::Sub, Expr::reg(31, 64), Expr::number(0x20)),
            Expr::number(8),
        ))],
    );

    simplify(&mut ir);

    let StmtKind::Ret { value, .. } = &ir.blocks[0].stmts[0].kind else {
        panic!("the return stays");
    };
    let expected = Expr::bin(
        BinOp::Add,
        Expr::reg(31, 64),
        Expr::number(0x18u64.wrapping_neg()),
    );
    assert_eq!(*value, expected, "{}", ir.render());
}

/// `lea eax, [ebx + eax * 4]; sub eax, 0x10`, where ebx holds an address.
#[test]
fn folds_an_offset_from_a_table_with_the_address_of_the_table() {
    let element = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(4));
    let table = Expr::bin(BinOp::Add, Expr::address(0x345c), element.clone());
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::bin(BinOp::Sub, table, Expr::number(0x10)))],
    );

    simplify(&mut ir);

    let StmtKind::Ret { value, .. } = &ir.blocks[0].stmts[0].kind else {
        panic!("the return stays");
    };
    let expected = Expr::bin(BinOp::Add, Expr::address(0x344c), element);
    assert!(
        *value == expected && value.same_origins(&expected),
        "{}",
        ir.render()
    );
}

/// The same with `add eax, 0xfffffff0`, which leaves the low 32 bits.
#[test]
fn an_offset_that_wraps_in_a_word_moves_into_a_32_bit_address() {
    let element = Expr::bin(BinOp::Mul, Expr::reg(0, 64), Expr::number(4));
    let table = Expr::bin(BinOp::Add, Expr::address(0x345c), element.clone());
    let sum = Expr::bin(BinOp::Add, table, Expr::number(0xffff_fff0));
    let word = |expr| Expr::bin(BinOp::And, expr, Expr::number(super::WORD));
    let moved = word(Expr::bin(BinOp::Add, Expr::address(0x344c), element));
    for (value, expected) in [(word(sum.clone()), moved), (sum.clone(), sum)] {
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);

        simplify(&mut ir);

        let StmtKind::Ret { value, .. } = &ir.blocks[0].stmts[0].kind else {
            panic!("the return stays");
        };
        assert!(
            *value == expected && value.same_origins(&expected),
            "{}",
            ir.render()
        );
    }
}

/// `sub $-0x80, %rax` adds 0x80.
#[test]
fn subtracting_a_negative_constant_adds_its_magnitude() {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::ret(Expr::bin(
            BinOp::Sub,
            Expr::reg(7, 64),
            Expr::number(0x80u64.wrapping_neg()),
        ))],
    );

    simplify(&mut ir);

    let StmtKind::Ret { value, .. } = &ir.blocks[0].stmts[0].kind else {
        panic!("the return stays");
    };
    let expected = Expr::bin(BinOp::Add, Expr::reg(7, 64), Expr::number(0x80));
    assert_eq!(*value, expected, "{}", ir.render());
}

/// A write of the low byte keeps the rest of the register, which no caller reads.
#[test]
fn a_byte_is_returned_without_what_its_register_held() {
    let byte = Expr::Load {
        addr: Box::new(Expr::reg(6, 64)),
        width: 1,
        signed: false,
    };
    let above = Expr::bin(BinOp::And, Expr::reg(0, 64), Expr::number(!0xff));
    let mut ir = FunctionIr::single_block(
        Isa::I386,
        vec![Stmt::ret(Expr::bin(BinOp::Or, above, byte.clone()))],
    );
    ir.ret_type = vlk_types::types::CType::int(1, false);
    simplify(&mut ir);
    assert_eq!(ir.blocks[0].stmts, [Stmt::ret(byte)]);
}

#[test]
fn a_narrow_read_of_a_constant_keeps_its_low_bits() {
    let mut ir = FunctionIr::single_block(
        Isa::AArch64,
        vec![
            Stmt::assign(
                RegRef {
                    index: 8,
                    width: 64,
                },
                Expr::number(0x1_0000_0001),
            ),
            Stmt::ret(Expr::reg(8, 32)),
        ],
    );

    simplify(&mut ir);

    assert!(
        matches!(
            &ir.blocks[0].stmts[1].kind,
            StmtKind::Ret {
                value: Expr::Const(1, _),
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
            Stmt::assign(x10, Expr::number(0x5556)),
            Stmt::assign(
                x10,
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, Expr::reg(10, 64), Expr::number(0xffff_ffff)),
                    Expr::number(0x5555_0000),
                ),
            ),
            Stmt::ret(Expr::reg(10, 64)),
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
            Expr::number(offset),
        )),
        width: 4,
        signed: false,
    }
}

fn joined_words(low: Expr, high: Expr) -> Expr {
    Expr::bin(
        BinOp::Or,
        low,
        Expr::bin(BinOp::Shl, high, Expr::number(32)),
    )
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
            vec![Stmt::ret(joined_words(
                word_load_from(base, low),
                word_load_from(base, high),
            ))],
        );
        ir.big_endian = big_endian;
        super::join_words(&mut ir);
        let expected = if joined {
            Expr::Load {
                addr: Box::new(Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(8))),
                width: 8,
                signed: false,
            }
        } else {
            joined_words(word_load_from(base, low), word_load_from(base, high))
        };
        assert!(
            matches!(&ir.blocks[0].stmts[0].kind, StmtKind::Ret { value, .. } if *value == expected),
            "{}",
            ir.render()
        );
    }
}

#[test]
fn the_words_of_a_result_returned_in_memory_join_on_a_big_endian_target() {
    use vlk_types::types::{
        AbiLocation, CType, Convention, DeclaredSignature, Passing, SignatureAbi, ValueAbi,
    };
    let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let store = |base, offset, value| {
        Stmt::store(
            Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(offset)),
            value,
            4,
        )
    };
    // r4 holds the address r0 brought; r5 is another pointer.
    let stores = |ir: &mut FunctionIr, base| {
        let whole = Expr::bin(BinOp::Mul, Expr::reg(6, 64), Expr::reg(7, 64));
        ir.blocks[0].stmts = vec![
            assign(4, Expr::reg(0, 64)),
            store(
                base,
                8,
                Expr::bin(BinOp::Shr, whole.clone(), Expr::number(32)),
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
            convention: Convention::Aapcs32,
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
    let address = |offset| Expr::bin(BinOp::Add, Expr::reg(13, 64), Expr::number(offset));
    let store = |offset, value| Stmt::store(address(offset), value, 4);
    let high = Stmt::assign(
        RegRef {
            index: 1,
            width: 32,
        },
        Expr::bin(BinOp::Shr, Expr::reg(4, 64), Expr::number(32)),
    );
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
            vec![store(8, Expr::number(0)), store(12, Expr::number(0))],
            false,
            false,
        ),
    ] {
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            [vec![high.clone()], stores, vec![Stmt::ret(Expr::number(0))]].concat(),
        );
        ir.big_endian = big_endian;
        super::join_words(&mut ir);
        let wide: Vec<_> = ir.blocks[0]
            .stmts
            .iter()
            .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
            .collect();
        if joined {
            assert!(
                matches!(wide.as_slice(), [Stmt { kind: StmtKind::Store { addr, value, width: 8, .. }, .. }]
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
    let word = |index| Expr::bin(BinOp::And, Expr::reg(index, 64), Expr::number(0xffff_ffff));
    let joined = |low: Expr, high: Expr| {
        Expr::bin(
            BinOp::Or,
            low,
            Expr::bin(BinOp::Shl, high, Expr::number(32)),
        )
    };
    let assign = |index, value| Stmt::assign(RegRef { index, width: 64 }, value);
    let reads = Expr::bin(
        BinOp::Add,
        Expr::bin(
            BinOp::Mul,
            Expr::bin(BinOp::And, Expr::reg(64, 64), Expr::number(0xffff_ffff)),
            Expr::reg(64, 32),
        ),
        Expr::bin(BinOp::Shr, Expr::reg(64, 64), Expr::number(32)),
    );
    let ret = |value| Stmt::ret(value);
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
                ret(Expr::bin(BinOp::Shr, Expr::reg(64, 64), Expr::number(32))),
            ],
            Some(word(2)),
        ),
        // A constant gives either word, and a mask keeps what it keeps of
        // each; a loaded word moves to its reads while memory stays.
        (
            vec![
                assign(
                    64,
                    Expr::bin(BinOp::Or, Expr::number(0x4000_0000_0000_0000), word(1)),
                ),
                ret(Expr::bin(BinOp::Shr, Expr::reg(64, 64), Expr::number(32))),
            ],
            Some(Expr::number(0x4000_0000)),
        ),
        (
            vec![
                assign(
                    64,
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Shl, word(2), Expr::number(32)),
                            Expr::number(0xffff_ffff_0000_0000),
                        ),
                        Expr::Load {
                            addr: Box::new(Expr::reg(13, 64)),
                            width: 4,
                            signed: false,
                        },
                    ),
                ),
                assign(3, Expr::number(1)),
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
                Stmt::store(Expr::reg(13, 64), Expr::number(0), 4),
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
                assign(1, Expr::number(5)),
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
        let Some(Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        }) = ir.blocks[0].stmts.last()
        else {
            panic!("{}", ir.render());
        };
        match expected {
            Some(expected) => assert_eq!(*value, expected, "{}", ir.render()),
            None => {
                let mut read = rustc_hash::FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(value, &mut read);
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
    use vlk_ir::ir::semantics::mask;
    use vlk_smt::smt::{self, Proofs};
    let available = Proofs::available();
    let mut proofs = Proofs::default();
    let mut rewritten = 0;
    for bits in [8u8, 16, 32, 64] {
        let viewed = Expr::unfolded(
            BinOp::And,
            Expr::reg(0, 64),
            Expr::number(mask(u32::from(bits))),
        );
        for value in [Expr::reg(0, bits), Expr::reg(0, 64), viewed] {
            for op in [BinOp::Shl, BinOp::Shr] {
                for count in [1, 3, u64::from(bits) - 1, u64::from(bits), 63] {
                    let shifted = Expr::unfolded(op, value.clone(), Expr::number(count));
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
                            Some(kept) => {
                                Expr::unfolded(BinOp::And, shifted.clone(), Expr::number(kept))
                            }
                        };
                        let zero = Expr::number(0);
                        let conditions = [Cond::Lt, Cond::Ge, Cond::Eq, Cond::Ne, Cond::Gt];
                        for (cond, width) in conditions
                            .into_iter()
                            .flat_map(|cond| [32, 64].map(|width| (cond, width)))
                        {
                            let Some((tested, at, masked)) =
                                shifted_bits_test(cond, width, &lhs, &zero)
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
                                "shifted bits/{bits}/{value:?}/{op:?}/{count}/{kept:?}/{cond:?}/{width}"
                            );
                            let before = smt::condition(
                                cond,
                                &smt::term(&lhs),
                                &smt::term(&zero),
                                u32::from(width),
                            );
                            let after = smt::condition(
                                tested,
                                &smt::term(&masked),
                                &smt::term(&zero),
                                u32::from(at),
                            );
                            proofs.predicate(name.clone(), &before, &after);
                            proofs.counterexample(
                                name,
                                &before,
                                &smt::condition(
                                    tested.invert(),
                                    &smt::term(&masked),
                                    &smt::term(&zero),
                                    u32::from(at),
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
        let shifted = Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Shl, Expr::reg(1, 64), Expr::number(23)),
            Expr::number(0xffff_ffff),
        );
        let mut ir = FunctionIr::single_block(
            Isa::Arm32,
            vec![Stmt::brif(cond, shifted, Expr::number(0), 0x100)],
        );
        simplify(&mut ir);
        let StmtKind::Brif { cond, lhs, rhs, .. } = &ir.blocks[0].stmts[0].kind else {
            panic!("{}", ir.render());
        };
        assert_eq!(*cond, tested, "{}", ir.render());
        assert_eq!(
            *lhs,
            Expr::bin(BinOp::And, Expr::reg(1, 32), Expr::number(bit)),
            "{}",
            ir.render()
        );
        assert_eq!(*rhs, Expr::number(0));
    }
}

#[test]
fn a_difference_compared_with_zero_compares_its_sides() {
    use vlk_ir::ir::Cond;
    let less = || {
        Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Sub, Expr::reg(1, 32), Expr::number(3)),
            Expr::number(0xffff_ffff),
        )
    };
    let truth = Expr::holds(Cond::Eq, 32, less(), Expr::number(0));
    let branch = Stmt {
        at: None,
        kind: StmtKind::Brif {
            cond: Cond::Ne,
            width: 32,
            lhs: less(),
            rhs: Expr::number(0),
            target: 0x100,
        },
    };
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![branch]);
    ir.blocks.push(vlk_ir::ir::Block {
        start: 4,
        stmts: vec![Stmt::ret(truth)],
    });
    simplify(&mut ir);
    let [
        Stmt {
            kind: StmtKind::Brif { lhs, rhs, .. },
            ..
        },
    ] = &ir.blocks[0].stmts[..]
    else {
        panic!("{}", ir.render());
    };
    let [
        Stmt {
            kind:
                StmtKind::Ret {
                    value:
                        Expr::Select {
                            lhs: chosen,
                            rhs: by,
                            ..
                        },
                    ..
                },
            ..
        },
    ] = &ir.blocks[1].stmts[..]
    else {
        panic!("{}", ir.render());
    };
    for (lhs, rhs) in [(lhs, rhs), (&**chosen, &**by)] {
        assert_eq!(*lhs, Expr::reg(1, 32), "{}", ir.render());
        assert_eq!(*rhs, Expr::number(3), "{}", ir.render());
    }
}

#[test]
fn a_select_on_a_shifted_bit_tests_it_in_place() {
    // `(x >> 9 & 1) != 0 ? 3 : 5` tests bit 9 of x.
    let select = Expr::choice(
        vlk_ir::ir::Cond::Ne,
        Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Shr, Expr::reg(0, 32), Expr::number(9)),
            Expr::number(1),
        ),
        Expr::number(0),
        Expr::number(3),
        Expr::number(5),
    );
    let mut ir = FunctionIr::single_block(Isa::Arm32, vec![Stmt::ret(select)]);
    let before = ir.clone();
    simplify(&mut ir);
    let StmtKind::Ret {
        value: Expr::Select { lhs, .. },
        ..
    } = &ir.blocks[0].stmts[0].kind
    else {
        panic!("{}", ir.render());
    };
    assert_eq!(
        **lhs,
        Expr::bin(BinOp::And, Expr::reg(0, 32), Expr::number(0x200)),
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
fn a_byte_written_into_an_undefined_register_keeps_its_value() {
    use vlk_ir::ir::Operation;
    let undefined = || Expr::apply(Operation::Undefined, Vec::new());
    let mask = |value: Expr, mask: u64| Expr::unfolded(BinOp::And, value, Expr::number(mask));
    // A byte write into a register a call left undefined: the byte is known.
    let written = Expr::unfolded(BinOp::Or, mask(undefined(), !0xff), Expr::number(0));
    let read = mask(written, 0xff);
    assert_eq!(super::algebraic(super::algebraic(read)), Expr::number(0));
    assert_eq!(super::algebraic(mask(undefined(), !0xff)), Expr::number(0));
    assert_eq!(super::algebraic(mask(undefined(), 0xff00)), Expr::number(0));
    // Masked to its low bits it stays undefined.
    for low in [0xff, 0xffff_ffff, u64::MAX] {
        assert_eq!(super::algebraic(mask(undefined(), low)), undefined());
    }
    // It is zero wherever another value it is masked with is.
    let masked = Expr::unfolded(BinOp::And, Expr::reg(3, 64), undefined());
    assert_eq!(super::algebraic(masked.clone()), masked);
}

#[test]
fn a_store_of_what_its_stack_bytes_hold_goes() {
    let sp = vlk_arch::arch::stack_pointer(Isa::Arm32);
    let at = |offset| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
    let load = |addr: Expr, width| Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    };
    let store = |addr: Expr, value, width| Stmt::store(addr, value, width);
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
    let flipped = |value: Expr| Expr::bin(BinOp::Xor, value, Expr::number(0x8000_0000));
    let low = |value: Expr| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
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
            vec![Stmt::ret(Expr::apply(
                Operation::FloatSub(Precision::Double),
                vec![joined_words(word, Expr::number(high)), Expr::number(bias)],
            ))],
        );
        let before = ir.clone();
        simplify(&mut ir);
        let StmtKind::Ret { value, .. } = &ir.blocks[0].stmts[0].kind else {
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
    let flip = |value: Expr, bits: u64| Expr::unfolded(BinOp::Xor, value, Expr::number(bits));
    for (value, expected) in [
        (flip(flip(x.clone(), 0x8000_0000), 0x8000_0000), x.clone()),
        (flip(flip(x.clone(), 0xff), 0x0f), flip(x.clone(), 0xf0)),
        (flip(flip(flip(x.clone(), 1), 2), 3), x.clone()),
        (
            flip(Expr::bin(BinOp::Add, x.clone(), Expr::number(1)), 1),
            flip(Expr::bin(BinOp::Add, x, Expr::number(1)), 1),
        ),
    ] {
        let mut ir = FunctionIr::single_block(Isa::PowerPc, vec![Stmt::ret(value)]);
        simplify(&mut ir);
        let StmtKind::Ret { value, .. } = &ir.blocks[0].stmts[0].kind else {
            panic!("return");
        };
        assert_eq!(*value, expected);
    }
}

#[test]
fn sums_of_multiples_of_one_term_are_its_multiple() {
    let word = |expr| Expr::bin(BinOp::And, expr, Expr::number(0xffff_ffff));
    let shl = |expr, by| Expr::bin(BinOp::Shl, expr, Expr::number(by));
    let times = |expr, by| Expr::bin(BinOp::Mul, expr, Expr::number(by));
    let add = |a, b| Expr::bin(BinOp::Add, a, b);
    let sub = |a, b| Expr::bin(BinOp::Sub, a, b);
    let load = |width| Expr::Load {
        addr: Box::new(Expr::reg(29, 64)),
        width,
        signed: false,
    };
    let simplified = |value: Expr| {
        let mut ir =
            FunctionIr::single_block(vlk_base::target::Isa::Mips32, vec![Stmt::ret(value)]);
        super::simplify(&mut ir);
        let StmtKind::Ret { value, .. } = ir.blocks[0].stmts.pop().unwrap().kind else {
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

#[test]
fn a_remainder_is_taken_only_of_the_value_that_was_divided() {
    use super::{WORD, algebraic};
    let mask = |expr| Expr::bin(BinOp::And, expr, Expr::number(WORD));
    let less = |from: &Expr, divided: &Expr| {
        let quotient = Expr::bin(BinOp::DivU, divided.clone(), Expr::number(10));
        Expr::bin(
            BinOp::Sub,
            from.clone(),
            Expr::bin(BinOp::Mul, quotient, Expr::number(10)),
        )
    };
    let (whole, half) = (Expr::reg(1, 64), Expr::reg(1, 32));
    let remainder = |expr: &Expr| {
        matches!(
            expr,
            Expr::Bin {
                op: BinOp::ModU,
                ..
            }
        )
    };
    // The high half of the value stays in the difference.
    for divided in [mask(whole.clone()), half.clone()] {
        assert!(!remainder(&algebraic(less(&whole, &divided))));
    }
    for (from, divided) in [
        (whole.clone(), whole.clone()),
        (half.clone(), half.clone()),
        (mask(whole), half),
    ] {
        let taken = algebraic(less(&from, &divided));
        assert_eq!(taken, Expr::bin(BinOp::ModU, divided, Expr::number(10)));
    }
}

#[test]
fn a_jump_to_a_constant_block_is_a_branch_on_every_target() {
    for isa in [
        Isa::X86_64,
        Isa::AArch64,
        Isa::Arm32,
        Isa::Mips32,
        Isa::PowerPc,
    ] {
        let mut ir = FunctionIr::single_block(isa, vec![Stmt::jump(Expr::number(0x1000))]);
        ir.blocks.push(vlk_ir::ir::Block {
            start: 0x1000,
            stmts: vec![Stmt::ret(Expr::number(0))],
        });
        simplify(&mut ir);
        assert!(
            matches!(
                ir.blocks[0].stmts[..],
                [Stmt {
                    kind: StmtKind::Br { target: 0x1000, .. },
                    ..
                }]
            ),
            "{isa:?}: {}",
            ir.render()
        );
    }
}

#[test]
fn a_wide_division_of_an_extended_value_divides_the_value() {
    use rustc_hash::FxHashSet;
    use vlk_ir::ir::Operation;
    let divisions = |code: &[u8]| {
        let program = vlk_program::program::Program::new(vlk_loader::loader::Image::from_code(
            Isa::X86_64,
            0,
            code.to_vec(),
        ));
        let mut ir = FunctionIr::single_block(Isa::X86_64, Vec::new());
        ir.blocks = crate::lift::lift(&program, 0, code.len() as u64, &FxHashSet::default())
            .expect("lifts");
        simplify(&mut ir);
        fn count(expr: &Expr, wide: &mut usize, narrow: &mut Vec<BinOp>) {
            match expr {
                Expr::Apply {
                    op: Operation::WideDivide { .. },
                    ..
                } => *wide += 1,
                Expr::Bin {
                    op: op @ (BinOp::DivS | BinOp::ModS | BinOp::DivU | BinOp::ModU),
                    ..
                } => narrow.push(*op),
                _ => {}
            }
            for child in vlk_ir::ir::visit::children(expr) {
                count(child, wide, narrow);
            }
        }
        let (mut wide, mut narrow) = (0, Vec::new());
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            for operand in stmt.operands() {
                count(operand, &mut wide, &mut narrow);
            }
        }
        (wide, narrow)
    };
    let signed = vec![BinOp::DivS, BinOp::ModS];
    let unsigned = vec![BinOp::DivU, BinOp::ModU];
    for (name, code, expected) in [
        (
            "cdq; idiv ecx",
            &[0x99, 0xf7, 0xf9, 0xc3][..],
            (0, signed.clone()),
        ),
        (
            "cdq; mov esi, edi; idiv ecx",
            &[0x99, 0x89, 0xfe, 0xf7, 0xf9, 0xc3],
            (0, signed.clone()),
        ),
        (
            "cqo; idiv rcx",
            &[0x48, 0x99, 0x48, 0xf7, 0xf9, 0xc3],
            (0, signed.clone()),
        ),
        (
            "cwd; idiv cx",
            &[0x66, 0x99, 0x66, 0xf7, 0xf9, 0xc3],
            (0, signed),
        ),
        (
            "xor edx, edx; mov esi, edi; div rcx",
            &[0x31, 0xd2, 0x89, 0xfe, 0x48, 0xf7, 0xf1, 0xc3],
            (0, unsigned),
        ),
        // The sign is that of another value.
        (
            "cdq; mov eax, esi; idiv ecx",
            &[0x99, 0x89, 0xf0, 0xf7, 0xf9, 0xc3],
            (2, vec![]),
        ),
        (
            "cdq; idiv rcx",
            &[0x99, 0x48, 0xf7, 0xf9, 0xc3],
            (2, vec![]),
        ),
        (
            "cqo; idiv ecx",
            &[0x48, 0x99, 0xf7, 0xf9, 0xc3],
            (2, vec![]),
        ),
        ("cdq; div ecx", &[0x99, 0xf7, 0xf1, 0xc3], (2, vec![])),
    ] {
        assert_eq!(divisions(code), expected, "{name}");
    }
}

#[test]
fn a_power_of_two_shifted_back_out_is_one_shift() {
    let shifted = |value: Expr, factor: u64, amount: u64| {
        super::algebraic(Expr::bin(
            BinOp::Shr,
            Expr::bin(BinOp::Mul, value, Expr::number(factor)),
            Expr::number(amount),
        ))
    };
    let by = |value: Expr, amount: u64| Expr::bin(BinOp::Shr, value, Expr::number(amount));
    let word = Expr::reg(0, 32);
    assert_eq!(shifted(word.clone(), 1 << 31, 32), by(word.clone(), 1));
    assert_eq!(shifted(word.clone(), 1 << 32, 32), word);
    // The product loses its top bits, or keeps low bits that are zero.
    for (value, factor, amount) in [
        (Expr::reg(0, 64), 1 << 31, 32),
        (word.clone(), 1 << 33, 40),
        (word, 8, 2),
    ] {
        let product = Expr::bin(BinOp::Mul, value.clone(), Expr::number(factor));
        assert_eq!(shifted(value, factor, amount), by(product, amount));
    }
}

#[test]
fn an_address_in_the_frame_of_a_32_bit_target_needs_no_mask() {
    let bin = |op, value, by| Expr::bin(op, value, Expr::number(by));
    let word = |value| bin(BinOp::And, value, 0xffff_ffff);
    let load = |addr| Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    };
    for (isa, narrow) in [(Isa::Arm32, true), (Isa::I386, true), (Isa::X86_64, false)] {
        let local = bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
            -44i64 as u64,
        );
        let element = |index| Expr::bin(BinOp::Add, local.clone(), bin(BinOp::Shl, index, 2));
        let any = element(Expr::reg(1, 32));
        let few = element(bin(BinOp::And, Expr::reg(1, 32), 7));
        let given = |value| {
            Stmt::assign(
                RegRef {
                    index: 2,
                    width: 64,
                },
                value,
            )
        };
        let after_eight = |value| bin(BinOp::Add, value, 8);
        let other = after_eight(Expr::reg(3, 64));
        let kept = [Stmt::store(word(other.clone()), Expr::reg(1, 32), 4)];
        // An index without a bound may lead past the end of the address space.
        let unbounded = [
            given(word(any.clone())),
            Stmt::store(other.clone(), after_eight(word(any.clone())), 8),
        ];
        let redundant = [
            (
                Stmt::store(word(any.clone()), load(word(few.clone())), 4),
                Stmt::store(any.clone(), load(few.clone()), 4),
            ),
            (given(word(few.clone())), given(few)),
            // Only the low half of the sum is stored.
            (
                Stmt::store(other.clone(), after_eight(word(any.clone())), 4),
                Stmt::store(other.clone(), after_eight(any.clone()), 4),
            ),
        ];
        let unchanged = kept
            .into_iter()
            .chain(unbounded)
            .map(|stmt| (stmt.clone(), stmt));
        for (before, after) in redundant.into_iter().chain(unchanged) {
            let expected = if narrow { after } else { before.clone() };
            let mut ir = FunctionIr::single_block(isa, vec![before]);
            simplify(&mut ir);
            assert_eq!(ir.blocks[0].stmts, [expected], "{isa:?}");
        }
    }
}

#[test]
fn the_distance_between_two_places_counted_from_one_is_a_number() {
    let at =
        |base: u16, by: i64| Expr::bin(BinOp::Add, Expr::reg(base, 64), Expr::number(by as u64));
    let distance = |from, to| super::algebraic(Expr::bin(BinOp::Sub, from, to));
    assert_eq!(distance(at(4, -17), at(4, -20)), Expr::number(3));
    assert_eq!(distance(Expr::reg(4, 64), at(4, -20)), Expr::number(20));
    let halved = |from: i64| {
        let narrow = |by: i64| Expr::bin(BinOp::Add, Expr::reg(4, 32), Expr::number(by as u64));
        let apart = Expr::bin(BinOp::Sub, narrow(from), narrow(8));
        let mut value = Expr::inferred(BinOp::Sar, apart, Expr::number(1));
        super::simplify_expr(&mut value, &Default::default());
        value
    };
    assert_eq!(halved(12), Expr::number(2));
    assert_eq!(halved(4), Expr::number(0xffff_fffe));
    let apart = Expr::bin(BinOp::Sub, at(4, -17), at(5, -20));
    assert_eq!(super::algebraic(apart.clone()), apart);
}

#[test]
fn a_masked_word_shifted_up_stays_a_shift() {
    let load = Expr::Load {
        addr: Box::new(Expr::reg(1, 64)),
        width: 4,
        signed: false,
    };
    let masked = Expr::bin(BinOp::And, load, Expr::number(0xffff_ffff));
    let shifted = Expr::bin(BinOp::Shl, masked, Expr::number(32));
    let simplified = super::algebraic(shifted);
    assert!(
        matches!(&simplified, Expr::Bin { op: BinOp::Shl, .. }),
        "{simplified:?}"
    );
}

#[test]
fn words_read_on_both_sides_of_a_store_do_not_join() {
    let whole = || Expr::Load {
        addr: Box::new(Expr::reg(1, 64)),
        width: 8,
        signed: false,
    };
    let assign = |index, value| Stmt::assign(RegRef { index, width: 32 }, value);
    let joined = Expr::bin(
        BinOp::Or,
        Expr::reg(64, 32),
        Expr::bin(BinOp::Shl, Expr::reg(65, 32), Expr::number(32)),
    );
    let low = assign(
        64,
        Expr::bin(BinOp::And, whole(), Expr::number(0xffff_ffff)),
    );
    let high = assign(65, Expr::bin(BinOp::Shr, whole(), Expr::number(32)));
    let store = Stmt::store(Expr::reg(1, 64), Expr::reg(2, 64), 8);
    for (between, joins) in [(Vec::new(), true), (vec![store], false)] {
        let mut stmts = vec![low.clone()];
        stmts.extend(between);
        stmts.extend([high.clone(), Stmt::ret(joined.clone())]);
        let mut ir = FunctionIr::single_block(Isa::I386, stmts);
        simplify(&mut ir);
        let returned = ir.blocks[0].stmts.last();
        assert_eq!(
            returned == Some(&Stmt::ret(whole())),
            joins,
            "{}",
            ir.render()
        );
    }
}

/// An address stays one through a register, a sum and a comparison, and the difference of
/// two is a number.
#[test]
fn a_constant_keeps_where_it_comes_from() {
    use vlk_ir::ir::{Cond, Origin};
    fn constants(expr: &Expr, found: &mut Vec<(u64, Origin)>) {
        if let Expr::Const(value, origin) = expr {
            found.push((*value, *origin));
        }
        for child in vlk_ir::ir::visit::children(expr) {
            constants(child, found);
        }
    }
    let base = |op, constant| Expr::unfolded(op, Expr::reg(7, 64), constant);
    let last = |stmts: Vec<Stmt>| {
        let mut ir = FunctionIr::single_block(Isa::X86_64, stmts);
        super::simplify(&mut ir);
        let stmt = ir.blocks[0].stmts.last().unwrap();
        let mut found = Vec::new();
        for operand in stmt.operands() {
            constants(operand, &mut found);
        }
        found
    };
    let address = || Expr::address(0x5000);
    for (stmts, expected) in [
        (
            vec![
                Stmt::assign(
                    RegRef {
                        index: 1,
                        width: 64,
                    },
                    address(),
                ),
                Stmt::ret(Expr::unfolded(
                    BinOp::Add,
                    Expr::reg(1, 64),
                    Expr::number(8),
                )),
            ],
            (0x5008, Origin::Address),
        ),
        (
            vec![Stmt::ret(Expr::unfolded(
                BinOp::Add,
                base(BinOp::Add, address()),
                Expr::number(8),
            ))],
            (0x5008, Origin::Address),
        ),
        (
            vec![Stmt::ret(Expr::unfolded(
                BinOp::Sub,
                base(BinOp::Add, address()),
                Expr::address(0x4000),
            ))],
            (0x1000, Origin::Number),
        ),
        (
            vec![Stmt::brif(
                Cond::Eq,
                base(BinOp::Add, Expr::number(8)),
                address(),
                0x20,
            )],
            (0x4ff8, Origin::Address),
        ),
    ] {
        assert_eq!(last(stmts), [expected]);
    }
}

#[test]
fn a_compare_keeps_the_reads_of_memory_it_adds_and_takes_away() {
    let compared = |offset: Expr| {
        let sum = Expr::bin(BinOp::Add, Expr::reg(1, 64), offset.clone());
        let mut ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::brif(
                vlk_ir::ir::Cond::Cc,
                Expr::bin(BinOp::Sub, sum, offset),
                Expr::reg(3, 64),
                0,
            )],
        );
        simplify(&mut ir);
        ir.blocks[0].stmts[0].operands().into_iter().next().cloned()
    };
    assert_eq!(compared(Expr::reg(2, 64)), Some(Expr::reg(1, 64)));
    let kept = compared(Expr::load(Expr::reg(2, 64), 8)).expect("a compared value");
    assert!(vlk_ir::ir::visit::reads_memory(&kept), "{kept:?}");
}

/// `return a == b;` compares the difference it has added `b` to again.
#[test]
fn a_term_added_and_taken_away_leaves_any_comparison() {
    use vlk_ir::ir::Cond;
    let [a, b, c] = [1, 2, 3].map(|register| Expr::reg(register, 64));
    let sum = |lhs: &Expr, rhs: &Expr| Expr::bin(BinOp::Add, lhs.clone(), rhs.clone());
    let less = |lhs: &Expr, rhs: &Expr| Expr::bin(BinOp::Sub, lhs.clone(), rhs.clone());
    let word = |value: Expr| Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
    let compared = |side: Expr, width| {
        let choice = Expr::select(
            Cond::Cc,
            width,
            side.clone(),
            c.clone(),
            Expr::number(1),
            Expr::number(0),
        );
        let last = |stmt| {
            let mut ir = FunctionIr::single_block(Isa::AArch64, vec![stmt]);
            simplify(&mut ir);
            ir.blocks[0].stmts.remove(0)
        };
        let StmtKind::Brif { lhs, .. } =
            last(Stmt::branch_if(Cond::Cc, width, side, c.clone(), 0)).kind
        else {
            panic!("a branch");
        };
        let StmtKind::Ret {
            value: Expr::Select { lhs: chosen, .. },
            ..
        } = last(Stmt::ret(choice)).kind
        else {
            panic!("a choice");
        };
        assert_eq!(*chosen, lhs);
        lhs
    };
    for side in [
        sum(&less(&a, &b), &b),
        sum(&b, &less(&a, &b)),
        less(&sum(&a, &b), &b),
        less(&sum(&b, &a), &b),
        less(&b, &less(&b, &a)),
    ] {
        assert_eq!(compared(side, 64), a);
    }
    assert_eq!(compared(sum(&word(less(&a, &b)), &b), 32), a);
    // The mask takes away what the wider comparison reads.
    assert_ne!(compared(sum(&word(less(&a, &b)), &b), 64), a);
}

#[test]
fn a_register_read_in_part_is_put_together_with_the_rest_of_it() {
    let high = |by| {
        let shifted = Expr::bin(BinOp::Shr, Expr::reg(1, 64), Expr::number(by));
        let kept = Expr::bin(BinOp::And, shifted, Expr::number(0xffff_ffff));
        Expr::bin(BinOp::Shl, kept, Expr::number(by))
    };
    let mut whole = Expr::unfolded(BinOp::Or, Expr::reg(1, 32), high(32));
    super::simplify_expr(&mut whole, &rustc_hash::FxHashMap::default());
    assert_eq!(whole, Expr::reg(1, 64));
    // Bits 16 to 31 are missing.
    let mut apart = Expr::unfolded(BinOp::Or, Expr::reg(1, 16), high(32));
    super::simplify_expr(&mut apart, &rustc_hash::FxHashMap::default());
    assert_ne!(apart, Expr::reg(1, 64));
}

fn simplified(mut expr: Expr) -> Expr {
    super::simplify_expr(&mut expr, &rustc_hash::FxHashMap::default());
    expr
}

/// Machines without an instruction that sets a register where two are equal compute it.
#[test]
fn a_computed_comparison_keeps_the_address_it_is_with() {
    use vlk_ir::ir::semantics::evaluate;
    use vlk_ir::ir::{Cond, Operation};
    const PLACE: u64 = 0x5010;
    let x = || Expr::reg(1, 64);
    let place = || Expr::address(PLACE);
    let flipped = || Expr::unfolded(BinOp::Xor, x(), place());
    let apart = || {
        let whole = Expr::unfolded(BinOp::Sub, x(), Expr::address(PLACE - 0x10));
        Expr::unfolded(BinOp::Sub, whole, Expr::number(0x10))
    };
    let zeros = |value| Expr::apply(Operation::CountLeadingZeros(64), vec![value]);
    let shifted = |value| Expr::unfolded(BinOp::Shr, value, Expr::number(6));
    for (computed, cond) in [
        (
            Expr::holds(Cond::Cc, 64, flipped(), Expr::number(1)),
            Cond::Eq,
        ),
        (
            Expr::holds(Cond::Cc, 64, Expr::number(0), flipped()),
            Cond::Ne,
        ),
        (
            Expr::holds(Cond::Eq, 64, flipped(), Expr::number(0)),
            Cond::Eq,
        ),
        (shifted(zeros(flipped())), Cond::Eq),
        (shifted(zeros(apart())), Cond::Eq),
    ] {
        let found = simplified(computed.clone());
        assert_eq!(found, Expr::holds(cond, 64, x(), place()), "{computed:?}");
        let Expr::Select { rhs, .. } = &found else {
            panic!("{found:?}");
        };
        assert!(rhs.is_address(), "{found:?}");
        for value in [0, 1, PLACE - 1, PLACE, PLACE + 1, u64::MAX] {
            let register = |_| Some(value);
            assert_eq!(evaluate(&found, &register), evaluate(&computed, &register));
        }
    }
}

#[test]
fn a_mask_made_of_a_comparison_chooses() {
    use vlk_ir::ir::Cond;
    use vlk_ir::ir::semantics::evaluate;
    let holds = || Expr::holds(Cond::Cc, 64, Expr::reg(1, 64), Expr::reg(2, 64));
    let less = || Expr::unfolded(BinOp::Sub, holds(), Expr::number(1));
    let negated = || Expr::unfolded(BinOp::Sub, Expr::number(0), holds());
    let word = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let whole = Expr::reg(3, 64);
    let place = Expr::address(0x5010);
    for (mask, value, chosen) in [
        (less(), &whole, true),
        (negated(), &whole, true),
        (less(), &place, true),
        (word(negated()), &place, true),
        // The mask takes away what the wider value has above it.
        (word(negated()), &whole, false),
    ] {
        let computed = Expr::unfolded(BinOp::And, mask, value.clone());
        let found = simplified(computed.clone());
        assert_eq!(matches!(found, Expr::Select { .. }), chosen, "{found:?}");
        if let Expr::Select { then, els, .. } = &found {
            assert_eq!(then.is_address() || els.is_address(), value.is_address());
        }
        for (one, other) in [(1, 2), (2, 1)] {
            let register = |index| match index {
                1 => Some(one),
                2 => Some(other),
                _ => Some(0x1234_5678_9abc_def0),
            };
            assert_eq!(evaluate(&found, &register), evaluate(&computed, &register));
        }
    }
}

/// Code that sets the low byte of a register leaves the rest of an address in it.
#[test]
fn a_byte_beside_the_rest_of_an_address_is_the_byte() {
    let byte = || Expr::bin(BinOp::And, Expr::reg(1, 64), Expr::number(0xff));
    let read = |rest| {
        let whole = Expr::unfolded(BinOp::Or, rest, byte());
        simplified(Expr::unfolded(BinOp::And, whole, Expr::number(0xff)))
    };
    let place = || Expr::address(0x50_ee00);
    let rest = Expr::bin(BinOp::And, place(), Expr::number(!0xff));
    assert_eq!(read(rest), byte());
    // The image alone does not tell the alignment of the place.
    assert_ne!(read(place()), byte());
}
