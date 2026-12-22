use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, FunctionIr, RegRef};

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width },
        value,
        at: None,
    }
}

fn load(addr: Expr, width: u8, signed: bool) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed,
    }
}

#[test]
fn vector_byte_sums_match_scalar_addition() {
    if !Proofs::available() {
        return;
    }
    let input = Expr::reg(0, 32);
    let mut reference = Expr::Const(0);
    for shift in [0, 8, 16, 24] {
        let byte = raw_bin(
            BinOp::And,
            raw_bin(BinOp::Shr, input.clone(), Expr::Const(shift)),
            Expr::Const(255),
        );
        reference = raw_bin(BinOp::Add, reference, byte);
    }
    let widened = Expr::apply(
        Operation::Widen {
            bits: 8,
            signed: false,
            high: false,
        },
        vec![input.clone()],
    );
    let arm_sum = Expr::apply(Operation::SumLanes(16), vec![widened, Expr::Const(0)]);
    let interleaved = Expr::apply(Operation::InterleaveLow(8), vec![input, Expr::Const(0)]);
    let high = raw_bin(BinOp::Shr, interleaved.clone(), Expr::Const(32));
    let duplicated = raw_bin(
        BinOp::Or,
        high.clone(),
        raw_bin(BinOp::Shl, high, Expr::Const(32)),
    );
    let pairs = Expr::apply(
        Operation::Lanes(LaneOp::Add, 16),
        vec![duplicated, interleaved],
    );
    let shifted = Expr::apply(
        Operation::Lanes(LaneOp::ShiftRight, 32),
        vec![pairs.clone(), Expr::Const(16)],
    );
    let x86_sum = raw_bin(
        BinOp::And,
        Expr::apply(Operation::Lanes(LaneOp::Add, 16), vec![shifted, pairs]),
        Expr::Const(65535),
    );
    let mut proofs = Proofs::default();
    proofs.expression("AArch64 byte sum", &arm_sum, &reference, 64);
    proofs.expression("x86 byte sum", &x86_sum, &reference, 64);
    proofs.check();
}

fn branch(cond: Cond, lhs: Expr, rhs: Expr) -> FunctionIr {
    let mut ir = FunctionIr::single_block(
        Isa::X86_64,
        vec![Stmt::Brif {
            cond,
            lhs,
            rhs,
            target: 2,
            at: None,
        }],
    );
    ir.blocks.extend([
        Block {
            start: 1,
            stmts: vec![Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            }],
        },
        Block {
            start: 2,
            stmts: vec![Stmt::Ret {
                value: Expr::Const(1),
                at: None,
            }],
        },
    ]);
    ir
}

#[test]
fn branch_offsets_and_round_trips_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        for offset in [1, 0x80, 0xffff_ffff, 1 << 63, u64::MAX] {
            for op in [BinOp::Add, BinOp::Sub] {
                let inverse = if op == BinOp::Add {
                    BinOp::Sub
                } else {
                    BinOp::Add
                };
                let offset = Expr::Const(offset);
                let inner = raw_bin(op, x.clone(), offset.clone());
                for masked in [false, true] {
                    let inner = if masked {
                        raw_bin(BinOp::And, inner.clone(), Expr::Const(0xffff_ffff))
                    } else {
                        inner.clone()
                    };
                    let round_trip = raw_bin(inverse, inner, offset.clone());
                    for cond in CONDITIONS {
                        let before = branch(cond, round_trip.clone(), Expr::Const(0x80));
                        let mut after = before.clone();
                        vlk_analysis::passes::simplify::simplify(&mut after);
                        proofs.function(
                            format!("round trip/{bits}/{op:?}/{masked}/{cond:?}/{offset:?}"),
                            &before,
                            &after,
                        );
                    }
                }
                for cond in [Cond::Eq, Cond::Ne] {
                    let before = branch(
                        cond,
                        raw_bin(op, x.clone(), offset.clone()),
                        Expr::Const(0xff),
                    );
                    let mut after = before.clone();
                    vlk_analysis::passes::simplify::simplify(&mut after);
                    assert_ne!(
                        format!("{:?}", before.blocks),
                        format!("{:?}", after.blocks),
                        "offset template must exercise the rewrite"
                    );
                    proofs.function(
                        format!("move offset/{bits}/{op:?}/{cond:?}/{offset:?}"),
                        &before,
                        &after,
                    );
                }
            }
        }
    }
    proofs.check();
}

#[test]
fn subtracting_a_negative_constant_is_adding_its_magnitude() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        for offset in [u64::MAX, 0x80u64.wrapping_neg(), 0xffff_ffff_8000_0000] {
            let subtracted = raw_bin(BinOp::Sub, x.clone(), Expr::Const(offset));
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(1, bits, subtracted.clone()),
                    Stmt::Store {
                        addr: subtracted,
                        value: Expr::reg(1, bits),
                        width: 8,
                        at: None,
                    },
                    Stmt::Ret {
                        value: Expr::reg(1, bits),
                        at: None,
                    },
                ],
            );
            let mut after = before.clone();
            vlk_analysis::passes::simplify::simplify(&mut after);
            assert_ne!(
                format!("{:?}", before.blocks),
                format!("{:?}", after.blocks),
                "the subtraction is rewritten"
            );
            proofs.function(
                format!("negative offset/{bits}/{offset:#x}"),
                &before,
                &after,
            );
        }
    }
    proofs.check();
}

#[test]
fn sums_substitutions_and_field_partitions_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        let y = Expr::reg(1, bits);
        for offset in [0, 1, u64::MAX] {
            let before = raw_bin(
                BinOp::Add,
                raw_bin(BinOp::Sub, x.clone(), Expr::Const(offset)),
                raw_bin(BinOp::Sub, y.clone(), x.clone()),
            );
            for negative in [false, true] {
                let mut terms = Vec::new();
                vlk_ir::ir::visit::sum_terms(&before, negative, &mut terms);
                let mut after = Expr::Const(0);
                for (value, subtract) in terms {
                    after = raw_bin(
                        if subtract { BinOp::Sub } else { BinOp::Add },
                        after,
                        value.clone(),
                    );
                }
                let expected = if negative {
                    raw_bin(BinOp::Sub, Expr::Const(0), before.clone())
                } else {
                    before.clone()
                };
                proofs.expression(
                    format!("sum terms/{bits}/{offset}/{negative}"),
                    &expected,
                    &after,
                    64,
                );
            }
            let replacement = raw_bin(
                BinOp::And,
                raw_bin(BinOp::Xor, y.clone(), Expr::Const(offset)),
                Expr::Const(vlk_ir::ir::semantics::mask(u32::from(bits))),
            );
            let mut registers = BTreeMap::new();
            registers.insert(0, term(&replacement));
            let after = vlk_ir::ir::visit::substitute_values(before.clone(), &[(0, replacement)]);
            proofs.predicate(
                format!("substitution/{bits}/{offset}"),
                &value(&before, &registers).term,
                &term(&after),
            );
        }
        for split in [1, 7, 8, 16, 31, 32, 63] {
            let mask = (1u64 << split) - 1;
            let before = raw_bin(
                BinOp::Or,
                raw_bin(
                    BinOp::Shl,
                    raw_bin(
                        BinOp::And,
                        raw_bin(BinOp::Shr, x.clone(), Expr::Const(split)),
                        Expr::Const(!mask >> split),
                    ),
                    Expr::Const(split),
                ),
                raw_bin(BinOp::And, x.clone(), Expr::Const(mask)),
            );
            let mut ir = FunctionIr::single_block(
                Isa::X86_64,
                vec![Stmt::Ret {
                    value: before.clone(),
                    at: None,
                }],
            );
            vlk_analysis::passes::simplify::simplify(&mut ir);
            let Stmt::Ret { value: after, .. } = &ir.blocks[0].stmts[0] else {
                panic!("return remains");
            };
            if split < u64::from(bits) && split != 32 {
                assert_ne!(&before, after, "partition template must be rewritten");
            }
            super::tests::check_rewrite(
                &mut proofs,
                &format!("fields/{bits}/{split}"),
                &before,
                after,
            );
        }
    }
    proofs.check();
}

#[test]
fn stores_forwarding_and_fusion_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let width = bits / 8;
        let mask = vlk_ir::ir::semantics::mask(u32::from(bits));
        // A frame slot: only stores into the frame are forwarded.
        let addr = raw_bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::X86_64), 64),
            Expr::Const(0x10),
        );
        let x = Expr::reg(0, 64);
        for stored in [
            raw_bin(BinOp::And, x.clone(), Expr::Const(mask)),
            raw_bin(
                BinOp::Or,
                raw_bin(BinOp::And, Expr::reg(1, 64), Expr::Const(!mask)),
                x.clone(),
            ),
        ] {
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::Store {
                        addr: addr.clone(),
                        value: stored,
                        width,
                        at: None,
                    },
                    Stmt::Ret {
                        value: load(addr.clone(), width, false),
                        at: None,
                    },
                ],
            );
            let mut after = before.clone();
            vlk_analysis::passes::simplify::simplify(&mut after);
            proofs.function(
                format!("store masks/{bits}/{:?}", before.blocks),
                &before,
                &after,
            );
        }
        for signed in [false, true] {
            for overlap in [0, 1, 8] {
                let before = FunctionIr::single_block(
                    Isa::X86_64,
                    vec![
                        Stmt::Store {
                            addr: addr.clone(),
                            value: x.clone(),
                            width,
                            at: None,
                        },
                        Stmt::Store {
                            addr: raw_bin(BinOp::Add, addr.clone(), Expr::Const(overlap)),
                            value: Expr::reg(1, 64),
                            width: 1,
                            at: None,
                        },
                        Stmt::Ret {
                            value: load(addr.clone(), width, signed),
                            at: None,
                        },
                    ],
                );
                let mut after = before.clone();
                vlk_analysis::passes::memory::forward_stored_values(&mut after);
                proofs.function(
                    format!("forward overlap/{bits}/{signed}/{overlap}"),
                    &before,
                    &after,
                );
            }
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::Store {
                        addr: addr.clone(),
                        value: x.clone(),
                        width,
                        at: None,
                    },
                    Stmt::Ret {
                        value: load(addr.clone(), width, signed),
                        at: None,
                    },
                ],
            );
            let mut after = before.clone();
            vlk_analysis::passes::memory::forward_stored_values(&mut after);
            assert_ne!(
                format!("{:?}", before.blocks),
                format!("{:?}", after.blocks),
                "forwarding template must change"
            );
            proofs.function(format!("forward/{bits}/{signed}"), &before, &after);
        }
        for op in [BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor] {
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(3, bits, load(addr.clone(), width, false)),
                    assign(3, bits, raw_bin(op, Expr::reg(3, bits), Expr::reg(0, bits))),
                    Stmt::Store {
                        addr: addr.clone(),
                        value: Expr::reg(3, bits),
                        width,
                        at: None,
                    },
                    Stmt::Ret {
                        value: load(addr.clone(), width, false),
                        at: None,
                    },
                ],
            );
            let mut after = before.clone();
            vlk_analysis::passes::memory::fuse_load_op_store(&mut after);
            proofs.function(format!("load/store fusion/{bits}/{op:?}"), &before, &after);
        }
    }
    proofs.check();
}

#[test]
fn cfg_propagation_and_demand_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let passes = [
        (
            "copies",
            vlk_analysis::passes::copies::copy_propagate as fn(&mut FunctionIr),
        ),
        (
            "local copies",
            vlk_analysis::passes::copies::inline_local_copies,
        ),
        (
            "read once",
            vlk_analysis::passes::read_once::fold_values_read_once,
        ),
        ("CSE", vlk_analysis::passes::cse::cse),
        ("SCCP", vlk_analysis::ssa::propagate_constants),
        ("ranges", |ir| {
            vlk_analysis::ssa::ranges::simplify(ir);
        }),
        ("demand", vlk_analysis::ssa::narrow_partial_writes),
        ("widths", |ir| {
            vlk_analysis::passes::widths::specialize_widths(ir, &|_| false);
        }),
    ];
    for bits in [8, 16, 32, 64] {
        let mask = vlk_ir::ir::semantics::mask(u32::from(bits));
        // The kept bits come from the register written or from any other value.
        for (source, kept) in [
            ("register", Expr::reg(3, 64)),
            (
                "value",
                raw_bin(BinOp::Sub, Expr::reg(5, 64), Expr::Const(24)),
            ),
        ] {
            for cond in CONDITIONS {
                for narrow in [false, true] {
                    let merged = raw_bin(
                        BinOp::Or,
                        raw_bin(BinOp::And, kept.clone(), Expr::Const(!mask)),
                        raw_bin(BinOp::And, Expr::reg(0, 64), Expr::Const(mask)),
                    );
                    let used = if narrow {
                        raw_bin(BinOp::And, Expr::reg(3, 64), Expr::Const(mask))
                    } else {
                        Expr::reg(3, 64)
                    };
                    let mut before = branch(cond, Expr::reg(0, bits), Expr::Const(0x80));
                    before.blocks[0].stmts.insert(0, assign(3, 64, merged));
                    before.blocks[1].stmts = vec![
                        assign(4, bits, Expr::Const(u64::MAX)),
                        Stmt::Br {
                            target: Some(3),
                            at: None,
                        },
                    ];
                    before.blocks[2].stmts = vec![
                        assign(4, bits, used),
                        Stmt::Br {
                            target: Some(3),
                            at: None,
                        },
                    ];
                    before.blocks.push(Block {
                        start: 3,
                        stmts: vec![Stmt::Ret {
                            value: raw_bin(BinOp::Add, Expr::reg(4, 64), Expr::reg(0, 64)),
                            at: None,
                        }],
                    });
                    for (name, pass) in passes {
                        let mut after = before.clone();
                        pass(&mut after);
                        proofs.function(
                            format!("CFG/{name}/{bits}/{cond:?}/{narrow}/{source}"),
                            &before,
                            &after,
                        );
                    }
                }
            }
        }
    }
    let before = FunctionIr::single_block(
        Isa::X86_64,
        vec![
            assign(
                3,
                64,
                raw_bin(
                    BinOp::And,
                    raw_bin(BinOp::Add, Expr::reg(0, 32), Expr::reg(1, 32)),
                    Expr::Const(0xffff_ffff),
                ),
            ),
            Stmt::Ret {
                value: Expr::reg(3, 64),
                at: None,
            },
        ],
    );
    let mut after = before.clone();
    let narrowed = vlk_analysis::passes::widths::specialize_widths(&mut after, &|_| false);
    assert!(
        narrowed.contains(&3),
        "width specialization must exercise the narrow variable"
    );
    proofs.function("whole-function width specialization", &before, &after);
    proofs.check();
}

#[test]
fn quotient_arithmetic_and_range_masks_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        for divisor in [0, 1, 2, 3, 8, 17] {
            let quotient = raw_bin(BinOp::DivU, x.clone(), Expr::Const(divisor));
            let mut cases = vec![raw_bin(
                BinOp::Sub,
                x.clone(),
                raw_bin(BinOp::Mul, quotient.clone(), Expr::Const(divisor)),
            )];
            for shift in [1, 7, 16, 31] {
                for masked in [false, true] {
                    let q = if masked {
                        raw_bin(BinOp::And, quotient.clone(), Expr::Const(0xffff_ffff))
                    } else {
                        quotient.clone()
                    };
                    cases.push(raw_bin(
                        BinOp::Add,
                        q.clone(),
                        raw_bin(BinOp::Shl, q, Expr::Const(shift)),
                    ));
                }
            }
            for (index, before) in cases.into_iter().enumerate() {
                let after = vlk_analysis::passes::simplify::algebraic(before.clone());
                if bits <= 16 || divisor.is_power_of_two() || divisor <= 1 || index > 0 {
                    super::tests::check_rewrite(
                        &mut proofs,
                        &format!("quotient arithmetic/{bits}/{divisor}/{index}"),
                        &before,
                        &after,
                    );
                } else {
                    assert!(
                        matches!(
                            after,
                            Expr::Bin {
                                op: BinOp::ModU,
                                ..
                            }
                        ),
                        "multiply-back must become remainder"
                    );
                }
            }
        }
        for (magic, shift) in [(0xaaaa_aaab, 33), (0xcccc_cccd, 34), (0x8080_8081, 39)] {
            let before = raw_bin(
                BinOp::Shr,
                raw_bin(BinOp::Mul, x.clone(), Expr::Const(magic)),
                Expr::Const(shift),
            );
            let after = vlk_analysis::passes::simplify::algebraic(before.clone());
            if bits <= 32 {
                assert_ne!(before, after, "reciprocal template must be accepted");
            }
            // The independent reciprocal certificates cover full 32-bit inputs;
            // smaller inputs also permit fast bit-vector checks of the recognizer.
            if bits <= 8 {
                proofs.expression(
                    format!("expression reciprocal/{bits}/{magic}/{shift}"),
                    &before,
                    &after,
                    64,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn a_value_less_its_quotient_times_the_divisor_is_its_remainder() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let x = Expr::reg(0, 64);
    let less = |divide, dividend: Expr, by, factor| {
        let quotient = raw_bin(divide, dividend, Expr::Const(by));
        let product = raw_bin(BinOp::Mul, quotient, Expr::Const(factor));
        raw_bin(BinOp::Sub, x.clone(), product)
    };
    for (divide, modulo) in [(BinOp::DivS, BinOp::ModS), (BinOp::DivU, BinOp::ModU)] {
        for by in [8u64, 1 << 40] {
            let before = less(divide, x.clone(), by, by);
            let after = vlk_analysis::passes::simplify::algebraic(before.clone());
            assert_eq!(after, raw_bin(modulo, x.clone(), Expr::Const(by)));
            let name = format!("remainder/{divide:?}/{by:#x}");
            super::tests::check_rewrite(&mut proofs, &name, &before, &after);
        }
        let three = vlk_analysis::passes::simplify::algebraic(less(divide, x.clone(), 3, 3));
        assert_eq!(three, raw_bin(modulo, x.clone(), Expr::Const(3)));
        // Another divisor, and the quotient of the low half, stay.
        for before in [
            less(divide, x.clone(), 5, 3),
            less(divide, Expr::reg(0, 32), 3, 3),
        ] {
            assert_eq!(
                vlk_analysis::passes::simplify::algebraic(before.clone()),
                before
            );
        }
    }
    proofs.check();
}

#[test]
fn a_word_less_its_quotient_times_the_divisor_is_its_remainder() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let word = |expr| raw_bin(BinOp::And, expr, Expr::Const(0xffff_ffff));
    let x = Expr::reg(0, 64);
    for (divide, modulo) in [(BinOp::DivS, BinOp::ModS), (BinOp::DivU, BinOp::ModU)] {
        for by in [3u64, 8, 0xffff_ffff] {
            for (kind, dividend) in [("word", Expr::reg(0, 32)), ("masked", word(x.clone()))] {
                let quotient = raw_bin(divide, dividend, Expr::Const(by));
                let product = raw_bin(BinOp::Mul, word(quotient.clone()), Expr::Const(by));
                let mut forms = vec![(
                    "product",
                    word(raw_bin(BinOp::Sub, x.clone(), product.clone())),
                )];
                forms.push((
                    "beside",
                    word(raw_bin(
                        BinOp::Add,
                        raw_bin(BinOp::Sub, x.clone(), product),
                        Expr::reg(1, 64),
                    )),
                ));
                let extended = Expr::SignExtend {
                    value: Box::new(x.clone()),
                    width: 4,
                };
                let twice = raw_bin(BinOp::Mul, quotient.clone(), Expr::Const(2));
                if by & 1 == 0 {
                    let halves = raw_bin(BinOp::Mul, twice, Expr::Const(by / 2));
                    forms.push(("halves", word(raw_bin(BinOp::Sub, extended, halves))));
                }
                if by == 8 {
                    let shifted = raw_bin(BinOp::Shl, quotient, Expr::Const(3));
                    forms.push(("shift", word(raw_bin(BinOp::Sub, x.clone(), shifted))));
                } else if by == 0xffff_ffff {
                    forms.push(("negative", word(raw_bin(BinOp::Add, x.clone(), quotient))));
                }
                for (form, before) in forms {
                    let after = vlk_analysis::passes::simplify::algebraic(before.clone());
                    let name = format!("word remainder/{divide:?}/{by:#x}/{kind}/{form}");
                    assert!(
                        format!("{after:?}").contains(&format!("{modulo:?}")),
                        "{name}: {after:?}"
                    );
                    super::tests::check_rewrite(&mut proofs, &name, &before, &after);
                }
            }
        }
    }
    // The constant of a product whose high bits are a quotient, on either side.
    let (value, magic) = (word(x), Expr::Const(0xcccc_cccd));
    let tenth = raw_bin(BinOp::DivU, value.clone(), Expr::Const(10));
    for product in [
        raw_bin(BinOp::Mul, magic.clone(), value.clone()),
        raw_bin(BinOp::Mul, value, magic),
    ] {
        let high = raw_bin(BinOp::Shr, product, Expr::Const(35));
        assert_eq!(vlk_analysis::passes::simplify::algebraic(high), tenth);
    }
    // Another divisor, and the quotient of a narrower value, stay.
    let kept = |bits, by| {
        let quotient = raw_bin(BinOp::DivS, Expr::reg(0, bits), Expr::Const(5));
        word(raw_bin(
            BinOp::Sub,
            Expr::reg(0, bits),
            raw_bin(BinOp::Mul, quotient, Expr::Const(by)),
        ))
    };
    for before in [kept(32, 3), kept(8, 5)] {
        assert_eq!(
            vlk_analysis::passes::simplify::algebraic(before.clone()),
            before
        );
    }
    proofs.check();
}

#[test]
fn sums_of_multiples_of_one_term_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let word = |expr| raw_bin(BinOp::And, expr, Expr::Const(0xffff_ffff));
    let shl = |x: &Expr, by| raw_bin(BinOp::Shl, x.clone(), Expr::Const(by));
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        for op in [BinOp::Add, BinOp::Sub] {
            for (a, b) in [(0, 2), (3, 0), (4, 1), (31, 2), (33, 32), (63, 63)] {
                let whole = raw_bin(op, shl(&x, a), shl(&x, b));
                // Wrapped to 32 bits at every step, and beside another term.
                let words = word(raw_bin(op, word(shl(&x, a)), word(shl(&x, b))));
                let beside = word(raw_bin(BinOp::Add, words.clone(), Expr::reg(1, 64)));
                for (kind, before) in [("whole", whole), ("words", words), ("beside", beside)] {
                    let after = vlk_analysis::passes::simplify::algebraic(before.clone());
                    super::tests::check_rewrite(
                        &mut proofs,
                        &format!("sum of multiples/{bits}/{op:?}/{a}/{b}/{kind}"),
                        &before,
                        &after,
                    );
                }
            }
        }
    }
    // The bits a wrapped shift drops are no part of the multiple.
    let x = Expr::reg(0, 32);
    let before = raw_bin(BinOp::Add, word(shl(&x, 2)), x.clone());
    assert_eq!(
        vlk_analysis::passes::simplify::algebraic(before.clone()),
        before
    );
    proofs.counterexample(
        "wrapped shift as a multiple".to_owned(),
        &super::term(&before),
        &super::term(&raw_bin(BinOp::Mul, x, Expr::Const(5))),
    );
    proofs.check();
}

#[test]
fn full_width_multiply_back_remainders_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let x = Expr::reg(0, 64);
    let multiplied_back = |op: BinOp, divisor: Expr| {
        raw_bin(
            BinOp::Sub,
            x.clone(),
            raw_bin(BinOp::Mul, raw_bin(op, x.clone(), divisor.clone()), divisor),
        )
    };
    for (op, remainder) in [(BinOp::DivS, BinOp::ModS), (BinOp::DivU, BinOp::ModU)] {
        // A divisor in a register, and the constants at which the signed
        // quotient wraps or the product does.
        let after =
            vlk_analysis::passes::simplify::algebraic(multiplied_back(op, Expr::reg(1, 64)));
        assert_eq!(
            after,
            raw_bin(remainder, x.clone(), Expr::reg(1, 64)),
            "{op:?}"
        );
        for divisor in [1, 2, 8, u64::MAX, 1 << 63] {
            let before = multiplied_back(op, Expr::Const(divisor));
            let after = vlk_analysis::passes::simplify::algebraic(before.clone());
            super::tests::check_rewrite(
                &mut proofs,
                &format!("multiply-back remainder/{op:?}/{divisor:#x}"),
                &before,
                &after,
            );
        }
        // Every dividend and divisor, at widths the solver decides: the
        // identity holds in wrapping arithmetic at any width.
        let (divide, rest) = if op == BinOp::DivS {
            ("bvsdiv", "bvsrem")
        } else {
            ("bvudiv", "bvurem")
        };
        for bits in [5, 8] {
            let x = format!("((_ extract {} 0) r0)", bits - 1);
            let d = format!("((_ extract {} 0) r1)", bits - 1);
            proofs.predicate(
                format!("multiply-back remainder/{op:?}/{bits} bits"),
                &format!("(bvsub {x} (bvmul ({divide} {x} {d}) {d}))"),
                &format!("({rest} {x} {d})"),
            );
        }
    }
    proofs.check();
}

#[test]
fn full_width_power_of_two_reciprocals_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for shift in [32, 33, 40, 61, 62] {
        let magic = 1u64 << 31;
        let divisor = 1u64 << (shift - 31);
        let before = raw_bin(
            BinOp::Shr,
            raw_bin(BinOp::Mul, Expr::reg(0, 32), Expr::Const(magic)),
            Expr::Const(shift),
        );
        let after = vlk_analysis::passes::simplify::algebraic(before.clone());
        let expected = raw_bin(BinOp::DivU, Expr::reg(0, 32), Expr::Const(divisor));
        assert_eq!(after, expected, "the real reciprocal rewrite must match");
        proofs.expression(format!("full32 reciprocal/{shift}"), &before, &after, 64);
        let wrong = raw_bin(BinOp::DivU, Expr::reg(0, 32), Expr::Const(divisor / 2));
        proofs.counterexample(
            format!("wrong reciprocal shift/{shift}"),
            &super::term(&after),
            &super::term(&wrong),
        );
    }
    proofs.check();
}

#[test]
fn lane_averages_and_high_products_match_the_printed_formulas() {
    if !Proofs::available() {
        return;
    }
    let (x, y) = (Expr::reg(0, 64), Expr::reg(1, 64));
    let lanes = |op, bits, a, b| Expr::apply(Operation::Lanes(op, bits), vec![a, b]);
    let mut proofs = Proofs::default();
    for bits in [8u8, 16, 32, 64] {
        let ones =
            (0..64 / u32::from(bits)).fold(0, |out, lane| out | 1 << (lane * u32::from(bits)));
        let average = lanes(LaneOp::Average, bits, x.clone(), y.clone());
        let half = |value: &Expr| lanes(LaneOp::ShiftRight, bits, value.clone(), Expr::Const(1));
        let formula = lanes(
            LaneOp::Add,
            bits,
            lanes(LaneOp::Add, bits, half(&x), half(&y)),
            raw_bin(
                BinOp::And,
                raw_bin(BinOp::Or, x.clone(), y.clone()),
                Expr::Const(ones),
            ),
        );
        proofs.expression(format!("lane average/{bits}"), &average, &formula, 64);
        let wrapped = half(&lanes(
            LaneOp::Add,
            bits,
            lanes(LaneOp::Add, bits, x.clone(), y.clone()),
            Expr::Const(ones),
        ));
        proofs.counterexample(
            format!("lane average without the carry/{bits}"),
            &super::term(&average),
            &super::term(&wrapped),
        );
    }
    for (lane, scalar) in [
        (LaneOp::MulHighUnsigned, BinOp::MulHigh),
        (LaneOp::MulHighSigned, BinOp::MulHighS),
    ] {
        proofs.expression(
            format!("64-bit lane {lane:?}"),
            &lanes(lane, 64, x.clone(), y.clone()),
            &raw_bin(scalar, x.clone(), y.clone()),
            64,
        );
    }
    proofs.check();
}

#[test]
fn private_frame_and_spill_rewrites_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for isa in [Isa::X86_64, Isa::AArch64, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        for bits in [32, 64] {
            for offset in [8, 16, 32] {
                let slot = raw_bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset));
                let mut before = FunctionIr::single_block(
                    isa,
                    vec![
                        assign(
                            sp,
                            64,
                            raw_bin(BinOp::Sub, Expr::reg(sp, 64), Expr::Const(64)),
                        ),
                        Stmt::Store {
                            addr: slot.clone(),
                            value: Expr::reg(0, 64),
                            width: bits / 8,
                            at: None,
                        },
                        assign(1, 64, load(slot, bits / 8, false)),
                        assign(
                            sp,
                            64,
                            raw_bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(64)),
                        ),
                        Stmt::Ret {
                            value: Expr::reg(1, 64),
                            at: None,
                        },
                    ],
                );
                let mut after = before.clone();
                vlk_analysis::passes::frame_slots::settle(&mut after);
                assert_ne!(
                    before.render(),
                    after.render(),
                    "frame template must be rewritten"
                );
                proofs.function_return_value(
                    format!("frame/{isa:?}/{bits}/{offset}"),
                    &before,
                    &after,
                );
                let variable = vlk_ir::ir::VARIABLE_BASE;
                before = FunctionIr::single_block(
                    isa,
                    vec![
                        assign(variable, 64, Expr::reg(0, 64)),
                        Stmt::Store {
                            addr: raw_bin(
                                BinOp::Add,
                                Expr::reg(sp, 64),
                                Expr::Const(offset.wrapping_neg()),
                            ),
                            value: Expr::reg(variable, 64),
                            width: bits / 8,
                            at: None,
                        },
                        Stmt::Ret {
                            value: load(
                                raw_bin(
                                    BinOp::Add,
                                    Expr::reg(sp, 64),
                                    Expr::Const(offset.wrapping_neg()),
                                ),
                                bits / 8,
                                false,
                            ),
                            at: None,
                        },
                    ],
                );
                after = before.clone();
                vlk_analysis::passes::memory::forward_spilled_variables(&mut after);
                assert_ne!(
                    before.render(),
                    after.render(),
                    "spill template must be rewritten"
                );
                proofs.function_return_value(
                    format!("spill/{isa:?}/{bits}/{offset}"),
                    &before,
                    &after,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn range_branches_and_switch_pruning_preserve_results() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32] {
        let mask = vlk_ir::ir::semantics::mask(u32::from(bits));
        for cond in CONDITIONS {
            let mut before = branch(cond, Expr::reg(3, bits), Expr::Const(mask + 1));
            before.blocks[0].stmts.insert(
                0,
                assign(
                    3,
                    bits,
                    raw_bin(BinOp::And, Expr::reg(0, 64), Expr::Const(mask)),
                ),
            );
            let mut after = before.clone();
            vlk_analysis::ssa::ranges::simplify(&mut after);
            proofs.function(format!("range branch/{bits}/{cond:?}"), &before, &after);
        }
        // A choice between two values, decided the same way: a value
        // with a bit set is never zero, and one below a bound never
        // reaches it.
        for (name, value, cond, compared) in [
            (
                "set bit",
                raw_bin(BinOp::Or, Expr::reg(0, 64), Expr::Const(1)),
                Cond::Eq,
                0,
            ),
            (
                "set bit, unequal",
                raw_bin(BinOp::Or, Expr::reg(0, 64), Expr::Const(1)),
                Cond::Ne,
                0,
            ),
            (
                "bound",
                raw_bin(BinOp::And, Expr::reg(0, 64), Expr::Const(mask >> 1)),
                Cond::Cs,
                mask,
            ),
        ] {
            let chosen = Expr::Select {
                cond,
                lhs: Box::new(Expr::reg(3, bits)),
                rhs: Box::new(Expr::Const(compared)),
                then: Box::new(Expr::reg(1, 64)),
                els: Box::new(Expr::reg(2, 64)),
            };
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(3, bits, raw_bin(BinOp::And, value, Expr::Const(mask))),
                    Stmt::Ret {
                        value: chosen,
                        at: None,
                    },
                ],
            );
            let mut after = before.clone();
            vlk_analysis::ssa::ranges::simplify(&mut after);
            assert!(
                !after.render().contains('?'),
                "{name}/{bits}: the choice must be decided: {}",
                after.render()
            );
            proofs.function(format!("range choice/{bits}/{name}"), &before, &after);
        }
        for value in [
            Expr::Const(1),
            raw_bin(BinOp::And, Expr::reg(0, 64), Expr::Const(1)),
        ] {
            let mut before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(3, bits, value),
                    Stmt::Switch {
                        index: Expr::reg(3, 64),
                        cases: vec![(0, 1), (1, 2), (2, 3)],
                        default: Some(4),
                        at: None,
                    },
                ],
            );
            for index in 1..=4 {
                before.blocks.push(Block {
                    start: index,
                    stmts: vec![Stmt::Ret {
                        value: Expr::Const(index),
                        at: None,
                    }],
                });
            }
            let mut after = before.clone();
            vlk_analysis::ssa::ranges::simplify(&mut after);
            assert_ne!(
                before.render(),
                after.render(),
                "switch range template must change"
            );
            proofs.function(
                format!("switch/ranges/{bits}/{:?}", before.blocks),
                &before,
                &after,
            );
            let mut after = before.clone();
            vlk_analysis::ssa::propagate_constants(&mut after);
            proofs.function(
                format!("SCCP switch/{bits}/{:?}", before.blocks),
                &before,
                &after,
            );
        }
    }
    proofs.check();
}

#[test]
fn packed_lanes_match_scalar_saturation() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for from in [16u8, 32, 64] {
        for unsigned in [false, true] {
            let narrow = from / 2;
            let minimum = if unsigned {
                0
            } else {
                (-(1i64 << (narrow - 1))) as u64
            };
            let maximum = if unsigned {
                (1u64 << narrow) - 1
            } else {
                (1u64 << (narrow - 1)) - 1
            };
            let mut reference = Expr::Const(0);
            for index in 0..128 / u32::from(from) {
                let source = Expr::reg(if index < 64 / u32::from(from) { 0 } else { 1 }, 64);
                let shifted = raw_bin(
                    BinOp::Shr,
                    source,
                    Expr::Const(u64::from(
                        (index % (64 / u32::from(from))) * u32::from(from),
                    )),
                );
                let lane = Expr::SignExtend {
                    value: Box::new(shifted),
                    width: from / 8,
                };
                let upper = Expr::Select {
                    cond: Cond::Gt,
                    lhs: Box::new(lane.clone()),
                    rhs: Box::new(Expr::Const(maximum)),
                    then: Box::new(Expr::Const(maximum)),
                    els: Box::new(lane.clone()),
                };
                let held = Expr::Select {
                    cond: Cond::Lt,
                    lhs: Box::new(lane),
                    rhs: Box::new(Expr::Const(minimum)),
                    then: Box::new(Expr::Const(minimum)),
                    els: Box::new(upper),
                };
                let low = raw_bin(BinOp::And, held, Expr::Const((1u64 << narrow) - 1));
                reference = raw_bin(
                    BinOp::Or,
                    reference,
                    raw_bin(
                        BinOp::Shl,
                        low,
                        Expr::Const(u64::from(index * u32::from(narrow))),
                    ),
                );
            }
            proofs.expression(
                format!("pack scalar saturation/{from}/{unsigned}"),
                &Expr::Apply {
                    op: Operation::Pack { from, unsigned },
                    args: vec![Expr::reg(0, 64), Expr::reg(1, 64)],
                },
                &reference,
                64,
            );
        }
    }
    proofs.check();
}

#[test]
fn caller_frame_stores_preserve_memory() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for isa in [Isa::X86_64, Isa::I386, Isa::AArch64, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let input = if sp == 0 { 1 } else { 0 };
        for width in [1, 2, 4, 8] {
            for offset in [0_u64, 8, 32, i64::MAX as u64, u64::MAX] {
                if offset == u64::MAX && width == 1 {
                    continue;
                }
                let before = FunctionIr::single_block(
                    isa,
                    vec![
                        assign(vlk_ir::ir::VARIABLE_BASE, 64, Expr::reg(input, 64)),
                        Stmt::Store {
                            addr: raw_bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset)),
                            value: Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                            width,
                            at: None,
                        },
                        Stmt::Ret {
                            value: Expr::Const(0),
                            at: None,
                        },
                    ],
                );
                let mut after = before.clone();
                vlk_analysis::passes::frame::drop_dead_frame_stores(&mut after);
                vlk_analysis::passes::memory::forward_spilled_variables(&mut after);
                proofs.function(
                    format!("caller memory/{isa:?}/{width}/{offset}"),
                    &before,
                    &after,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn abi_spill_removal_preserves_results_and_caller_memory() {
    use vlk_types::types::Convention;

    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for (isa, convention, spills, slot, output) in [
        (Isa::X86_64, Convention::Win64, None, 8_u64, 40_u64),
        (Isa::X86_64, Convention::GoAmd64, Some((24, 40)), 24, 8),
        (Isa::AArch64, Convention::Aapcs64, Some((24, 40)), 24, 8),
        (Isa::I386, Convention::Cdecl, None, (-8_i64) as u64, 4),
        (Isa::I386, Convention::Stdcall, None, (-8_i64) as u64, 4),
        (Isa::X86_64, Convention::SysV, None, (-8_i64) as u64, 8),
        (Isa::Arm32, Convention::Aapcs32, None, (-8_i64) as u64, 0),
    ] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        let address = |offset| raw_bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset));
        for width in [1, 2, 4, 8] {
            for read in [false, true] {
                let mut before = FunctionIr::single_block(
                    isa,
                    vec![
                        assign(vlk_ir::ir::VARIABLE_BASE, 64, Expr::reg(0, 64)),
                        Stmt::Store {
                            addr: address(slot),
                            value: Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                            width,
                            at: None,
                        },
                        Stmt::Store {
                            addr: address(output),
                            value: Expr::reg(1, 64),
                            width,
                            at: None,
                        },
                        Stmt::Ret {
                            value: if read {
                                load(address(slot), width, false)
                            } else {
                                Expr::Const(0)
                            },
                            at: None,
                        },
                    ],
                );
                before.convention = convention;
                before.stack_spills = spills;
                let mut after = before.clone();
                vlk_analysis::passes::frame::drop_dead_frame_stores(&mut after);
                vlk_analysis::passes::memory::forward_spilled_variables(&mut after);
                // Exclude only the ABI's private bytes from the final memory comparison.
                for ir in [&mut before, &mut after] {
                    let position = ir.blocks[0].stmts.len() - 1;
                    ir.blocks[0].stmts.insert(
                        position,
                        Stmt::Store {
                            addr: address(slot),
                            value: Expr::Const(0),
                            width,
                            at: None,
                        },
                    );
                }
                // Capture the result before clearing its backing slot.
                for ir in [&mut before, &mut after] {
                    let position = ir.blocks[0].stmts.len() - 1;
                    let Stmt::Ret { value, .. } = &mut ir.blocks[0].stmts[position] else {
                        unreachable!()
                    };
                    let value =
                        std::mem::replace(value, Expr::reg(vlk_ir::ir::VARIABLE_BASE + 1, 64));
                    ir.blocks[0].stmts.insert(
                        position - 1,
                        assign(vlk_ir::ir::VARIABLE_BASE + 1, 64, value),
                    );
                }
                proofs.function(
                    format!("ABI spill/{isa:?}/{convention:?}/{width}/{read}"),
                    &before,
                    &after,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn narrowed_extended_words_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let (v, w) = (vlk_ir::ir::VARIABLE_BASE, vlk_ir::ir::VARIABLE_BASE + 1);
    let word = |value: Expr| Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    };
    let r = |index: u16| Expr::reg(index, 64);
    let truth = Expr::Select {
        cond: Cond::Lt,
        lhs: Box::new(r(0)),
        rhs: Box::new(r(1)),
        then: Box::new(Expr::Const(1)),
        els: Box::new(Expr::Const(0)),
    };
    let first = [
        word(raw_bin(BinOp::Add, r(0), r(1))),
        word(raw_bin(BinOp::Mul, r(0), r(1))),
        word(raw_bin(BinOp::Shl, r(0), Expr::Const(3))),
        load(r(0), 4, true),
        load(r(0), 2, false),
        Expr::Const(-5i64 as u64),
        truth,
    ];
    let second = [
        word(raw_bin(BinOp::Add, r(v), Expr::Const(1))),
        word(raw_bin(BinOp::Sub, r(v), r(2))),
        word(raw_bin(BinOp::Xor, r(v), Expr::Const(0x8000_0000))),
        word(raw_bin(
            BinOp::Shl,
            raw_bin(BinOp::Add, r(v), r(2)),
            Expr::Const(31),
        )),
        word(raw_bin(BinOp::Mul, r(v), r(v))),
        word(raw_bin(BinOp::Shr, r(v), Expr::Const(4))),
        r(v),
    ];
    let compared = [
        (r(v), r(w)),
        (r(w), r(v)),
        (r(v), Expr::Const(0)),
        (r(v), Expr::Const(5)),
        (Expr::Const(u64::MAX), r(w)),
        (r(w), Expr::Const(0x7fff_ffff)),
        (r(v), Expr::Const(0xffff_ffff_8000_0000)),
        // Not an extended word: the comparison stays as wide as it was.
        (r(w), Expr::Const(0x8000_0000)),
        (r(v), r(3)),
    ];
    let returned = [
        (r(v), r(w)),
        (
            raw_bin(BinOp::Add, r(v), r(w)),
            raw_bin(BinOp::Sub, r(w), r(3)),
        ),
    ];
    let mut changed = 0;
    for (a, first) in first.iter().enumerate() {
        for (b, second) in second.iter().enumerate() {
            for (c, (lhs, rhs)) in compared.iter().enumerate() {
                let cond = CONDITIONS[(a + b + c) % 10];
                let (fall, taken) = &returned[(a + c) % returned.len()];
                let mut before = FunctionIr::single_block(
                    Isa::RiscV64,
                    vec![
                        assign(v, 64, first.clone()),
                        assign(w, 64, second.clone()),
                        Stmt::Brif {
                            cond,
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                            target: 2,
                            at: None,
                        },
                    ],
                );
                before.blocks.extend([
                    Block {
                        start: 1,
                        stmts: vec![Stmt::Ret {
                            value: fall.clone(),
                            at: None,
                        }],
                    },
                    Block {
                        start: 2,
                        stmts: vec![Stmt::Ret {
                            value: taken.clone(),
                            at: None,
                        }],
                    },
                ]);
                let mut after = before.clone();
                let words = vlk_analysis::passes::widths::narrow_extended_words(&mut after);
                assert_eq!(words.len(), 2, "{}", before.render());
                changed +=
                    usize::from(format!("{:?}", before.blocks) != format!("{:?}", after.blocks));
                proofs.function(format!("words/{a}/{b}/{c}/{cond:?}"), &before, &after);
            }
        }
    }
    assert_eq!(changed, first.len() * second.len() * compared.len());
    proofs.check();
}

#[test]
fn a_double_made_of_an_integer_word_is_the_integer_converted() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let x = Expr::reg(3, 32);
    let flipped = raw_bin(BinOp::Xor, x.clone(), Expr::Const(0x8000_0000));
    for (name, word, bias) in [
        ("unsigned", x.clone(), 0x4330_0000_0000_0000),
        ("signed", flipped, 0x4330_0000_8000_0000),
        ("signed, flipped before", x, 0x4330_0000_8000_0000),
    ] {
        let joined = raw_bin(BinOp::Or, word, Expr::Const(0x4330_0000_0000_0000));
        let before = FunctionIr::single_block(
            Isa::PowerPc,
            vec![Stmt::Ret {
                value: Expr::apply(
                    vlk_ir::ir::Operation::FloatSub(vlk_types::types::Precision::Double),
                    vec![joined, Expr::Const(bias)],
                ),
                at: None,
            }],
        );
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        assert_ne!(before.blocks[0].stmts, after.blocks[0].stmts, "{name}");
        proofs.function(format!("converted word, {name}"), &before, &after);
    }
    proofs.check();
}

#[test]
fn flips_by_constants_are_one_flip() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let flip = |value, bits| raw_bin(BinOp::Xor, value, Expr::Const(bits));
    for (first, second) in [(0x8000_0000, 0x8000_0000), (0xff, 0x0f), (1, u64::MAX)] {
        let before = FunctionIr::single_block(
            Isa::PowerPc,
            vec![Stmt::Ret {
                value: flip(flip(Expr::reg(3, 64), first), second),
                at: None,
            }],
        );
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        assert_ne!(before.blocks[0].stmts, after.blocks[0].stmts);
        proofs.function(
            format!("flips by {first:x} and {second:x}"),
            &before,
            &after,
        );
    }
    proofs.check();
}

#[test]
fn a_float_through_the_x87_stack_is_the_float_made_quiet() {
    use vlk_ir::ir::Operation;
    use vlk_types::types::Precision::{Double, Single};
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let mut wrong = Proofs::default();
    let returned = |value| FunctionIr::single_block(Isa::I386, vec![Stmt::Ret { value, at: None }]);
    let (a, b) = (Expr::reg(1, 64), Expr::reg(2, 64));
    for (precision, other) in [(Single, Double), (Double, Single)] {
        let through = |from, significand: &Expr, top: &Expr| {
            returned(Expr::apply(
                Operation::RoundExtended(precision),
                vec![
                    Expr::apply(
                        Operation::ExtendSignificand(from),
                        vec![significand.clone()],
                    ),
                    Expr::apply(Operation::ExtendTop(from), vec![top.clone()]),
                ],
            ))
        };
        let before = through(precision, &a, &a);
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        let quiet = Expr::apply(Operation::FloatQuiet(precision), vec![a.clone()]);
        assert_eq!(after.blocks[0].stmts, returned(quiet).blocks[0].stmts);
        proofs.function(format!("x87 stack, {precision:?}"), &before, &after);
        // A signalling NaN does not come back as it was.
        let bits = Expr::bin(
            BinOp::And,
            a.clone(),
            Expr::constant(vlk_ir::ir::semantics::mask(u32::from(precision.bits()))),
        );
        wrong.function(
            format!("x87 stack, {precision:?}"),
            &before,
            &returned(bits),
        );
        // Rounded to another precision, or made of two values, it stays.
        for before in [through(other, &a, &a), through(precision, &a, &b)] {
            let mut after = before.clone();
            vlk_analysis::passes::simplify::simplify(&mut after);
            assert_eq!(before.blocks[0].stmts, after.blocks[0].stmts);
        }
    }
    proofs.check();
    wrong.refuted().check();
}

fn x87_returned(value: Expr) -> FunctionIr {
    FunctionIr::single_block(Isa::I386, vec![Stmt::Ret { value, at: None }])
}

/// `before` as the rules leave it, which must change it.
fn x87_simplified(before: &FunctionIr) -> FunctionIr {
    let mut after = before.clone();
    vlk_analysis::passes::simplify::simplify(&mut after);
    assert_ne!(before.blocks[0].stmts, after.blocks[0].stmts);
    after
}

/// The float in `register`, widened.
fn x87_widened(precision: vlk_types::types::Precision, register: u16) -> [Expr; 2] {
    use vlk_ir::ir::Operation;
    [
        Operation::ExtendSignificand(precision),
        Operation::ExtendTop(precision),
    ]
    .map(|op| Expr::apply(op, vec![Expr::reg(register, 64)]))
}

#[test]
fn comparisons_of_widened_floats_are_those_of_the_floats() {
    use vlk_ir::ir::{ExtendedOp, Operation};
    use vlk_types::types::Precision::{Double, Single};
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::with_default_strategy();
    let mut wrong = Proofs::with_default_strategy();
    let compared = |op, a: [Expr; 2], b: [Expr; 2]| {
        let args = a.into_iter().chain(b).collect();
        x87_returned(Expr::apply(Operation::Extended(op), args))
    };
    let comparisons = [
        ExtendedOp::Equal,
        ExtendedOp::Less,
        ExtendedOp::LessEqual,
        ExtendedOp::Unordered,
    ];
    for (position, op) in comparisons.into_iter().enumerate() {
        for (first, second) in [
            (Single, Single),
            (Double, Double),
            (Single, Double),
            (Double, Single),
        ] {
            let name = format!("{op:?} of {first:?} and {second:?}");
            let before = compared(op, x87_widened(first, 1), x87_widened(second, 2));
            let after = x87_simplified(&before);
            proofs.function(name.clone(), &before, &after);
            let other = comparisons[(position + 1) % comparisons.len()];
            let other = compared(other, x87_widened(first, 1), x87_widened(second, 2));
            wrong.function(name, &other, &after);
        }
        // One, and minus zero, which a float holds.
        for constant in [[1 << 63, 0x3fff], [0, 0x8000]] {
            let before = compared(op, x87_widened(Double, 1), constant.map(Expr::Const));
            let after = x87_simplified(&before);
            proofs.function(format!("{op:?} with a constant"), &before, &after);
        }
        // No double holds it.
        let before = compared(
            op,
            x87_widened(Double, 1),
            [u64::MAX, 0x3fff].map(Expr::Const),
        );
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        assert_eq!(before.blocks[0].stmts, after.blocks[0].stmts);
    }
    proofs.check();
    wrong.refuted().check();
}

#[test]
fn conversions_of_widened_floats_are_those_of_the_floats() {
    use vlk_ir::ir::{ExtendedOp, Operation, Rounding};
    use vlk_types::types::Precision::{Double, Single};
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::with_default_strategy();
    let mut wrong = Proofs::with_default_strategy();
    for from in [Single, Double] {
        for bits in [32, 64] {
            let converted = |rounding| {
                let op = Operation::Extended(ExtendedOp::ToInteger { bits, rounding });
                x87_returned(Expr::apply(op, x87_widened(from, 1).to_vec()))
            };
            let roundings = [
                Rounding::TowardZero,
                Rounding::NearestEven,
                Rounding::Down,
                Rounding::Up,
            ];
            for (position, rounding) in roundings.into_iter().enumerate() {
                let name = format!("{from:?} to {bits} bits, {rounding:?}");
                let before = converted(rounding);
                let after = x87_simplified(&before);
                proofs.function(name.clone(), &before, &after);
                let other = converted(roundings[(position + 1) % roundings.len()]);
                wrong.function(name, &other, &after);
            }
        }
    }
    proofs.check();
    wrong.refuted().check();
}

#[test]
fn an_integer_on_the_x87_stack_rounds_like_its_conversion() {
    use vlk_ir::ir::{ExtendedOp, Operation};
    use vlk_types::types::Precision::{Double, Single};
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::with_default_strategy();
    for from in [Single, Double] {
        let integer = |op| Expr::apply(Operation::Extended(op), vec![Expr::reg(1, 64)]);
        let before = x87_returned(Expr::apply(
            Operation::RoundExtended(from),
            vec![
                integer(ExtendedOp::IntegerSignificand),
                integer(ExtendedOp::IntegerTop),
            ],
        ));
        let after = x87_simplified(&before);
        proofs.function(format!("an integer rounded to {from:?}"), &before, &after);
    }
    proofs.check();
}

#[test]
fn a_choice_of_widened_floats_is_made_between_the_floats() {
    use vlk_ir::ir::Operation;
    use vlk_types::types::Precision::{Double, Single};
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::with_default_strategy();
    let mut wrong = Proofs::with_default_strategy();
    let chosen = |to, first, second, conditions: [Cond; 2]| {
        let [then, els] = [x87_widened(first, 1), x87_widened(second, 2)];
        let halves = conditions
            .into_iter()
            .zip(then.into_iter().zip(els))
            .map(|(cond, (then, els))| Expr::Select {
                cond,
                lhs: Box::new(Expr::reg(6, 32)),
                rhs: Box::new(Expr::constant(0)),
                then: Box::new(then),
                els: Box::new(els),
            })
            .collect();
        x87_returned(Expr::apply(Operation::RoundExtended(to), halves))
    };
    for to in [Single, Double] {
        for (first, second) in [(Single, Double), (Double, Single), (Double, Double)] {
            let name = format!("{first:?} or {second:?} rounded to {to:?}");
            let before = chosen(to, first, second, [Cond::Eq; 2]);
            let after = x87_simplified(&before);
            proofs.function(name.clone(), &before, &after);
            let other = chosen(to, first, second, [Cond::Ne; 2]);
            wrong.function(name, &other, &after);
            // Halves chosen by different conditions are of no one float.
            let mixed = chosen(to, first, second, [Cond::Eq, Cond::Ne]);
            let mut after = mixed.clone();
            vlk_analysis::passes::simplify::simplify(&mut after);
            let Stmt::Ret { value, .. } = &after.blocks[0].stmts[0] else {
                panic!("{after:?}");
            };
            assert!(matches!(value, Expr::Apply { .. }), "{value:?}");
        }
    }
    proofs.check();
    wrong.refuted().check();
}
