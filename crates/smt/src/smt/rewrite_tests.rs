use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, FunctionIr, RegRef};

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::assign(RegRef { index, width }, value)
}

fn load(addr: Expr, width: u8, signed: bool) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed,
    }
}

/// What a function returns for `value` once its divisions are recovered.
fn with_divisions(value: Expr) -> Expr {
    let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(value)]);
    vlk_analysis::passes::division::recover_divisions(&mut ir);
    let [
        Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        },
    ] = &ir.code.blocks[0].stmts[..]
    else {
        panic!("only the return remains: {}", ir.render());
    };
    value.clone()
}

#[test]
fn vector_byte_sums_match_scalar_addition() {
    if !Proofs::available() {
        return;
    }
    let input = Expr::reg(0, 32);
    let mut reference = Expr::number(0);
    for shift in [0, 8, 16, 24] {
        let byte = Expr::unfolded(
            BinOp::And,
            Expr::unfolded(BinOp::Shr, input.clone(), Expr::number(shift)),
            Expr::number(255),
        );
        reference = Expr::unfolded(BinOp::Add, reference, byte);
    }
    let widened = Expr::apply(
        Operation::Widen {
            bits: 8,
            signed: false,
            high: false,
        },
        vec![input.clone()],
    );
    let arm_sum = Expr::apply(Operation::SumLanes(16), vec![widened, Expr::number(0)]);
    let interleaved = Expr::apply(Operation::InterleaveLow(8), vec![input, Expr::number(0)]);
    let high = Expr::unfolded(BinOp::Shr, interleaved.clone(), Expr::number(32));
    let duplicated = Expr::unfolded(
        BinOp::Or,
        high.clone(),
        Expr::unfolded(BinOp::Shl, high, Expr::number(32)),
    );
    let pairs = Expr::apply(
        Operation::Lanes(LaneOp::Add, 16),
        vec![duplicated, interleaved],
    );
    let shifted = Expr::apply(
        Operation::Lanes(LaneOp::ShiftRight, 32),
        vec![pairs.clone(), Expr::number(16)],
    );
    let x86_sum = Expr::unfolded(
        BinOp::And,
        Expr::apply(Operation::Lanes(LaneOp::Add, 16), vec![shifted, pairs]),
        Expr::number(65535),
    );
    let mut proofs = Proofs::default();
    proofs.expression("AArch64 byte sum", &arm_sum, &reference, 64);
    proofs.expression("x86 byte sum", &x86_sum, &reference, 64);
    proofs.check();
}

fn branch(cond: Cond, lhs: Expr, rhs: Expr) -> FunctionIr {
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::brif(cond, lhs, rhs, 2)]);
    ir.code.blocks.extend([
        Block {
            start: 1,
            stmts: vec![Stmt::ret(Expr::number(0))],
        },
        Block {
            start: 2,
            stmts: vec![Stmt::ret(Expr::number(1))],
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
                let offset = Expr::number(offset);
                let inner = Expr::unfolded(op, x.clone(), offset.clone());
                for masked in [false, true] {
                    let inner = if masked {
                        Expr::unfolded(BinOp::And, inner.clone(), Expr::number(0xffff_ffff))
                    } else {
                        inner.clone()
                    };
                    let round_trip = Expr::unfolded(inverse, inner, offset.clone());
                    for cond in CONDITIONS {
                        let before = branch(cond, round_trip.clone(), Expr::number(0x80));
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
                        Expr::unfolded(op, x.clone(), offset.clone()),
                        Expr::number(0xff),
                    );
                    let mut after = before.clone();
                    vlk_analysis::passes::simplify::simplify(&mut after);
                    assert_ne!(
                        format!("{:?}", before.code.blocks),
                        format!("{:?}", after.code.blocks),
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
            let subtracted = Expr::unfolded(BinOp::Sub, x.clone(), Expr::number(offset));
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(1, bits, subtracted.clone()),
                    Stmt::store(subtracted, Expr::reg(1, bits), 8),
                    Stmt::ret(Expr::reg(1, bits)),
                ],
            );
            let mut after = before.clone();
            vlk_analysis::passes::simplify::simplify(&mut after);
            assert_ne!(
                format!("{:?}", before.code.blocks),
                format!("{:?}", after.code.blocks),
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
            let before = Expr::unfolded(
                BinOp::Add,
                Expr::unfolded(BinOp::Sub, x.clone(), Expr::number(offset)),
                Expr::unfolded(BinOp::Sub, y.clone(), x.clone()),
            );
            for negative in [false, true] {
                let mut terms = Vec::new();
                vlk_ir::ir::visit::sum_terms(&before, negative, &mut terms);
                let mut after = Expr::number(0);
                for (value, subtract) in terms {
                    after = Expr::unfolded(
                        if subtract { BinOp::Sub } else { BinOp::Add },
                        after,
                        value.clone(),
                    );
                }
                let expected = if negative {
                    Expr::unfolded(BinOp::Sub, Expr::number(0), before.clone())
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
            let replacement = Expr::unfolded(
                BinOp::And,
                Expr::unfolded(BinOp::Xor, y.clone(), Expr::number(offset)),
                Expr::number(vlk_ir::ir::semantics::mask(u32::from(bits))),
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
            let before = Expr::unfolded(
                BinOp::Or,
                Expr::unfolded(
                    BinOp::Shl,
                    Expr::unfolded(
                        BinOp::And,
                        Expr::unfolded(BinOp::Shr, x.clone(), Expr::number(split)),
                        Expr::number(!mask >> split),
                    ),
                    Expr::number(split),
                ),
                Expr::unfolded(BinOp::And, x.clone(), Expr::number(mask)),
            );
            let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(before.clone())]);
            vlk_analysis::passes::simplify::simplify(&mut ir);
            let StmtKind::Ret { value: after, .. } = &ir.code.blocks[0].stmts[0].kind else {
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
        let addr = Expr::unfolded(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(Isa::X86_64), 64),
            Expr::number(0x10),
        );
        let x = Expr::reg(0, 64);
        for stored in [
            Expr::unfolded(BinOp::And, x.clone(), Expr::number(mask)),
            Expr::unfolded(
                BinOp::Or,
                Expr::unfolded(BinOp::And, Expr::reg(1, 64), Expr::number(!mask)),
                x.clone(),
            ),
        ] {
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    Stmt::store(addr.clone(), stored, width),
                    Stmt::ret(load(addr.clone(), width, false)),
                ],
            );
            let mut after = before.clone();
            vlk_analysis::passes::simplify::simplify(&mut after);
            proofs.function(
                format!("store masks/{bits}/{:?}", before.code.blocks),
                &before,
                &after,
            );
        }
        for signed in [false, true] {
            for overlap in [0, 1, 8] {
                let before = FunctionIr::single_block(
                    Isa::X86_64,
                    vec![
                        Stmt::store(addr.clone(), x.clone(), width),
                        Stmt::store(
                            Expr::unfolded(BinOp::Add, addr.clone(), Expr::number(overlap)),
                            Expr::reg(1, 64),
                            1,
                        ),
                        Stmt::ret(load(addr.clone(), width, signed)),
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
                    Stmt::store(addr.clone(), x.clone(), width),
                    Stmt::ret(load(addr.clone(), width, signed)),
                ],
            );
            let mut after = before.clone();
            vlk_analysis::passes::memory::forward_stored_values(&mut after);
            assert_ne!(
                format!("{:?}", before.code.blocks),
                format!("{:?}", after.code.blocks),
                "forwarding template must change"
            );
            proofs.function(format!("forward/{bits}/{signed}"), &before, &after);
        }
        for op in [BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor] {
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(3, bits, load(addr.clone(), width, false)),
                    assign(
                        3,
                        bits,
                        Expr::unfolded(op, Expr::reg(3, bits), Expr::reg(0, bits)),
                    ),
                    Stmt::store(addr.clone(), Expr::reg(3, bits), width),
                    Stmt::ret(load(addr.clone(), width, false)),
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
                Expr::unfolded(BinOp::Sub, Expr::reg(5, 64), Expr::number(24)),
            ),
        ] {
            for cond in CONDITIONS {
                for narrow in [false, true] {
                    let merged = Expr::unfolded(
                        BinOp::Or,
                        Expr::unfolded(BinOp::And, kept.clone(), Expr::number(!mask)),
                        Expr::unfolded(BinOp::And, Expr::reg(0, 64), Expr::number(mask)),
                    );
                    let used = if narrow {
                        Expr::unfolded(BinOp::And, Expr::reg(3, 64), Expr::number(mask))
                    } else {
                        Expr::reg(3, 64)
                    };
                    let mut before = branch(cond, Expr::reg(0, bits), Expr::number(0x80));
                    before.code.blocks[0].stmts.insert(0, assign(3, 64, merged));
                    before.code.blocks[1].stmts =
                        vec![assign(4, bits, Expr::number(u64::MAX)), Stmt::branch(3)];
                    before.code.blocks[2].stmts = vec![assign(4, bits, used), Stmt::branch(3)];
                    before.code.blocks.push(Block {
                        start: 3,
                        stmts: vec![Stmt::ret(Expr::unfolded(
                            BinOp::Add,
                            Expr::reg(4, 64),
                            Expr::reg(0, 64),
                        ))],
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
                Expr::unfolded(
                    BinOp::And,
                    Expr::unfolded(BinOp::Add, Expr::reg(0, 32), Expr::reg(1, 32)),
                    Expr::number(0xffff_ffff),
                ),
            ),
            Stmt::ret(Expr::reg(3, 64)),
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
            let quotient = Expr::unfolded(BinOp::DivU, x.clone(), Expr::number(divisor));
            let mut cases = vec![Expr::unfolded(
                BinOp::Sub,
                x.clone(),
                Expr::unfolded(BinOp::Mul, quotient.clone(), Expr::number(divisor)),
            )];
            for shift in [1, 7, 16, 31] {
                for masked in [false, true] {
                    let q = if masked {
                        Expr::unfolded(BinOp::And, quotient.clone(), Expr::number(0xffff_ffff))
                    } else {
                        quotient.clone()
                    };
                    cases.push(Expr::unfolded(
                        BinOp::Add,
                        q.clone(),
                        Expr::unfolded(BinOp::Shl, q, Expr::number(shift)),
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
            let before = Expr::unfolded(
                BinOp::Shr,
                Expr::unfolded(BinOp::Mul, x.clone(), Expr::number(magic)),
                Expr::number(shift),
            );
            let after = with_divisions(before.clone());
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
        let quotient = Expr::unfolded(divide, dividend, Expr::number(by));
        let product = Expr::unfolded(BinOp::Mul, quotient, Expr::number(factor));
        Expr::unfolded(BinOp::Sub, x.clone(), product)
    };
    for (divide, modulo) in [(BinOp::DivS, BinOp::ModS), (BinOp::DivU, BinOp::ModU)] {
        for by in [8u64, 1 << 40] {
            let before = less(divide, x.clone(), by, by);
            let after = vlk_analysis::passes::simplify::algebraic(before.clone());
            assert_eq!(after, Expr::unfolded(modulo, x.clone(), Expr::number(by)));
            let name = format!("remainder/{divide:?}/{by:#x}");
            super::tests::check_rewrite(&mut proofs, &name, &before, &after);
        }
        let three = vlk_analysis::passes::simplify::algebraic(less(divide, x.clone(), 3, 3));
        assert_eq!(three, Expr::unfolded(modulo, x.clone(), Expr::number(3)));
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
    let word = |expr| Expr::unfolded(BinOp::And, expr, Expr::number(0xffff_ffff));
    let x = Expr::reg(0, 64);
    for (divide, modulo) in [(BinOp::DivS, BinOp::ModS), (BinOp::DivU, BinOp::ModU)] {
        for by in [3u64, 8, 0xffff_ffff] {
            for (kind, dividend) in [("word", Expr::reg(0, 32)), ("masked", word(x.clone()))] {
                let quotient = Expr::unfolded(divide, dividend, Expr::number(by));
                let product = Expr::unfolded(BinOp::Mul, word(quotient.clone()), Expr::number(by));
                let mut forms = vec![(
                    "product",
                    word(Expr::unfolded(BinOp::Sub, x.clone(), product.clone())),
                )];
                forms.push((
                    "beside",
                    word(Expr::unfolded(
                        BinOp::Add,
                        Expr::unfolded(BinOp::Sub, x.clone(), product),
                        Expr::reg(1, 64),
                    )),
                ));
                let extended = Expr::SignExtend {
                    value: Box::new(x.clone()),
                    width: 4,
                };
                let twice = Expr::unfolded(BinOp::Mul, quotient.clone(), Expr::number(2));
                if by & 1 == 0 {
                    let halves = Expr::unfolded(BinOp::Mul, twice, Expr::number(by / 2));
                    forms.push(("halves", word(Expr::unfolded(BinOp::Sub, extended, halves))));
                }
                if by == 8 {
                    let shifted = Expr::unfolded(BinOp::Shl, quotient, Expr::number(3));
                    forms.push((
                        "shift",
                        word(Expr::unfolded(BinOp::Sub, x.clone(), shifted)),
                    ));
                } else if by == 0xffff_ffff {
                    forms.push((
                        "negative",
                        word(Expr::unfolded(BinOp::Add, x.clone(), quotient)),
                    ));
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
    let (value, magic) = (word(x), Expr::number(0xcccc_cccd));
    let tenth = Expr::unfolded(BinOp::DivU, Expr::reg(0, 32), Expr::number(10));
    for product in [
        Expr::unfolded(BinOp::Mul, magic.clone(), value.clone()),
        Expr::unfolded(BinOp::Mul, value, magic),
    ] {
        let high = Expr::unfolded(BinOp::Shr, product, Expr::number(35));
        assert_eq!(with_divisions(high), tenth);
    }
    // Another divisor, and the quotient of a narrower value, stay.
    let kept = |bits, by| {
        let quotient = Expr::unfolded(BinOp::DivS, Expr::reg(0, bits), Expr::number(5));
        word(Expr::unfolded(
            BinOp::Sub,
            Expr::reg(0, bits),
            Expr::unfolded(BinOp::Mul, quotient, Expr::number(by)),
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
    let word = |expr| Expr::unfolded(BinOp::And, expr, Expr::number(0xffff_ffff));
    let shl = |x: &Expr, by| Expr::unfolded(BinOp::Shl, x.clone(), Expr::number(by));
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        for op in [BinOp::Add, BinOp::Sub] {
            for (a, b) in [(0, 2), (3, 0), (4, 1), (31, 2), (33, 32), (63, 63)] {
                let whole = Expr::unfolded(op, shl(&x, a), shl(&x, b));
                // Wrapped to 32 bits at every step, and beside another term.
                let words = word(Expr::unfolded(op, word(shl(&x, a)), word(shl(&x, b))));
                let beside = word(Expr::unfolded(BinOp::Add, words.clone(), Expr::reg(1, 64)));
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
    let before = Expr::unfolded(BinOp::Add, word(shl(&x, 2)), x.clone());
    assert_eq!(
        vlk_analysis::passes::simplify::algebraic(before.clone()),
        before
    );
    proofs.counterexample(
        "wrapped shift as a multiple".to_owned(),
        &super::term(&before),
        &super::term(&Expr::unfolded(BinOp::Mul, x, Expr::number(5))),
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
        Expr::unfolded(
            BinOp::Sub,
            x.clone(),
            Expr::unfolded(
                BinOp::Mul,
                Expr::unfolded(op, x.clone(), divisor.clone()),
                divisor,
            ),
        )
    };
    for (op, remainder) in [(BinOp::DivS, BinOp::ModS), (BinOp::DivU, BinOp::ModU)] {
        // A divisor in a register, and the constants at which the signed
        // quotient wraps or the product does.
        let after =
            vlk_analysis::passes::simplify::algebraic(multiplied_back(op, Expr::reg(1, 64)));
        assert_eq!(
            after,
            Expr::unfolded(remainder, x.clone(), Expr::reg(1, 64)),
            "{op:?}"
        );
        for divisor in [1, 2, 8, u64::MAX, 1 << 63] {
            let before = multiplied_back(op, Expr::number(divisor));
            let after = vlk_analysis::passes::simplify::algebraic(before.clone());
            super::tests::check_rewrite(
                &mut proofs,
                &format!("multiply-back remainder/{op:?}/{divisor:#x}"),
                &before,
                &after,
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
        let before = Expr::unfolded(
            BinOp::Shr,
            Expr::unfolded(BinOp::Mul, Expr::reg(0, 32), Expr::number(magic)),
            Expr::number(shift),
        );
        let after = vlk_analysis::passes::simplify::algebraic(before.clone());
        let expected = Expr::unfolded(BinOp::Shr, Expr::reg(0, 32), Expr::number(shift - 31));
        assert_eq!(after, expected, "the real reciprocal rewrite must match");
        proofs.expression(format!("full32 reciprocal/{shift}"), &before, &after, 64);
        let wrong = Expr::unfolded(BinOp::Shr, Expr::reg(0, 32), Expr::number(shift - 32));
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
        let half = |value: &Expr| lanes(LaneOp::ShiftRight, bits, value.clone(), Expr::number(1));
        let formula = lanes(
            LaneOp::Add,
            bits,
            lanes(LaneOp::Add, bits, half(&x), half(&y)),
            Expr::unfolded(
                BinOp::And,
                Expr::unfolded(BinOp::Or, x.clone(), y.clone()),
                Expr::number(ones),
            ),
        );
        proofs.expression(format!("lane average/{bits}"), &average, &formula, 64);
        let wrapped = half(&lanes(
            LaneOp::Add,
            bits,
            lanes(LaneOp::Add, bits, x.clone(), y.clone()),
            Expr::number(ones),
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
            &Expr::unfolded(scalar, x.clone(), y.clone()),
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
                let slot = Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
                let mut before = FunctionIr::single_block(
                    isa,
                    vec![
                        assign(
                            sp,
                            64,
                            Expr::unfolded(BinOp::Sub, Expr::reg(sp, 64), Expr::number(64)),
                        ),
                        Stmt::store(slot.clone(), Expr::reg(0, 64), bits / 8),
                        assign(1, 64, load(slot, bits / 8, false)),
                        assign(
                            sp,
                            64,
                            Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(64)),
                        ),
                        Stmt::ret(Expr::reg(1, 64)),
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
                        Stmt::store(
                            Expr::unfolded(
                                BinOp::Add,
                                Expr::reg(sp, 64),
                                Expr::number(offset.wrapping_neg()),
                            ),
                            Expr::reg(variable, 64),
                            bits / 8,
                        ),
                        Stmt::ret(load(
                            Expr::unfolded(
                                BinOp::Add,
                                Expr::reg(sp, 64),
                                Expr::number(offset.wrapping_neg()),
                            ),
                            bits / 8,
                            false,
                        )),
                    ],
                );
                after = before.clone();
                vlk_analysis::passes::memory::forward_stored_values(&mut after);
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
            let mut before = branch(cond, Expr::reg(3, bits), Expr::number(mask + 1));
            before.code.blocks[0].stmts.insert(
                0,
                assign(
                    3,
                    bits,
                    Expr::unfolded(BinOp::And, Expr::reg(0, 64), Expr::number(mask)),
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
                Expr::unfolded(BinOp::Or, Expr::reg(0, 64), Expr::number(1)),
                Cond::Eq,
                0,
            ),
            (
                "set bit, unequal",
                Expr::unfolded(BinOp::Or, Expr::reg(0, 64), Expr::number(1)),
                Cond::Ne,
                0,
            ),
            (
                "bound",
                Expr::unfolded(BinOp::And, Expr::reg(0, 64), Expr::number(mask >> 1)),
                Cond::Cs,
                mask,
            ),
        ] {
            let chosen = Expr::choice(
                cond,
                Expr::reg(3, bits),
                Expr::number(compared),
                Expr::reg(1, 64),
                Expr::reg(2, 64),
            );
            let before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(
                        3,
                        bits,
                        Expr::unfolded(BinOp::And, value, Expr::number(mask)),
                    ),
                    Stmt::ret(chosen),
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
            Expr::number(1),
            Expr::unfolded(BinOp::And, Expr::reg(0, 64), Expr::number(1)),
        ] {
            let mut before = FunctionIr::single_block(
                Isa::X86_64,
                vec![
                    assign(3, bits, value),
                    Stmt {
                        at: None,
                        kind: StmtKind::Switch {
                            width: 64,
                            index: Expr::reg(3, 64),
                            cases: vec![(0, 1), (1, 2), (2, 3)],
                            default: Some(4),
                            open: false,
                        },
                    },
                ],
            );
            for index in 1..=4 {
                before.code.blocks.push(Block {
                    start: index,
                    stmts: vec![Stmt::ret(Expr::number(index))],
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
                format!("switch/ranges/{bits}/{:?}", before.code.blocks),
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
            let mut reference = Expr::number(0);
            for index in 0..128 / u32::from(from) {
                let source = Expr::reg(if index < 64 / u32::from(from) { 0 } else { 1 }, 64);
                let shifted = Expr::unfolded(
                    BinOp::Shr,
                    source,
                    Expr::number(u64::from(
                        (index % (64 / u32::from(from))) * u32::from(from),
                    )),
                );
                let lane = Expr::SignExtend {
                    value: Box::new(shifted),
                    width: from / 8,
                };
                let upper = Expr::choice(
                    Cond::Gt,
                    lane.clone(),
                    Expr::number(maximum),
                    Expr::number(maximum),
                    lane.clone(),
                );
                let held = Expr::choice(
                    Cond::Lt,
                    lane,
                    Expr::number(minimum),
                    Expr::number(minimum),
                    upper,
                );
                let low = Expr::unfolded(BinOp::And, held, Expr::number((1u64 << narrow) - 1));
                reference = Expr::unfolded(
                    BinOp::Or,
                    reference,
                    Expr::unfolded(
                        BinOp::Shl,
                        low,
                        Expr::number(u64::from(index * u32::from(narrow))),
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
        let address = vlk_ir::ir::semantics::mask(u32::from(vlk_arch::arch::pointer_bits(isa)));
        for width in [1, 2, 4, 8] {
            for offset in [0_u64, 8, 32, i64::MAX as u64, u64::MAX] {
                // The byte right below the stack pointer is the function's own.
                if width == 1 && offset & address == address {
                    continue;
                }
                let before = FunctionIr::single_block(
                    isa,
                    vec![
                        assign(vlk_ir::ir::VARIABLE_BASE, 64, Expr::reg(input, 64)),
                        Stmt::store(
                            Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset)),
                            Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                            width,
                        ),
                        Stmt::ret(Expr::number(0)),
                    ],
                );
                let mut after = before.clone();
                vlk_analysis::passes::frame::drop_dead_frame_stores(&mut after);
                vlk_analysis::passes::memory::forward_stored_values(&mut after);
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
        let address = |offset| Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset));
        for width in [1, 2, 4, 8] {
            for read in [false, true] {
                let mut before = FunctionIr::single_block(
                    isa,
                    vec![
                        assign(vlk_ir::ir::VARIABLE_BASE, 64, Expr::reg(0, 64)),
                        Stmt::store(
                            address(slot),
                            Expr::reg(vlk_ir::ir::VARIABLE_BASE, 64),
                            width,
                        ),
                        Stmt::store(address(output), Expr::reg(1, 64), width),
                        Stmt::ret(if read {
                            load(address(slot), width, false)
                        } else {
                            Expr::number(0)
                        }),
                    ],
                );
                before.declaration.convention = convention;
                before.frame.stack_spills = spills;
                let mut after = before.clone();
                vlk_analysis::passes::frame::drop_dead_frame_stores(&mut after);
                vlk_analysis::passes::memory::forward_stored_values(&mut after);
                // Exclude only the ABI's private bytes from the final memory comparison.
                for ir in [&mut before, &mut after] {
                    let position = ir.code.blocks[0].stmts.len() - 1;
                    ir.code.blocks[0]
                        .stmts
                        .insert(position, Stmt::store(address(slot), Expr::number(0), width));
                }
                // Capture the result before clearing its backing slot.
                for ir in [&mut before, &mut after] {
                    let position = ir.code.blocks[0].stmts.len() - 1;
                    let StmtKind::Ret { value, .. } = &mut ir.code.blocks[0].stmts[position].kind
                    else {
                        unreachable!()
                    };
                    let value =
                        std::mem::replace(value, Expr::reg(vlk_ir::ir::VARIABLE_BASE + 1, 64));
                    ir.code.blocks[0].stmts.insert(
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
    let truth = Expr::choice(Cond::Lt, r(0), r(1), Expr::number(1), Expr::number(0));
    let first = [
        word(Expr::unfolded(BinOp::Add, r(0), r(1))),
        word(Expr::unfolded(BinOp::Mul, r(0), r(1))),
        word(Expr::unfolded(BinOp::Shl, r(0), Expr::number(3))),
        load(r(0), 4, true),
        load(r(0), 2, false),
        Expr::number(-5i64 as u64),
        truth,
    ];
    let second = [
        word(Expr::unfolded(BinOp::Add, r(v), Expr::number(1))),
        word(Expr::unfolded(BinOp::Sub, r(v), r(2))),
        word(Expr::unfolded(BinOp::Xor, r(v), Expr::number(0x8000_0000))),
        word(Expr::unfolded(
            BinOp::Shl,
            Expr::unfolded(BinOp::Add, r(v), r(2)),
            Expr::number(31),
        )),
        word(Expr::unfolded(BinOp::Mul, r(v), r(v))),
        word(Expr::unfolded(BinOp::Shr, r(v), Expr::number(4))),
        r(v),
    ];
    let compared = [
        (r(v), r(w)),
        (r(w), r(v)),
        (r(v), Expr::number(0)),
        (r(v), Expr::number(5)),
        (Expr::number(u64::MAX), r(w)),
        (r(w), Expr::number(0x7fff_ffff)),
        (r(v), Expr::number(0xffff_ffff_8000_0000)),
        // Not an extended word: the comparison stays as wide as it was.
        (r(w), Expr::number(0x8000_0000)),
        (r(v), r(3)),
    ];
    let returned = [
        (r(v), r(w)),
        (
            Expr::unfolded(BinOp::Add, r(v), r(w)),
            Expr::unfolded(BinOp::Sub, r(w), r(3)),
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
                        Stmt::brif(cond, lhs.clone(), rhs.clone(), 2),
                    ],
                );
                before.code.blocks.extend([
                    Block {
                        start: 1,
                        stmts: vec![Stmt::ret(fall.clone())],
                    },
                    Block {
                        start: 2,
                        stmts: vec![Stmt::ret(taken.clone())],
                    },
                ]);
                let mut after = before.clone();
                let words = vlk_analysis::passes::widths::narrow_extended_words(&mut after);
                assert_eq!(words.len(), 2, "{}", before.render());
                changed += usize::from(
                    format!("{:?}", before.code.blocks) != format!("{:?}", after.code.blocks),
                );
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
    let flipped = Expr::unfolded(BinOp::Xor, x.clone(), Expr::number(0x8000_0000));
    for (name, word, bias) in [
        ("unsigned", x.clone(), 0x4330_0000_0000_0000),
        ("signed", flipped, 0x4330_0000_8000_0000),
        ("signed, flipped before", x, 0x4330_0000_8000_0000),
    ] {
        let joined = Expr::unfolded(BinOp::Or, word, Expr::number(0x4330_0000_0000_0000));
        let before = FunctionIr::single_block(
            Isa::PowerPc,
            vec![Stmt::ret(Expr::apply(
                vlk_ir::ir::Operation::FloatSub(vlk_types::types::Precision::Double),
                vec![joined, Expr::number(bias)],
            ))],
        );
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        assert_ne!(
            before.code.blocks[0].stmts, after.code.blocks[0].stmts,
            "{name}"
        );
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
    let flip = |value, bits| Expr::unfolded(BinOp::Xor, value, Expr::number(bits));
    for (first, second) in [(0x8000_0000, 0x8000_0000), (0xff, 0x0f), (1, u64::MAX)] {
        let before = FunctionIr::single_block(
            Isa::PowerPc,
            vec![Stmt::ret(flip(flip(Expr::reg(3, 64), first), second))],
        );
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        assert_ne!(before.code.blocks[0].stmts, after.code.blocks[0].stmts);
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
    let returned = |value| FunctionIr::single_block(Isa::I386, vec![Stmt::ret(value)]);
    let (a, b) = (Expr::reg(1, 64), Expr::reg(2, 64));
    for (precision, other) in [(Single, Double), (Double, Single)] {
        let widened = |from, quiet, significand: &Expr, top: &Expr| {
            returned(Expr::apply(
                Operation::RoundExtended(precision),
                vec![
                    Expr::apply(
                        Operation::ExtendSignificand { from, quiet },
                        vec![significand.clone()],
                    ),
                    Expr::apply(Operation::ExtendTop(from), vec![top.clone()]),
                ],
            ))
        };
        let through = |from, significand: &Expr, top: &Expr| widened(from, true, significand, top);
        let before = through(precision, &a, &a);
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        let quiet = Expr::apply(Operation::FloatQuiet(precision), vec![a.clone()]);
        assert_eq!(
            after.code.blocks[0].stmts,
            returned(quiet).code.blocks[0].stmts
        );
        proofs.function(format!("x87 stack, {precision:?}"), &before, &after);
        // A signalling NaN does not come back as it was.
        let bits = Expr::bin(
            BinOp::And,
            a.clone(),
            Expr::number(vlk_ir::ir::semantics::mask(u32::from(precision.bits()))),
        );
        wrong.function(
            format!("x87 stack, {precision:?}"),
            &before,
            &returned(bits),
        );
        // Rounded to another precision, made of two values, or an operand of its own
        // whose NaN is still to be chosen, it stays.
        for before in [
            through(other, &a, &a),
            through(precision, &a, &b),
            widened(precision, false, &a, &a),
        ] {
            let mut after = before.clone();
            vlk_analysis::passes::simplify::simplify(&mut after);
            assert_eq!(before.code.blocks[0].stmts, after.code.blocks[0].stmts);
        }
    }
    proofs.check();
    wrong.refuted().check();
}

fn x87_returned(value: Expr) -> FunctionIr {
    FunctionIr::single_block(Isa::I386, vec![Stmt::ret(value)])
}

/// `before` as the rules leave it, which must change it.
fn x87_simplified(before: &FunctionIr) -> FunctionIr {
    let mut after = before.clone();
    vlk_analysis::passes::simplify::simplify(&mut after);
    assert_ne!(before.code.blocks[0].stmts, after.code.blocks[0].stmts);
    after
}

/// The float in `register`, widened.
fn x87_widened(precision: vlk_types::types::Precision, register: u16, quiet: bool) -> [Expr; 2] {
    use vlk_ir::ir::Operation;
    [
        Operation::ExtendSignificand {
            from: precision,
            quiet,
        },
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
            let before = compared(
                op,
                x87_widened(first, 1, true),
                x87_widened(second, 2, false),
            );
            let after = x87_simplified(&before);
            proofs.function(name.clone(), &before, &after);
            let other = comparisons[(position + 1) % comparisons.len()];
            let other = compared(
                other,
                x87_widened(first, 1, true),
                x87_widened(second, 2, false),
            );
            wrong.function(name, &other, &after);
        }
        // One, and minus zero, which a float holds.
        for constant in [[1 << 63, 0x3fff], [0, 0x8000]] {
            let before = compared(op, x87_widened(Double, 1, true), constant.map(Expr::number));
            let after = x87_simplified(&before);
            proofs.function(format!("{op:?} with a constant"), &before, &after);
        }
        // No double holds it.
        let before = compared(
            op,
            x87_widened(Double, 1, true),
            [u64::MAX, 0x3fff].map(Expr::number),
        );
        let mut after = before.clone();
        vlk_analysis::passes::simplify::simplify(&mut after);
        assert_eq!(before.code.blocks[0].stmts, after.code.blocks[0].stmts);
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
                x87_returned(Expr::apply(op, x87_widened(from, 1, true).to_vec()))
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
        let [then, els] = [x87_widened(first, 1, true), x87_widened(second, 2, true)];
        let halves = conditions
            .into_iter()
            .zip(then.into_iter().zip(els))
            .map(|(cond, (then, els))| {
                Expr::choice(cond, Expr::reg(6, 32), Expr::number(0), then, els)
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
            let mut after = mixed;
            vlk_analysis::passes::simplify::simplify(&mut after);
            let StmtKind::Ret { value, .. } = &after.code.blocks[0].stmts[0].kind else {
                panic!("{after:?}");
            };
            assert!(matches!(value, Expr::Apply { .. }), "{value:?}");
        }
    }
    proofs.check();
    wrong.refuted().check();
}
