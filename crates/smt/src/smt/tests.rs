use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{Estimated, FunctionIr, RegRef, Stmt, StmtKind};

fn select(cond: Cond, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Expr {
    Expr::choice(cond, lhs, rhs, then, els)
}

pub(super) fn check_rewrite(proofs: &mut Proofs, name: &str, before: &Expr, after: &Expr) {
    proofs.expression(name, before, after, 64);
    if vlk_ir::ir::semantics::width(before) == vlk_ir::ir::semantics::width(after) {
        return;
    }
    for cond in CONDITIONS {
        let original = select(
            cond,
            before.clone(),
            Expr::reg(2, 8),
            Expr::number(1),
            Expr::number(0),
        );
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(original.clone())]);
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let StmtKind::Ret { value: actual, .. } = &ir.blocks[0].stmts[0].kind else {
            panic!("return remains");
        };
        proofs.expression(format!("{name}/context/{cond:?}"), &original, actual, 64);
    }
    for amount in [0, 1] {
        let original = Expr::unfolded(BinOp::Sar, before.clone(), Expr::number(amount));
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(original.clone())]);
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let StmtKind::Ret { value: actual, .. } = &ir.blocks[0].stmts[0].kind else {
            panic!("return remains");
        };
        proofs.expression(format!("{name}/sar/{amount}"), &original, actual, 64);
    }
}

#[test]
fn constructors_and_simplification_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        let y = Expr::reg(1, bits);
        let c = Expr::number;
        let mask = vlk_ir::ir::semantics::mask(u32::from(bits));
        let mut cases = Vec::new();
        let mut arbitrary = Expr::reg(0, bits);
        for part in 1..64 / bits {
            arbitrary = Expr::unfolded(
                BinOp::Or,
                arbitrary,
                Expr::unfolded(
                    BinOp::Shl,
                    Expr::reg(u16::from(part), bits),
                    Expr::number(u64::from(part) * u64::from(bits)),
                ),
            );
        }
        proofs.expression(
            format!("zero arithmetic shift/arbitrary value/{bits}"),
            &Expr::unfolded(BinOp::Sar, arbitrary.clone(), c(0)),
            &Expr::inferred(BinOp::Sar, arbitrary, c(0)),
            64,
        );
        for op in [BinOp::Sub, BinOp::Xor] {
            let divided = Expr::unfolded(BinOp::DivU, x.clone(), y.clone());
            Proofs::kept(
                format!("discard division/{bits}/{op:?}"),
                &Expr::unfolded(op, divided.clone(), divided.clone()),
                &Expr::bin(op, divided.clone(), divided),
            );
        }
        for (name, zero_first) in [("zero first", true), ("zero last", false)] {
            let divided = Expr::unfolded(BinOp::DivU, x.clone(), y.clone());
            let (a, b) = if zero_first {
                (c(0), divided)
            } else {
                (divided, c(0))
            };
            Proofs::kept(
                format!("keep division/{bits}/{name}"),
                &Expr::unfolded(BinOp::Mul, a.clone(), b.clone()),
                &Expr::bin(BinOp::Mul, a, b),
            );
        }
        for op in [
            BinOp::Add,
            BinOp::Sub,
            BinOp::Or,
            BinOp::Xor,
            BinOp::And,
            BinOp::Mul,
            BinOp::Shl,
            BinOp::Shr,
            BinOp::Sar,
        ] {
            for (a, b) in [
                (x.clone(), c(0)),
                (c(0), x.clone()),
                (x.clone(), x.clone()),
                (x.clone(), c(1)),
            ] {
                let before = Expr::unfolded(op, a.clone(), b.clone());
                let after = Expr::inferred(op, a, b);
                check_rewrite(
                    &mut proofs,
                    &format!("constructor/{bits}/{op:?}/{before:?}"),
                    &before,
                    &after,
                );
                cases.push(before);
            }
        }
        for k in [0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 65, 127, u64::MAX] {
            let shifted = Expr::unfolded(BinOp::Shl, x.clone(), c(k));
            cases.extend([
                Expr::unfolded(BinOp::Add, x.clone(), shifted.clone()),
                Expr::unfolded(BinOp::Sub, shifted.clone(), x.clone()),
                Expr::unfolded(BinOp::Mul, shifted, c(3)),
                Expr::unfolded(
                    BinOp::Shl,
                    Expr::unfolded(BinOp::Mul, x.clone(), c(3)),
                    c(k),
                ),
                Expr::unfolded(
                    BinOp::Or,
                    x.clone(),
                    Expr::unfolded(
                        BinOp::Shl,
                        Expr::unfolded(
                            BinOp::And,
                            Expr::unfolded(BinOp::Shr, x.clone(), c(k)),
                            c(mask),
                        ),
                        c(k),
                    ),
                ),
            ]);
        }
        for offset in [0, 1, 0x80, 0xffff_ffff, 1 << 63, u64::MAX] {
            for delta in [0, 1, 0x100, u64::MAX] {
                for outer in [BinOp::Add, BinOp::Sub] {
                    for inner in [BinOp::Add, BinOp::Sub] {
                        cases.push(Expr::unfolded(
                            outer,
                            Expr::unfolded(inner, x.clone(), c(offset)),
                            c(delta),
                        ));
                    }
                }
            }
        }
        for kept in [0, 1, 0x7f, 0xff, 0xffff, 0xffff_ffff, u64::MAX] {
            cases.extend([
                Expr::unfolded(
                    BinOp::And,
                    Expr::unfolded(BinOp::And, x.clone(), c(kept)),
                    c(mask),
                ),
                Expr::unfolded(
                    BinOp::And,
                    Expr::unfolded(
                        BinOp::Or,
                        Expr::unfolded(BinOp::And, x.clone(), c(!mask)),
                        y.clone(),
                    ),
                    c(kept),
                ),
            ]);
        }
        cases.push(Expr::unfolded(
            BinOp::Sub,
            c(0),
            Expr::unfolded(BinOp::Sub, c(0), x.clone()),
        ));
        for op in [
            BinOp::Add,
            BinOp::Sub,
            BinOp::Mul,
            BinOp::And,
            BinOp::Or,
            BinOp::Xor,
        ] {
            cases.push(Expr::unfolded(
                BinOp::And,
                Expr::unfolded(
                    op,
                    Expr::unfolded(
                        BinOp::And,
                        Expr::unfolded(BinOp::Add, x.clone(), c(1)),
                        c(0xffff_ffff),
                    ),
                    Expr::unfolded(
                        BinOp::And,
                        Expr::unfolded(BinOp::Sub, y.clone(), c(1)),
                        c(0xffff_ffff),
                    ),
                ),
                c(0xffff_ffff),
            ));
        }
        for bytes in [1, 2, 4, 8] {
            let low_mask = vlk_ir::ir::semantics::mask(u32::from(bytes) * 8);
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(Expr::unfolded(BinOp::And, x.clone(), c(low_mask))),
            });
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(Expr::unfolded(
                    BinOp::Or,
                    Expr::unfolded(BinOp::And, Expr::reg(0, 64), c(!0xffff_ffff)),
                    Expr::reg(1, 32),
                )),
            });
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(Expr::unfolded(BinOp::And, x.clone(), c(0))),
            });
            cases.push(Expr::SignExtend {
                width: bytes,
                value: Box::new(Expr::unfolded(
                    BinOp::Or,
                    Expr::unfolded(BinOp::And, x.clone(), c(!low_mask)),
                    y.clone(),
                )),
            });
            cases.push(Expr::unfolded(
                BinOp::And,
                Expr::Load {
                    addr: Box::new(x.clone()),
                    width: bytes,
                    signed: false,
                },
                c(low_mask),
            ));
        }
        for cond in CONDITIONS {
            cases.extend([
                select(cond, x.clone(), x.clone(), y.clone(), c(11)),
                select(cond, c(mask), c(0), x.clone(), y.clone()),
            ]);
            for inner in [cond, cond.invert()] {
                let nested = select(inner, x.clone(), y.clone(), c(1), c(2));
                cases.extend([
                    select(cond, x.clone(), y.clone(), c(0), nested.clone()),
                    select(cond, x.clone(), y.clone(), nested, x.clone()),
                ]);
            }
        }
        for (index, before) in cases.into_iter().enumerate() {
            let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(before.clone())]);
            vlk_analysis::passes::simplify::simplify(&mut ir);
            let StmtKind::Ret { value: after, .. } = &ir.blocks[0].stmts[0].kind else {
                panic!("return remains");
            };
            check_rewrite(
                &mut proofs,
                &format!("simplify/{bits}/{index}/{before:?}"),
                &before,
                after,
            );
        }
    }
    proofs.check();
}

#[test]
fn lane_identities_and_bit_counts_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        for lane in [
            LaneOp::Equal,
            LaneOp::GreaterEqualSigned,
            LaneOp::GreaterEqualUnsigned,
            LaneOp::Sub,
            LaneOp::GreaterSigned,
            LaneOp::GreaterUnsigned,
        ] {
            // As a rewrite of the operands leaves it; the constructor folds it.
            let before = Expr::Apply {
                op: Operation::Lanes(lane, bits),
                args: vec![Expr::reg(0, 64), Expr::reg(0, 64)],
            };
            let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(before.clone())]);
            vlk_analysis::passes::simplify::simplify(&mut ir);
            let StmtKind::Ret { value: after, .. } = &ir.blocks[0].stmts[0].kind else {
                panic!("return remains");
            };
            proofs.expression(format!("lanes/{bits}/{lane:?}"), &before, after, 64);
        }
    }
    for lane in [LaneOp::Sub, LaneOp::Equal] {
        let divided = Expr::unfolded(BinOp::DivU, Expr::reg(0, 64), Expr::reg(1, 64));
        let before = Expr::apply(Operation::Lanes(lane, 8), vec![divided.clone(), divided]);
        let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(before.clone())]);
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let StmtKind::Ret { value: after, .. } = &ir.blocks[0].stmts[0].kind else {
            panic!("return remains");
        };
        Proofs::kept(
            format!("lanes preserve division faults/{lane:?}"),
            &before,
            after,
        );
    }
    for args in [
        vec![Expr::reg(0, 64)],
        vec![Expr::reg(0, 64), Expr::reg(1, 64)],
    ] {
        let two_halves = args.len() == 2;
        let mut counts: Vec<Expr> = args
            .into_iter()
            .map(|arg| {
                Expr::apply(
                    Operation::Lanes(LaneOp::PopCount, 8),
                    vec![arg, Expr::number(0)],
                )
            })
            .collect();
        if counts.len() == 1 {
            counts.push(Expr::number(0));
        }
        let before = Expr::apply(
            Operation::SumLanesLong {
                bits: 8,
                signed: false,
            },
            counts,
        );
        let mut ir = FunctionIr::single_block(Isa::AArch64, vec![Stmt::ret(before.clone())]);
        vlk_analysis::passes::simplify::simplify(&mut ir);
        let StmtKind::Ret { value: after, .. } = &ir.blocks[0].stmts[0].kind else {
            panic!("return remains");
        };
        if !two_halves {
            proofs.expression("byte popcounts sum", &before, after, 64);
        } else {
            let expected = Expr::bin(
                BinOp::Add,
                Expr::apply(Operation::PopCount(64), vec![Expr::reg(0, 64)]),
                Expr::apply(Operation::PopCount(64), vec![Expr::reg(1, 64)]),
            );
            assert_eq!(after, &expected, "the two halves sum their own counts");
            let sum = Expr::unfolded(BinOp::Add, Expr::reg(0, 8), Expr::reg(1, 8));
            proofs.expression(
                "two byte-count sums fit the widened result",
                &Expr::unfolded(BinOp::And, sum.clone(), Expr::number(0xffff)),
                &sum,
                64,
            );
        }
    }
    proofs.check();
}

#[test]
fn assignment_rewrites_preserve_truncation() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let passes = [
        (
            "simplify",
            vlk_analysis::passes::simplify::simplify as fn(&mut FunctionIr),
        ),
        ("copies", vlk_analysis::passes::copies::copy_propagate),
        (
            "local copies",
            vlk_analysis::passes::copies::inline_local_copies,
        ),
        (
            "read once",
            vlk_analysis::passes::read_once::fold_values_read_once,
        ),
        ("CSE", vlk_analysis::passes::cse::cse),
        ("SSA ranges", |ir| {
            vlk_analysis::ssa::ranges::simplify(ir);
        }),
    ];
    for bits in [8, 16, 32, 64] {
        for read in [8, 16, 32, 64] {
            let mut values = vec![
                Expr::number(0),
                Expr::number(1),
                Expr::number(1u64 << (bits - 1)),
                Expr::number(u64::MAX),
                Expr::reg(0, 64),
                Expr::unfolded(BinOp::Add, Expr::reg(0, 64), Expr::reg(1, 64)),
                Expr::SignExtend {
                    value: Box::new(Expr::reg(0, 64)),
                    width: bits / 8,
                },
            ];
            for op in [BinOp::Sar, BinOp::And, BinOp::Sub] {
                values.push(Expr::unfolded(op, Expr::reg(0, bits), Expr::number(1)));
            }
            for (index, assigned) in values.into_iter().enumerate() {
                for (name, pass) in passes {
                    // Values read once fold only from variables.
                    let register = if name == "read once" {
                        vlk_ir::ir::VARIABLE_BASE
                    } else {
                        3
                    };
                    let reg = Expr::reg(register, read);
                    let mut uses = vec![reg.clone()];
                    for op in [BinOp::Add, BinOp::Sar, BinOp::DivS, BinOp::ModS] {
                        uses.push(Expr::unfolded(op, reg.clone(), Expr::number(3)));
                    }
                    for cond in CONDITIONS {
                        uses.push(select(
                            cond,
                            reg.clone(),
                            Expr::number(0xff),
                            Expr::number(1),
                            Expr::number(0),
                        ));
                    }
                    // A subtree read twice is shared.
                    let twice = Expr::unfolded(BinOp::Sar, reg.clone(), Expr::number(3));
                    uses.push(Expr::unfolded(BinOp::Mul, twice.clone(), twice));
                    for (use_index, value) in uses.into_iter().enumerate() {
                        let before = FunctionIr::single_block(
                            Isa::X86_64,
                            vec![
                                Stmt::assign(
                                    RegRef {
                                        index: register,
                                        width: bits,
                                    },
                                    assigned.clone(),
                                ),
                                Stmt::ret(value),
                            ],
                        );
                        let mut after = before.clone();
                        pass(&mut after);
                        proofs.program(
                            format!("{name}/{bits}/{read}/{index}/{use_index}"),
                            &before.blocks[0].stmts,
                            &after.blocks[0].stmts,
                        );
                    }
                }
            }
        }
    }
    proofs.check();
}

#[test]
fn nested_frame_offsets_and_alias_differences_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for isa in [Isa::I386, Isa::Arm32] {
        let sp = vlk_arch::arch::stack_pointer(isa);
        for first in [-512i64, -13, 0, 4, 256] {
            for second in [-32i64, 0, 12, 1024] {
                let nested = Expr::unfolded(
                    BinOp::Sub,
                    Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(first as u64)),
                    Expr::number(second as u64),
                );
                let offset = vlk_analysis::passes::frame_slots::frame_slot(&nested, 0, sp).unwrap();
                let canonical =
                    Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
                proofs.expression(
                    format!("frame offset/{isa:?}/{first}/{second}"),
                    &nested,
                    &canonical,
                    64,
                );
                let before = FunctionIr::single_block(
                    isa,
                    vec![
                        Stmt::assign(
                            RegRef {
                                index: 0,
                                width: 64,
                            },
                            nested,
                        ),
                        Stmt::assign(
                            RegRef {
                                index: 1,
                                width: 64,
                            },
                            Expr::unfolded(BinOp::Add, Expr::reg(sp, 64), Expr::number(7)),
                        ),
                        Stmt::ret(Expr::unfolded(
                            BinOp::Sub,
                            Expr::reg(0, 64),
                            Expr::reg(1, 64),
                        )),
                    ],
                );
                let mut after = before.clone();
                vlk_analysis::passes::frame_slots::settle(&mut after);
                proofs.program(
                    format!("frame aliases/{isa:?}/{first}/{second}"),
                    &before.blocks[0].stmts,
                    &after.blocks[0].stmts,
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn an_operation_names_a_long_argument_and_means_what_it_does_inline() {
    let apply = |op, arg: Expr| Expr::Apply {
        op,
        args: vec![arg],
    };
    let count = |arg| apply(Operation::CountLeadingZeros(64), arg);
    // Each count repeats its argument for every bit: four inline would be
    // some 64^4 copies of the innermost.
    let sum = Expr::unfolded(BinOp::Add, Expr::reg(0, 64), Expr::reg(1, 64));
    let nested = count(count(count(count(Expr::unfolded(
        BinOp::Mul,
        sum.clone(),
        sum,
    )))));
    assert!(term(&nested).len() < 100_000);

    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let long = Value {
        term: "(bvadd (bvmul r0 #x9e3779b97f4a7c15) (bvxor r1 (bvlshr r2 #x0000000000000007)))"
            .to_owned(),
        defined: "true".to_owned(),
    };
    for op in [
        Operation::CountLeadingZeros(64),
        Operation::CountLeadingZeros(32),
        Operation::CountTrailingZeros(64),
        Operation::ReverseBits(32),
        Operation::PopCount(64),
    ] {
        let named = applied(op, std::slice::from_ref(&long));
        let inline = operation(op, std::slice::from_ref(&long));
        proofs.predicate(format!("{op:?} of a named argument"), &named, &inline);
        // A name inside the argument of another is the inner one's own.
        let outer = applied(
            op,
            &[Value {
                term: named.clone(),
                defined: "true".to_owned(),
            }],
        );
        let outer_inline = operation(
            op,
            &[Value {
                term: inline,
                defined: "true".to_owned(),
            }],
        );
        proofs.predicate(format!("{op:?} of itself"), &outer, &outer_inline);
    }
    let short = Value {
        term: "r0".to_owned(),
        defined: "true".to_owned(),
    };
    assert_eq!(
        applied(Operation::ReverseBits(8), std::slice::from_ref(&short)),
        operation(Operation::ReverseBits(8), std::slice::from_ref(&short))
    );
    proofs.check();
}

#[test]
fn a_reciprocal_estimate_reads_its_operand_a_few_times() {
    // The estimate is a decision over nine bits of its operand; written out at
    // each of its branches, the operand was read some thousand times, and a
    // Newton-Raphson step on the estimate repeated the whole of it again.
    for square_root in [false, true] {
        for of in [
            Estimated::Fraction,
            Estimated::Single { flushed: true },
            Estimated::Single { flushed: false },
            Estimated::Double,
        ] {
            let estimate = Expr::Apply {
                op: Operation::ReciprocalEstimate { square_root, of },
                args: vec![Expr::reg(7, 64)],
            };
            let reads = term(&estimate).matches("r7").count();
            assert!(reads <= 16, "{square_root} {of:?}: {reads}");
        }
    }
}

#[test]
#[should_panic(expected = "rule left every case as it was")]
fn a_rule_check_fails_when_the_rule_never_fires() {
    let mut proofs = Proofs::default();
    let x = Expr::reg(0, 64);
    proofs.expression("rule/a", &x, &x, 64);
    proofs.expression("rule/b", &x, &x, 64);
    proofs.check();
}

#[test]
#[should_panic(expected = "a case it must rewrite")]
fn a_case_that_must_be_rewritten_fails_when_left_as_it_was() {
    let mut proofs = Proofs::default();
    let x = Expr::reg(0, 64);
    proofs.expression(
        "rule/fired",
        &x,
        &Expr::unfolded(BinOp::Or, x.clone(), x.clone()),
        64,
    );
    proofs.rewritten("rule/left", &x, &x, 64);
    proofs.check();
}

#[test]
#[should_panic(expected = "must leave this case as it is")]
fn a_case_the_rule_must_keep_fails_when_rewritten() {
    let x = Expr::reg(0, 64);
    Proofs::kept("keep", &x, &Expr::unfolded(BinOp::Or, x.clone(), x.clone()));
}

#[test]
fn every_kind_of_obligation_refutes_a_wrong_rewrite() {
    if !Proofs::available() {
        return;
    }
    let (x, y) = (Expr::reg(0, 64), Expr::reg(1, 64));
    let ret = |value| Stmt::ret(value);
    let assign = |value| {
        Stmt::assign(
            RegRef {
                index: 3,
                width: 64,
            },
            value,
        )
    };
    let store = |value| Stmt::store(y.clone(), value, 8);
    let function = |stmts| FunctionIr::single_block(Isa::X86_64, stmts);
    let sum = Expr::unfolded(BinOp::Add, x.clone(), y.clone());
    let difference = Expr::unfolded(BinOp::Sub, x.clone(), y.clone());
    let quotient = Expr::unfolded(BinOp::DivU, x.clone(), y.clone());
    type Obligation<'a> = Box<dyn Fn(&mut Proofs) + 'a>;
    let cases: [(&str, Obligation); 6] = [
        (
            "expression value",
            Box::new(|proofs| proofs.expression("wrong", &sum, &difference, 64)),
        ),
        (
            "expression low bits",
            Box::new(|proofs| {
                let wrong = Expr::unfolded(BinOp::Xor, sum.clone(), Expr::number(1 << 31));
                proofs.expression("wrong", &sum, &wrong, 32);
            }),
        ),
        (
            "expression defined where the original is not",
            Box::new(|proofs| proofs.expression("wrong", &quotient, &Expr::number(0), 64)),
        ),
        (
            "program",
            Box::new(|proofs| {
                proofs.program(
                    "wrong".to_owned(),
                    &[assign(sum.clone()), ret(Expr::reg(3, 64))],
                    &[assign(difference.clone()), ret(Expr::reg(3, 64))],
                );
            }),
        ),
        (
            "function memory",
            Box::new(|proofs| {
                proofs.function(
                    "wrong",
                    &function(vec![store(sum.clone()), ret(x.clone())]),
                    &function(vec![store(difference.clone()), ret(x.clone())]),
                );
            }),
        ),
        (
            "function return value",
            Box::new(|proofs| {
                proofs.function_return_value(
                    "wrong",
                    &function(vec![ret(sum.clone())]),
                    &function(vec![ret(difference.clone())]),
                );
            }),
        ),
    ];
    for (name, add) in cases {
        let mut proofs = Proofs::default();
        add(&mut proofs);
        assert_eq!(proofs.cases.len(), 1, "{name}");
        proofs.refuted().check();
    }
}

/// Two words a machine with 32-bit pointers writes at `p` and `p + 4` lie together even
/// where the second address wraps; a machine with 64-bit pointers whose code masks that
/// address writes the second word elsewhere there.
#[test]
fn word_stores_join_where_addresses_wrap() {
    if !Proofs::available() {
        return;
    }
    let store = |addr, value, width| Stmt::store(addr, value, width);
    let word = |register| Expr::reg(register, 32);
    let next = Expr::unfolded(
        BinOp::And,
        Expr::unfolded(BinOp::Add, Expr::reg(0, 64), Expr::number(4)),
        Expr::number(0xffff_ffff),
    );
    let pair = vec![store(Expr::reg(0, 64), word(1), 4), store(next, word(2), 4)];
    let whole = Expr::unfolded(
        BinOp::Or,
        Expr::unfolded(BinOp::Shl, word(2), Expr::number(32)),
        word(1),
    );
    let joined = vec![store(Expr::reg(0, 64), whole, 8)];
    let proofs = |isa| {
        let function = |stmts: &[Stmt]| {
            let mut stmts = stmts.to_vec();
            stmts.push(Stmt::ret(Expr::number(0)));
            FunctionIr::single_block(isa, stmts)
        };
        let mut proofs = Proofs::default();
        proofs.function("joined words", &function(&pair), &function(&joined));
        proofs
    };
    proofs(Isa::Arm32).check();
    proofs(Isa::X86_64).refuted().check();
}

/// The word at the lower address is the high one of a doubleword on a big-endian
/// target, and its low half lies two bytes past its address.
#[test]
fn functions_read_and_write_memory_in_their_byte_order() {
    if !Proofs::available() {
        return;
    }
    let at = |offset| Expr::unfolded(BinOp::Add, Expr::reg(0, 64), Expr::number(offset));
    let word = |register| Expr::reg(register, 32);
    let load = |offset, width| Expr::Load {
        addr: Box::new(at(offset)),
        width,
        signed: false,
    };
    let joined = |high, low| {
        let high = Expr::unfolded(BinOp::Shl, word(high), Expr::number(32));
        Expr::unfolded(BinOp::Or, high, word(low))
    };
    let half = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff));
    let words = |ret| {
        vec![
            Stmt::store(at(0), word(1), 4),
            Stmt::store(at(4), word(2), 4),
            Stmt::ret(ret),
        ]
    };
    for big_endian in [false, true] {
        let (high, low, past) = if big_endian { (1, 2, 2) } else { (2, 1, 0) };
        let function = |stmts| {
            let mut ir = FunctionIr::single_block(Isa::Arm32, stmts);
            ir.big_endian = big_endian;
            ir
        };
        let whole = |high, low| {
            let store = Stmt::store(at(0), joined(high, low), 8);
            function(vec![store, Stmt::ret(joined(high, low))])
        };
        let stored = function(words(load(0, 8)));
        let masked = function(vec![Stmt::ret(half(load(0, 4)))]);
        let narrow = |past| function(vec![Stmt::ret(load(past, 2))]);
        let mut right = Proofs::default();
        right.function(format!("words/{big_endian}"), &stored, &whole(high, low));
        right.function(format!("half/{big_endian}"), &masked, &narrow(past));
        right.check();
        let mut wrong = Proofs::default();
        wrong.function(format!("words/{big_endian}"), &stored, &whole(low, high));
        wrong.function(format!("half/{big_endian}"), &masked, &narrow(2 - past));
        wrong.refuted().check();
    }
}

/// A new z3 is judged by this test without [`HORN_OPTIONS`]: 5.4.1 fails it so.
#[test]
fn horn_clauses_a_loop_breaks_are_not_satisfiable() {
    use std::io::Write as _;
    use std::process::{Command, Stdio};
    if !z3_available("Horn clauses") {
        return;
    }
    // x counts from 0 to `bound`; only below 4 is it its own low two bits.
    let answer = |bound: u32| {
        let mut z3 = Command::new("z3")
            .args(["-in", "-smt2", "-T:60"])
            .args(HORN_OPTIONS)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("z3");
        write!(
            z3.stdin.take().expect("its input"),
            "(set-logic HORN)\n(declare-fun p ((_ BitVec 13)) Bool)\n\
             (assert (p (_ bv0 13)))\n\
             (assert (forall ((x (_ BitVec 13))) (=> (and (p x) (bvult x (_ bv{bound} 13))) \
             (p (bvadd x (_ bv1 13))))))\n\
             (assert (forall ((x (_ BitVec 13))) (=> (and (p x) \
             (not (= ((_ zero_extend 11) ((_ extract 1 0) x)) x))) false)))\n(check-sat)\n"
        )
        .expect("z3 reads the clauses");
        let output = z3.wait_with_output().expect("z3 answers");
        String::from_utf8_lossy(&output.stdout).trim().to_owned()
    };
    assert_eq!(answer(3), "sat");
    assert_eq!(answer(4), "unsat");
}
