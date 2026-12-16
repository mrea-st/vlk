use super::*;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Cond, RegRef};
use vlk_smt::smt::{self, Proofs, raw_bin};

fn assign(index: u16, width: u8, value: Expr) -> Stmt {
    Stmt::Assign {
        dest: RegRef { index, width },
        value,
        at: None,
    }
}

fn selected(cond: Cond, value: Expr, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond,
        lhs: Box::new(value),
        rhs: Box::new(Expr::Const(0)),
        then: Box::new(then),
        els: Box::new(els),
    }
}

#[test]
fn signed_power_of_two_chain_matchers_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let mut accepted = 0;
    for bits in [32, 64] {
        for shift in [1, 2, 7, 16, 30] {
            let divisor = 1u64 << shift;
            let x = Expr::reg(0, bits);
            for cond in [Cond::Ge, Cond::Lt] {
                let adjusted = raw_bin(BinOp::Add, x.clone(), Expr::Const(divisor - 1));
                let (then, els) = if cond == Cond::Ge {
                    (x.clone(), Expr::reg(2, bits))
                } else {
                    (Expr::reg(2, bits), x.clone())
                };
                let select = selected(cond, x.clone(), then, els);
                for remainder in [false, true] {
                    let mut statements = vec![
                        assign(2, bits, adjusted.clone()),
                        assign(3, bits, select.clone()),
                    ];
                    if remainder {
                        statements.push(assign(
                            4,
                            bits,
                            raw_bin(
                                BinOp::And,
                                Expr::reg(3, bits),
                                Expr::Const(divisor.wrapping_neg()),
                            ),
                        ));
                        statements.push(assign(
                            5,
                            bits,
                            raw_bin(BinOp::Sub, x.clone(), Expr::reg(4, bits)),
                        ));
                    } else {
                        statements.push(assign(
                            5,
                            bits,
                            raw_bin(BinOp::Sar, Expr::reg(3, bits), Expr::Const(shift)),
                        ));
                    }
                    let at = statements.len() - 1;
                    let replacement = raw_bin(
                        if remainder { BinOp::ModS } else { BinOp::DivS },
                        x.clone(),
                        Expr::Const(divisor),
                    );
                    assert!(
                        proof::equivalent(&statements, at, &replacement),
                        "power-of-two proof must accept {bits}/{shift}/{cond:?}/{remainder}"
                    );
                    let matcher = if remainder {
                        signed_select_mod_chain(&statements, 0)
                    } else {
                        signed_select_chain(&statements, 0)
                    };
                    assert!(matcher.is_some(), "chain matcher must accept the template");
                    statements.push(Stmt::Ret {
                        value: Expr::reg(5, bits),
                        at: None,
                    });
                    let before = FunctionIr::single_block(Isa::AArch64, statements);
                    let mut after = before.clone();
                    recover_divisions(&mut after);
                    assert_ne!(
                        before.render(),
                        after.render(),
                        "real pass must replace the chain"
                    );
                    proofs.function(
                        format!("power-of-two chain/{bits}/{shift}/{cond:?}/{remainder}"),
                        &before,
                        &after,
                    );
                    accepted += 1;
                }
            }
            let statements = vec![
                assign(2, bits, raw_bin(BinOp::Sub, Expr::Const(0), x.clone())),
                assign(
                    3,
                    bits,
                    raw_bin(BinOp::And, x.clone(), Expr::Const(divisor - 1)),
                ),
                assign(
                    4,
                    bits,
                    raw_bin(BinOp::And, Expr::reg(2, bits), Expr::Const(divisor - 1)),
                ),
                assign(
                    5,
                    bits,
                    selected(
                        Cond::Lt,
                        raw_bin(BinOp::Sub, Expr::Const(0), x.clone()),
                        Expr::reg(3, bits),
                        raw_bin(BinOp::Sub, Expr::Const(0), Expr::reg(4, bits)),
                    ),
                ),
                Stmt::Ret {
                    value: Expr::reg(5, bits),
                    at: None,
                },
            ];
            assert!(
                conditional_negation_chain(&statements, 3).is_some(),
                "sign-select matcher accepts"
            );
            let before = FunctionIr::single_block(Isa::AArch64, statements);
            let mut after = before.clone();
            recover_divisions(&mut after);
            assert_ne!(
                before.render(),
                after.render(),
                "sign-select pass must replace"
            );
            proofs.function(format!("negated remainder/{bits}/{shift}"), &before, &after);
        }
    }
    assert_eq!(accepted, 40);
    proofs.check();
}

#[test]
fn reciprocal_matchers_keep_their_certified_expression_shapes() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [32, 64] {
        for signed in [false, true] {
            let (magic, shift) = match (bits, signed) {
                (32, false) => (0xaaaa_aaab, 33),
                (32, true) => (0x5555_5556, 32),
                (64, false) => (0xaaaa_aaaa_aaaa_aaab, 65),
                _ => (0x5555_5555_5555_5556, 64),
            };
            let x = Expr::reg(0, bits);
            let source = if signed && bits == 32 {
                Expr::SignExtend {
                    value: Box::new(x.clone()),
                    width: 4,
                }
            } else {
                x.clone()
            };
            let product_op = if bits == 32 {
                BinOp::Mul
            } else if signed {
                BinOp::MulHighS
            } else {
                BinOp::MulHigh
            };
            let product = raw_bin(product_op, source, Expr::Const(magic));
            let mut statements = vec![assign(3, 64, product)];
            if signed {
                statements.push(assign(
                    4,
                    64,
                    raw_bin(BinOp::Shr, Expr::reg(3, 64), Expr::Const(63)),
                ));
                if bits == 32 {
                    statements.push(assign(
                        6,
                        64,
                        raw_bin(BinOp::Shr, Expr::reg(3, 64), Expr::Const(32)),
                    ));
                }
                statements.push(assign(
                    5,
                    bits,
                    raw_bin(
                        BinOp::Add,
                        Expr::reg(if bits == 32 { 6 } else { 3 }, bits),
                        Expr::reg(4, bits),
                    ),
                ));
            } else {
                statements.push(assign(
                    5,
                    bits,
                    raw_bin(
                        BinOp::Shr,
                        Expr::reg(3, 64),
                        Expr::Const(if bits == 32 { shift } else { shift - 64 }),
                    ),
                ));
            }
            let at = statements.len() - 1;
            let replacement = raw_bin(
                if signed { BinOp::DivS } else { BinOp::DivU },
                x.clone(),
                Expr::Const(3),
            );
            assert!(
                proof::equivalent(&statements, at, &replacement),
                "reciprocal normalizer must accept {bits}/{signed}"
            );
            if bits == 32 && signed {
                assert!(signed_chain(&statements, 0, 3, magic, 32).is_some());
                assert!(widened_signed_site(&statements, 0).is_some());
            } else if signed {
                assert!(signed64_chain(&statements, 0, 3, magic, 64, true).is_some());
            } else if bits == 64 {
                assert!(unsigned64_chain(&statements, 0, 3, magic, 64).is_some());
            }
            statements.push(Stmt::Ret {
                value: Expr::reg(5, bits),
                at: None,
            });
            let before = FunctionIr::single_block(Isa::AArch64, statements);
            let mut after = before.clone();
            recover_divisions(&mut after);
            let expected = FunctionIr::single_block(
                Isa::AArch64,
                vec![
                    assign(5, bits, replacement),
                    Stmt::Ret {
                        value: Expr::reg(5, bits),
                        at: None,
                    },
                ],
            );
            // The matcher must produce exactly the independently specified
            // quotient, not merely modify an unrelated statement.
            proofs.function(
                format!("reciprocal output/{bits}/{signed}"),
                &expected,
                &after,
            );
            assert_ne!(
                before.render(),
                after.render(),
                "reciprocal pass must change"
            );
            let power = 1u128 << shift;
            let limit = 1u128 << if signed { bits - 1 } else { bits };
            let x = "(+ (* q 3) r)";
            let domain = format!("(and (>= q 0) (>= r 0) (< r 3) (< {x} {limit}))");
            proofs.predicate(format!("matched reciprocal certificate/{bits}/{signed}"), "true", &format!("(=> {domain} (and (<= (* q {power}) (* {x} {magic})) (< (* {x} {magic}) (* (+ q 1) {power}))))"));
            if signed {
                let domain = format!("(and (>= q 0) (>= r 0) (< r 3) (> {x} 0) (<= {x} {limit}))");
                proofs.predicate(format!("matched negative certificate/{bits}"), "true", &format!("(=> {domain} (and (< (* q {power}) (* {x} {magic})) (<= (* {x} {magic}) (* (+ q 1) {power}))))"));
            }
        }
    }
    proofs.check();
}

#[test]
fn multiply_back_remainder_matchers_preserve_symbolic_dividends() {
    use rustc_hash::FxHashSet;

    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [32, 64] {
        for signed in [false, true] {
            for divisor in [2, 8, 128, 1 << 30] {
                let x = Expr::reg(0, bits);
                let quotient = raw_bin(
                    if signed { BinOp::DivS } else { BinOp::DivU },
                    x.clone(),
                    Expr::Const(divisor),
                );
                let expected = remainder(x.clone(), divisor, !signed);
                let mut statements = vec![assign(3, bits, quotient.clone())];
                if signed {
                    statements.push(assign(
                        7,
                        bits,
                        raw_bin(
                            BinOp::Shr,
                            Expr::reg(3, bits),
                            Expr::Const(u64::from(bits) - 1),
                        ),
                    ));
                }
                statements.push(assign(4, bits, Expr::reg(3, bits)));
                statements.push(assign(
                    5,
                    bits,
                    raw_bin(BinOp::Mul, Expr::reg(4, bits), Expr::Const(divisor)),
                ));
                let at = statements.len();
                statements.push(assign(
                    6,
                    bits,
                    raw_bin(BinOp::Sub, x.clone(), Expr::reg(5, bits)),
                ));
                let (matched_at, consumed, matched_divisor, matched_signed, width) =
                    remainder_scan(&statements, 0, 3).expect("multiply-back chain must match");
                assert_eq!(
                    (matched_at, matched_divisor, matched_signed, width),
                    (at, divisor, signed, u64::from(bits))
                );
                assert_eq!(consumed.len(), at - 1);
                assert!(proof::checked(&statements, 0, at, expected.clone()).is_some());
                statements.push(Stmt::Ret {
                    value: Expr::reg(6, bits),
                    at: None,
                });
                proofs.program(
                    format!("remainder scan/{bits}/{signed}/{divisor}"),
                    &statements,
                    &[Stmt::Ret {
                        value: expected.clone(),
                        at: None,
                    }],
                );

                for named_divisor in [false, true] {
                    let mut statements = vec![assign(3, bits, quotient.clone())];
                    if named_divisor {
                        statements.push(assign(4, bits, Expr::Const(divisor)));
                    }
                    let factor = if named_divisor {
                        Expr::reg(4, bits)
                    } else {
                        Expr::Const(divisor)
                    };
                    let at = statements.len();
                    statements.push(assign(
                        6,
                        bits,
                        raw_bin(
                            BinOp::Sub,
                            x.clone(),
                            raw_bin(BinOp::Mul, Expr::reg(3, bits), factor),
                        ),
                    ));
                    let mut replacements = vec![(0, quotient.clone())];
                    let mut consumed = FxHashSet::default();
                    apply_remainder_follows(
                        &statements,
                        &mut consumed,
                        &mut replacements,
                        &mut FxHashSet::default(),
                        &mut Vec::new(),
                        &mut Vec::new(),
                    );
                    let [(0, _), (matched_at, actual)] = replacements.as_slice() else {
                        panic!("following remainder must be replaced");
                    };
                    assert_eq!(*matched_at, at);
                    assert_eq!(*actual, expected);
                    statements.push(Stmt::Ret {
                        value: Expr::reg(6, bits),
                        at: None,
                    });
                    proofs.program(
                        format!("following remainder/{bits}/{signed}/{divisor}/{named_divisor}"),
                        &statements,
                        &[Stmt::Ret {
                            value: actual.clone(),
                            at: None,
                        }],
                    );
                    let wrong = remainder(x.clone(), divisor * 2, !signed);
                    proofs.counterexample(
                        format!(
                            "wrong remainder divisor/{bits}/{signed}/{divisor}/{named_divisor}"
                        ),
                        &smt::low(&smt::term(actual), u32::from(bits)),
                        &smt::low(&smt::term(&wrong), u32::from(bits)),
                    );
                }
                proofs.counterexample(
                    format!("wrong scan sign/{bits}/{signed}/{divisor}"),
                    &smt::low(&smt::term(&expected), u32::from(bits)),
                    &smt::low(
                        &smt::term(&raw_bin(BinOp::Sub, Expr::Const(0), expected)),
                        u32::from(bits),
                    ),
                );
            }
        }
    }
    proofs.check();
}

#[test]
fn every_signed_power_of_two_chain_in_a_block_is_recovered() {
    // r5 = x0 / 4 and r9 = x1 / 8 in one block, then the same with `%`.
    for remainder in [false, true] {
        let mut statements = Vec::new();
        for (x, base, shift) in [(0u16, 2u16, 2u64), (1, 6, 3)] {
            let divisor = 1u64 << shift;
            let value = Expr::reg(x, 64);
            statements.push(assign(
                base,
                64,
                raw_bin(BinOp::Add, value.clone(), Expr::Const(divisor - 1)),
            ));
            statements.push(assign(
                base + 1,
                64,
                selected(Cond::Ge, value.clone(), value.clone(), Expr::reg(base, 64)),
            ));
            if remainder {
                statements.push(assign(
                    base + 2,
                    64,
                    raw_bin(
                        BinOp::And,
                        Expr::reg(base + 1, 64),
                        Expr::Const(divisor.wrapping_neg()),
                    ),
                ));
                statements.push(assign(
                    base + 3,
                    64,
                    raw_bin(BinOp::Sub, value, Expr::reg(base + 2, 64)),
                ));
            } else {
                statements.push(assign(
                    base + 3,
                    64,
                    raw_bin(BinOp::Sar, Expr::reg(base + 1, 64), Expr::Const(shift)),
                ));
            }
        }
        statements.push(Stmt::Ret {
            value: raw_bin(BinOp::Xor, Expr::reg(5, 64), Expr::reg(9, 64)),
            at: None,
        });
        let before = FunctionIr::single_block(Isa::AArch64, statements);
        let mut after = before.clone();
        recover_divisions(&mut after);
        let op = if remainder { BinOp::ModS } else { BinOp::DivS };
        let recovered = after.blocks[0]
            .stmts
            .iter()
            .filter(|stmt| matches!(stmt, Stmt::Assign { value: Expr::Bin { op: found, .. }, .. } if *found == op))
            .count();
        assert_eq!(recovered, 2, "{remainder}: {}", after.render());
        if Proofs::available() {
            let mut proofs = Proofs::default();
            proofs.function(format!("two chains/{remainder}"), &before, &after);
            proofs.check();
        }
    }
}

/// A signed 32-bit division by a negative constant as compilers write it,
/// with the remainder the C `%` gives beside it. Whether the pass recovers
/// a division or keeps the chain, every dividend must keep its result,
/// the most negative one included.
#[test]
fn negative_divisors_keep_every_quotient_and_remainder() {
    let x = || Expr::reg(0, 32);
    let reg = |index| Expr::reg(index, 32);
    // q = mulhs(x, 0x55555555) - x; q >>= 1; q += q >>> 31: x / -3.
    let by_minus_three = vec![
        assign(
            3,
            64,
            raw_bin(
                BinOp::Mul,
                Expr::SignExtend {
                    value: Box::new(x()),
                    width: 4,
                },
                Expr::Const(0x5555_5555),
            ),
        ),
        assign(
            6,
            64,
            raw_bin(BinOp::Shr, Expr::reg(3, 64), Expr::Const(32)),
        ),
        assign(7, 32, raw_bin(BinOp::Sub, reg(6), x())),
        assign(8, 32, raw_bin(BinOp::Sar, reg(7), Expr::Const(1))),
        assign(9, 32, raw_bin(BinOp::Shr, reg(8), Expr::Const(31))),
        assign(5, 32, raw_bin(BinOp::Add, reg(8), reg(9))),
    ];
    // x % -3 == x - (x / -3) * -3 == x + 3 * (x / -3).
    let mut remainder_by_minus_three = by_minus_three.clone();
    remainder_by_minus_three.extend([
        assign(
            10,
            32,
            raw_bin(
                BinOp::Add,
                reg(5),
                raw_bin(BinOp::Shl, reg(5), Expr::Const(1)),
            ),
        ),
        assign(11, 32, raw_bin(BinOp::Add, x(), reg(10))),
    ]);
    // -((x + ((x >> 31) >>> 30)) >> 2): x / -4.
    let by_minus_four = vec![
        assign(2, 32, raw_bin(BinOp::Sar, x(), Expr::Const(31))),
        assign(3, 32, raw_bin(BinOp::Shr, reg(2), Expr::Const(30))),
        assign(10, 32, raw_bin(BinOp::Add, x(), reg(3))),
        assign(6, 32, raw_bin(BinOp::Sar, reg(10), Expr::Const(2))),
        assign(5, 32, raw_bin(BinOp::Sub, Expr::Const(0), reg(6))),
    ];
    type Reference = fn(i32) -> i32;
    let rows: [(&str, Vec<Stmt>, u16, Reference); 3] = [
        ("x / -3", by_minus_three, 5, |x| x / -3),
        ("x % -3", remainder_by_minus_three, 11, |x| x % -3),
        ("x / -4", by_minus_four, 5, |x| x / -4),
    ];
    let mut proofs = Proofs::available().then(Proofs::default);
    for (name, mut statements, result, reference) in rows {
        statements.push(Stmt::Ret {
            value: Expr::reg(result, 32),
            at: None,
        });
        let before = FunctionIr::single_block(Isa::X86_64, statements);
        let mut after = before.clone();
        recover_divisions(&mut after);
        for dividend in [
            0,
            1,
            2,
            3,
            -1,
            -2,
            -3,
            -4,
            7,
            -7,
            i32::MAX,
            i32::MIN,
            i32::MIN + 1,
        ] {
            let run = |ir: &FunctionIr| {
                vlk_eval::eval::run(
                    ir,
                    &vlk_eval::eval::Setup {
                        seed: 0,
                        convention: vlk_eval::eval::Convention {
                            arguments: &[],
                            clobbered: &[],
                        },
                        registers: &[(0, u64::from(dividend as u32))],
                        memory: &[],
                        step_limit: 64,
                    },
                )
            };
            let expected = u64::from(reference(dividend) as u32);
            assert!(
                matches!(run(&before), vlk_eval::eval::Outcome::Return { value, .. } if value == expected),
                "{name}: the chain itself, at {dividend}"
            );
            assert_eq!(
                run(&after),
                run(&before),
                "{name} at {dividend}: {}",
                after.render()
            );
        }
        // A recovered division is proved through its reciprocal's
        // certificate in `reciprocals_of_either_sign_become_divisions`.
        if let Some(proofs) = &mut proofs
            && !divides(&after)
        {
            proofs.function(format!("negative divisor/{name}"), &before, &after);
        }
    }
    if let Some(proofs) = proofs {
        proofs.check();
    }
}

/// Whether `ir` divides by a constant of either sign.
fn divides(ir: &FunctionIr) -> bool {
    fn within(expr: &Expr) -> bool {
        matches!(
            expr,
            Expr::Bin {
                op: BinOp::DivS | BinOp::ModS,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(_))
        ) || vlk_ir::ir::visit::children(expr).into_iter().any(within)
    }
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| stmt.operands().into_iter().any(within))
}

#[test]
fn reciprocals_of_either_sign_become_divisions() {
    let sext = |value: Expr| Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    };
    let x32 = || Expr::reg(0, 32);
    // The high half of the 64-bit product of x and c, corrected by x or not,
    // shifted, with its sign added.
    let corrected = |magic: u64, correction: Option<BinOp>, shift: u64| {
        let mut statements = vec![
            assign(9, 64, raw_bin(BinOp::Mul, sext(x32()), Expr::Const(magic))),
            assign(
                10,
                64,
                raw_bin(BinOp::Shr, Expr::reg(9, 64), Expr::Const(32)),
            ),
        ];
        let mut floor = 10;
        if let Some(op) = correction {
            statements.push(assign(11, 32, raw_bin(op, Expr::reg(10, 32), x32())));
            floor = 11;
        }
        let floor = Expr::reg(floor, 32);
        statements.extend([
            assign(12, 32, raw_bin(BinOp::Shr, floor.clone(), Expr::Const(31))),
            assign(13, 32, raw_bin(BinOp::Sar, floor, Expr::Const(shift))),
            assign(
                8,
                32,
                raw_bin(BinOp::Add, Expr::reg(13, 32), Expr::reg(12, 32)),
            ),
        ]);
        statements
    };
    // The whole 64-bit product shifted, with its own sign bit added.
    let wide_product = |magic: u64, shift: u64| {
        vec![
            assign(9, 64, raw_bin(BinOp::Mul, sext(x32()), Expr::Const(magic))),
            assign(
                10,
                64,
                raw_bin(BinOp::Sar, Expr::reg(9, 64), Expr::Const(shift)),
            ),
            assign(
                11,
                64,
                raw_bin(BinOp::Shr, Expr::reg(9, 64), Expr::Const(63)),
            ),
            assign(
                8,
                32,
                raw_bin(BinOp::Add, Expr::reg(10, 32), Expr::reg(11, 32)),
            ),
        ]
    };
    // The signed high half of x times c, corrected by x or not, shifted,
    // with its sign added.
    let high_half = |magic: u64, correction: Option<BinOp>, shift: u64| {
        let x = || Expr::reg(0, 64);
        let mut statements = vec![assign(
            10,
            64,
            raw_bin(BinOp::MulHighS, x(), Expr::Const(magic)),
        )];
        let mut floor = 10;
        if let Some(op) = correction {
            statements.push(assign(11, 64, raw_bin(op, Expr::reg(10, 64), x())));
            floor = 11;
        }
        let floor = Expr::reg(floor, 64);
        statements.extend([
            assign(12, 64, raw_bin(BinOp::Shr, floor.clone(), Expr::Const(63))),
            assign(13, 64, raw_bin(BinOp::Sar, floor, Expr::Const(shift))),
            assign(
                8,
                64,
                raw_bin(BinOp::Add, Expr::reg(13, 64), Expr::reg(12, 64)),
            ),
        ]);
        statements
    };
    // Each chain, its width and divisor, and the reciprocal `m / 2^s` it
    // takes: the magnitude of `m`, and `s`.
    let rows: [(Vec<Stmt>, u8, i64, u128, u32); 8] = [
        (
            corrected(0x5555_5555, Some(BinOp::Sub), 1),
            32,
            -3,
            0xaaaa_aaab,
            33,
        ),
        (
            corrected(0x6db6_db6d, Some(BinOp::Sub), 2),
            32,
            -7,
            0x9249_2493,
            34,
        ),
        (
            corrected(0xffff_ffff_9249_2493, Some(BinOp::Add), 2),
            32,
            7,
            0x9249_2493,
            34,
        ),
        (
            wide_product(0xffff_ffff_9999_9999, 34),
            32,
            -10,
            0x6666_6667,
            34,
        ),
        (wide_product(0x6666_6667, 34), 32, 10, 0x6666_6667, 34),
        (
            high_half(0xb6db_6db6_db6d_b6db, None, 1),
            64,
            -7,
            0x4924_9249_2492_4925,
            65,
        ),
        (
            high_half(0x5555_5555_5555_5555, Some(BinOp::Sub), 1),
            64,
            -3,
            0xaaaa_aaaa_aaaa_aaab,
            65,
        ),
        (
            high_half(0x9999_9999_9999_9999, None, 2),
            64,
            -10,
            0x6666_6666_6666_6667,
            66,
        ),
    ];
    let mut proofs = Proofs::available().then(Proofs::default);
    for (mut statements, width, divisor, magnitude, shift) in rows {
        let name = format!("x / {divisor} at {width} bits");
        let mask = if width == 32 { 0xffff_ffff } else { u64::MAX };
        statements.push(Stmt::Ret {
            value: Expr::reg(8, width),
            at: None,
        });
        let before = FunctionIr::single_block(Isa::X86_64, statements);
        let mut after = before.clone();
        recover_divisions(&mut after);
        let expected = FunctionIr::single_block(
            Isa::X86_64,
            vec![Stmt::Ret {
                value: raw_bin(
                    BinOp::DivS,
                    Expr::reg(0, width),
                    Expr::Const(divisor as u64 & mask),
                ),
                at: None,
            }],
        );
        assert!(divides(&after), "{name}: {}", after.render());
        let limit = i64::MAX >> (64 - u32::from(width));
        let mut dividends = vec![0, 1, 2, 3, 6, 7, 9, 10, 11, 21, limit, limit - 1];
        for state in 0..64u64 {
            dividends.push((state.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 1) as i64 % limit);
        }
        let negatives: Vec<i64> = dividends.iter().map(|x| -x - 1).collect();
        dividends.extend(negatives);
        for dividend in dividends {
            let run = |ir: &FunctionIr| match vlk_eval::eval::run(
                ir,
                &vlk_eval::eval::Setup {
                    seed: 0,
                    convention: vlk_eval::eval::Convention {
                        arguments: &[],
                        clobbered: &[],
                    },
                    registers: &[(0, dividend as u64 & mask)],
                    memory: &[],
                    step_limit: 64,
                },
            ) {
                vlk_eval::eval::Outcome::Return { value, .. } => Some(value & mask),
                _ => None,
            };
            let quotient = Some(dividend.wrapping_div(divisor) as u64 & mask);
            assert_eq!(
                run(&before),
                quotient,
                "{name}: the chain itself, at {dividend}"
            );
            assert_eq!(
                run(&after),
                quotient,
                "{name} at {dividend}: {}",
                after.render()
            );
        }
        if let Some(proofs) = &mut proofs {
            // The recovered division is the one the divisor names.
            proofs.function(format!("reciprocal output/{name}"), &expected, &after);
            // `floor(y * M / 2^s)` is `floor(y / d)` for `y` from zero up
            // to the top of the side of the domain it serves, and `ceil` of
            // them below zero: a negative divisor takes `y` as `-x`, which
            // reaches `2^(n-1)` above zero and stops one short below.
            let d = divisor.unsigned_abs();
            let power = 1u128 << shift;
            let half = 1u128 << (width - 1);
            let (above, below) = if divisor < 0 {
                (half, half - 1)
            } else {
                (half - 1, half)
            };
            let y = format!("(+ (* q {d}) r)");
            let digits = format!("(and (>= q 0) (>= r 0) (< r {d})");
            proofs.predicate(
                format!("reciprocal floor/{name}"),
                "true",
                &format!(
                    "(=> {digits} (<= {y} {above})) (and (<= (* q {power}) (* {y} {magnitude})) (< (* {y} {magnitude}) (* (+ q 1) {power}))))"
                ),
            );
            proofs.predicate(
                format!("reciprocal ceiling/{name}"),
                "true",
                &format!(
                    "(=> {digits} (> {y} 0) (<= {y} {below})) (and (< (* q {power}) (* {y} {magnitude})) (<= (* {y} {magnitude}) (* (+ q 1) {power}))))"
                ),
            );
        }
    }
    if let Some(proofs) = proofs {
        proofs.check();
    }
}

#[test]
fn quotients_returned_written_wide_or_of_a_loaded_dividend_become_divisions() {
    let sext = |value: Expr| Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    };
    let x32 = || Expr::reg(0, 32);
    let loaded = || Expr::Load {
        addr: Box::new(raw_bin(BinOp::Add, Expr::reg(6, 64), Expr::Const(8))),
        width: 4,
        signed: false,
    };
    let low = |value: Expr| raw_bin(BinOp::And, value, Expr::Const(0xffff_ffff));
    // The sign of a 32-bit floor added to it shifted, all in the return.
    let returned = |floor: Expr, shift: u64| Stmt::Ret {
        value: low(raw_bin(
            BinOp::Add,
            raw_bin(BinOp::Shr, low(floor.clone()), Expr::Const(31)),
            raw_bin(BinOp::Sar, low(floor), Expr::Const(shift)),
        )),
        at: None,
    };
    let high = |dividend: Expr, magic: u64| {
        raw_bin(
            BinOp::Shr,
            raw_bin(BinOp::Mul, sext(Expr::Const(magic)), sext(dividend)),
            Expr::Const(32),
        )
    };
    let store = Stmt::Store {
        at: None,
        addr: raw_bin(BinOp::Add, Expr::reg(6, 64), Expr::Const(8)),
        value: Expr::reg(7, 32),
        width: 4,
    };
    // Each function, the divisor its quotient takes, whether its dividend is
    // in memory, and whether it is a division.
    let rows: [(&str, Vec<Stmt>, i64, bool, bool); 7] = [
        (
            "a dividend the quotient's own steps write over",
            vec![
                assign(0, 32, high(x32(), 0x9999_9999)),
                returned(Expr::reg(0, 32), 2),
            ],
            -10,
            false,
            true,
        ),
        (
            "the 64-bit sum of a whole product's floor and sign",
            vec![
                assign(
                    9,
                    64,
                    raw_bin(BinOp::Mul, sext(x32()), Expr::Const(0xffff_ffff_9999_9999)),
                ),
                assign(
                    8,
                    64,
                    raw_bin(
                        BinOp::Add,
                        raw_bin(BinOp::Sar, Expr::reg(9, 64), Expr::Const(34)),
                        raw_bin(BinOp::Shr, Expr::reg(9, 64), Expr::Const(63)),
                    ),
                ),
                Stmt::Ret {
                    value: Expr::reg(8, 64),
                    at: None,
                },
            ],
            -10,
            false,
            true,
        ),
        (
            "the same with a positive divisor",
            vec![
                assign(
                    9,
                    64,
                    raw_bin(BinOp::Mul, sext(x32()), Expr::Const(0x6666_6667)),
                ),
                assign(
                    8,
                    64,
                    raw_bin(
                        BinOp::Add,
                        raw_bin(BinOp::Sar, Expr::reg(9, 64), Expr::Const(34)),
                        raw_bin(BinOp::Shr, Expr::reg(9, 64), Expr::Const(63)),
                    ),
                ),
                Stmt::Ret {
                    value: Expr::reg(8, 64),
                    at: None,
                },
            ],
            10,
            false,
            true,
        ),
        (
            "a quotient in the return",
            vec![
                assign(1, 32, high(x32(), 0x5555_5555)),
                assign(2, 32, raw_bin(BinOp::Sub, Expr::reg(1, 32), x32())),
                returned(Expr::reg(2, 32), 1),
            ],
            -3,
            false,
            true,
        ),
        (
            "a quotient in the return of a loaded dividend",
            vec![
                assign(1, 32, high(loaded(), 0x9999_9999)),
                returned(Expr::reg(1, 32), 2),
            ],
            -10,
            true,
            true,
        ),
        (
            "a loaded dividend corrected by itself",
            vec![
                assign(2, 32, loaded()),
                assign(
                    1,
                    32,
                    raw_bin(
                        BinOp::Add,
                        Expr::reg(2, 32),
                        high(Expr::reg(2, 32), 0x9249_2493),
                    ),
                ),
                returned(Expr::reg(1, 32), 2),
            ],
            7,
            true,
            true,
        ),
        (
            "a loaded dividend stored over before the return",
            vec![
                assign(1, 32, high(loaded(), 0x9999_9999)),
                store,
                returned(Expr::reg(1, 32), 2),
            ],
            -10,
            true,
            false,
        ),
    ];
    // `reciprocals_of_either_sign_become_divisions` proves the certificate
    // of each reciprocal here; these check where the quotient stands.
    for (name, statements, divisor, in_memory, recovered) in rows {
        let before = FunctionIr::single_block(Isa::X86_64, statements);
        let mut after = before.clone();
        recover_divisions(&mut after);
        assert_eq!(divides(&after), recovered, "{name}: {}", after.render());
        let limit = i64::from(i32::MAX);
        let mut dividends = vec![0, 1, 2, 3, 6, 7, 9, 10, 11, 21, limit, limit - 1];
        for state in 0..64u64 {
            dividends.push((state.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 1) as i64 % limit);
        }
        let negatives: Vec<i64> = dividends.iter().map(|x| -x - 1).collect();
        dividends.extend(negatives);
        for dividend in dividends {
            let word = dividend as u64 & 0xffff_ffff;
            let base = 0x1000;
            let registers = [(0, if in_memory { 0 } else { word }), (6, base), (7, 0x55)];
            let memory = [(base + 8, word)];
            let run = |ir: &FunctionIr| match vlk_eval::eval::run(
                ir,
                &vlk_eval::eval::Setup {
                    seed: 0,
                    convention: vlk_eval::eval::Convention {
                        arguments: &[],
                        clobbered: &[],
                    },
                    registers: &registers,
                    memory: &memory,
                    step_limit: 64,
                },
            ) {
                vlk_eval::eval::Outcome::Return { value, .. } => Some(value),
                _ => None,
            };
            assert_eq!(
                run(&after),
                run(&before),
                "{name} at {dividend}: {}",
                after.render()
            );
            if recovered {
                let quotient = (dividend.wrapping_div(divisor)) as i32;
                assert_eq!(
                    run(&after).map(|value| value as i32),
                    Some(quotient),
                    "{name} at {dividend}"
                );
            }
        }
    }
}
