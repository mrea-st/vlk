use super::*;
use vlk_smt::smt::Proofs;

fn replace_sum(expr: &mut Expr, sum: &Expr, plain: &Expr) -> usize {
    if expr == sum {
        *expr = plain.clone();
        return 1;
    }
    let mut count = 0;
    for child in vlk_ir::ir::visit::children_mut(expr) {
        count += replace_sum(child, sum, plain);
    }
    count
}

fn identity_examples(bits: u8) -> Vec<(Expr, Expr)> {
    let x = Expr::reg(0, bits);
    let y = Expr::reg(1, bits);
    let and = Expr::unfolded(BinOp::And, x.clone(), y.clone());
    let xor = Expr::unfolded(BinOp::Xor, x.clone(), y.clone());
    let or = Expr::unfolded(BinOp::Or, x.clone(), y.clone());
    let sum = Expr::unfolded(
        BinOp::Add,
        xor.clone(),
        Expr::unfolded(BinOp::Mul, and.clone(), Expr::number(2)),
    );
    vec![
        (
            sum.clone(),
            Expr::unfolded(BinOp::Add, x.clone(), y.clone()),
        ),
        (
            Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Add, x.clone(), y.clone()),
                Expr::unfolded(BinOp::Mul, and.clone(), Expr::number(2)),
            ),
            xor,
        ),
        (
            Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Add, x.clone(), y.clone()),
                and.clone(),
            ),
            or.clone(),
        ),
        (
            Expr::unfolded(BinOp::Sub, Expr::unfolded(BinOp::Add, or, and), y.clone()),
            x.clone(),
        ),
        (
            Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Mul, sum.clone(), Expr::number(7)),
                Expr::unfolded(BinOp::Mul, x.clone(), Expr::number(7)),
            ),
            Expr::unfolded(BinOp::Mul, y.clone(), Expr::number(7)),
        ),
        (
            Expr::unfolded(
                BinOp::Add,
                Expr::unfolded(BinOp::Sub, sum.clone(), x.clone()),
                Expr::unfolded(BinOp::Sub, Expr::number(42), y.clone()),
            ),
            Expr::number(42),
        ),
        (
            Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Mul, sum.clone(), sum.clone()),
                Expr::unfolded(
                    BinOp::Add,
                    Expr::unfolded(BinOp::Mul, x.clone(), x.clone()),
                    Expr::unfolded(BinOp::Mul, y.clone(), y.clone()),
                ),
            ),
            Expr::unfolded(
                BinOp::Mul,
                Expr::unfolded(BinOp::Mul, y.clone(), x.clone()),
                Expr::number(2),
            ),
        ),
        (
            Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Mul, sum, x.clone()),
                Expr::unfolded(BinOp::Mul, x.clone(), x.clone()),
            ),
            Expr::unfolded(BinOp::Mul, x, y),
        ),
    ]
}

#[test]
fn smt_linear_and_polynomial_mba() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        for (index, (before, expected)) in identity_examples(bits).into_iter().enumerate() {
            let after = replacement(&before).expect("the identity simplifies");
            let registers = [Expr::reg(0, bits), Expr::reg(1, bits)];
            assert_eq!(
                normalize(&after, &registers),
                normalize(&expected, &registers)
            );
            assert!(
                expr_size(&after) <= expr_size(&expected),
                "{after:?} expected {expected:?}"
            );
            if index >= 6 {
                // The first obligation proves the sum identity. Congruence
                // replaces its occurrences before proving the ring step.
                let (sum, plain) = identity_examples(bits).remove(0);
                let mut arithmetic = before.clone();
                assert_eq!(
                    replace_sum(&mut arithmetic, &sum, &plain),
                    if index == 6 { 2 } else { 1 }
                );
                proofs.expression(format!("mba/{bits}/{index}/ring"), &arithmetic, &after, 64);
            } else {
                proofs.expression(format!("mba/{bits}/{index}"), &before, &after, 64);
            }
        }
    }
    proofs.check();
}

#[test]
fn smt_all_three_variable_boolean_functions() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let registers: Vec<_> = (0..3).map(|index| Expr::reg(index, bits)).collect();
        for table in 0u16..256 {
            let mut before = Expr::number(0);
            for assignment in 0..8 {
                if table & (1 << assignment) == 0 {
                    continue;
                }
                let mut term = Expr::number(u64::MAX);
                for (index, register) in registers.iter().enumerate() {
                    let literal = if assignment & (1 << index) != 0 {
                        register.clone()
                    } else {
                        Expr::unfolded(BinOp::Xor, register.clone(), Expr::number(u64::MAX))
                    };
                    term = Expr::unfolded(BinOp::And, term, literal);
                }
                before = Expr::unfolded(BinOp::Or, before, term);
            }
            let polynomial = normalize(&before, &registers).unwrap();
            let after = expression(&polynomial, &registers);
            // A linear bitwise sum is the sum of its bit positions. Check
            // every Boolean assignment with an arbitrary shared bit mask;
            // integer coefficients must agree before any width truncation.
            for assignment in 0..8 {
                let values: Vec<_> = (0..3)
                    .map(|index| {
                        (
                            index,
                            if assignment & (1 << index) == 0 {
                                Expr::number(0)
                            } else {
                                Expr::reg(3, bits)
                            },
                        )
                    })
                    .collect();
                let before = vlk_ir::ir::visit::substitute_values(before.clone(), &values);
                let after = vlk_ir::ir::visit::substitute_values(after.clone(), &values);
                proofs.expression(
                    format!("mba/boolean/{bits}/{table}/{assignment}"),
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
fn rejects_effects_limits_and_incorrect_coefficients() {
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        let y = Expr::reg(1, bits);
        for coefficient in [0, 1, 3, 4, u64::MAX] {
            let before = Expr::unfolded(
                BinOp::Add,
                Expr::unfolded(BinOp::Xor, x.clone(), y.clone()),
                Expr::unfolded(
                    BinOp::Mul,
                    Expr::unfolded(BinOp::And, x.clone(), y.clone()),
                    Expr::number(coefficient),
                ),
            );
            let sum = Expr::unfolded(BinOp::Add, x.clone(), y.clone());
            let registers = [x.clone(), y.clone()];
            assert_ne!(normalize(&before, &registers), normalize(&sum, &registers));
        }
        for unsafe_value in [
            Expr::Load {
                addr: Box::new(x.clone()),
                width: 8,
                signed: false,
            },
            Expr::unfolded(BinOp::DivU, x.clone(), Expr::number(0)),
            Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
        ] {
            let before = Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Or, unsafe_value.clone(), y.clone()),
                Expr::unfolded(BinOp::And, unsafe_value, y.clone()),
            );
            assert!(replacement(&before).is_none());
        }
        let masked = Expr::unfolded(
            BinOp::And,
            identity_examples(bits).remove(0).0,
            Expr::number(0xff),
        );
        assert!(replacement(&masked).is_none());
    }
    let mut large = identity_examples(64).remove(0).0;
    for _ in 0..40 {
        large = Expr::unfolded(BinOp::Add, large, Expr::number(1));
    }
    assert!(replacement(&large).is_none());
}

#[test]
fn smt_coefficients_shifts_complements_and_width_contexts() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let registers = [Expr::reg(0, bits), Expr::reg(1, bits), Expr::reg(2, bits)];
        let sum = identity_examples(bits).remove(0).0;
        for shift in [0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 65, u64::MAX] {
            let before = Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Shl, sum.clone(), Expr::number(shift)),
                Expr::unfolded(BinOp::Shl, registers[0].clone(), Expr::number(shift)),
            );
            let after = replacement(&before).unwrap();
            proofs.expression(format!("mba/shift/{bits}/{shift}"), &before, &after, 64);
        }
        for coefficient in [0, 1, 2, 3, 7, 0x8000000000000000, u64::MAX] {
            let before = Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Mul, Expr::number(coefficient), sum.clone()),
                Expr::unfolded(BinOp::Mul, Expr::number(coefficient), registers[0].clone()),
            );
            let after = replacement(&before).unwrap();
            proofs.expression(
                format!("mba/coefficient/{bits}/{coefficient}"),
                &before,
                &after,
                64,
            );
        }
        let before = Expr::unfolded(
            BinOp::Add,
            Expr::unfolded(BinOp::Xor, registers[0].clone(), Expr::number(u64::MAX)),
            Expr::unfolded(BinOp::Add, sum.clone(), Expr::number(1)),
        );
        let after = replacement(&before).unwrap();
        proofs.expression(format!("mba/complement/{bits}"), &before, &after, 64);
        let before = Expr::unfolded(
            BinOp::Add,
            Expr::unfolded(
                BinOp::Add,
                registers[0].clone(),
                Expr::unfolded(BinOp::Xor, registers[0].clone(), Expr::number(u64::MAX)),
            ),
            Expr::number(1),
        );
        let after = replacement(&before).unwrap();
        assert_eq!(after, Expr::number(0));
        proofs.expression(
            format!("mba/complement-constant/{bits}"),
            &before,
            &after,
            64,
        );
        for op in [BinOp::Sar, BinOp::DivS, BinOp::ModS] {
            let before = Expr::unfolded(op, identity_examples(bits).remove(5).0, Expr::number(3));
            let mut after = before.clone();
            rewrite(&mut after);
            proofs.expression(format!("mba/context/{bits}/{op:?}"), &before, &after, 64);
        }
        let before = Expr::unfolded(
            BinOp::Sub,
            Expr::unfolded(BinOp::Add, sum.clone(), registers[2].clone()),
            Expr::unfolded(BinOp::Add, registers[0].clone(), registers[2].clone()),
        );
        let after = replacement(&before).unwrap();
        assert_eq!(after, registers[1]);
        proofs.expression(format!("mba/three/{bits}"), &before, &after, 64);
    }
    proofs.check();
}

#[test]
fn smt_polynomial_ring_operations() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let registers = [Expr::reg(0, bits), Expr::reg(1, bits), Expr::reg(2, bits)];
        let a = Expr::unfolded(BinOp::Add, registers[0].clone(), registers[1].clone());
        let b = Expr::unfolded(BinOp::Sub, registers[0].clone(), registers[2].clone());
        for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
            let before = Expr::unfolded(op, a.clone(), b.clone());
            let polynomial = normalize(&before, &registers).unwrap();
            let after = expression(&polynomial, &registers);
            proofs.expression(format!("mba/ring/{bits}/{op:?}"), &before, &after, 64);
        }
    }
    proofs.check();
}

#[test]
fn smt_rewrites_of_near_identities_keep_their_value() {
    // Sums one coefficient away from an identity, and a shift of a constant
    // identity, must be left alone or rewritten to an equal expression.
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8, 16, 32, 64] {
        let x = Expr::reg(0, bits);
        let y = Expr::reg(1, bits);
        for coefficient in [0, 1, 3, 4, u64::MAX] {
            let before = Expr::unfolded(
                BinOp::Add,
                Expr::unfolded(BinOp::Xor, x.clone(), y.clone()),
                Expr::unfolded(
                    BinOp::Mul,
                    Expr::unfolded(BinOp::And, x.clone(), y.clone()),
                    Expr::number(coefficient),
                ),
            );
            let mut after = before.clone();
            rewrite(&mut after);
            proofs.expression(
                format!("mba/near/{bits}/{coefficient}"),
                &before,
                &after,
                64,
            );
        }
        if bits < 64 {
            let constant = Expr::unfolded(
                BinOp::Add,
                identity_examples(bits).remove(5).0,
                Expr::number((1u64 << (bits - 1)) - 42),
            );
            let before = Expr::unfolded(BinOp::Sar, constant, Expr::number(1));
            let mut after = before.clone();
            rewrite(&mut after);
            proofs.expression(format!("mba/width/{bits}"), &before, &after, 64);
        }
    }
    proofs.check();
}

#[test]
fn scaled_complements_keep_array_index_structure() {
    for scale in [8, 16, 24, 32] {
        let index = Expr::unfolded(BinOp::Xor, Expr::reg(1, 64), Expr::number(u64::MAX));
        let address = Expr::unfolded(
            BinOp::Add,
            Expr::unfolded(
                BinOp::Add,
                Expr::reg(0, 64),
                Expr::unfolded(BinOp::Mul, index, Expr::number(scale)),
            ),
            Expr::number(8),
        );
        let mut after = address.clone();
        assert_eq!(rewrite(&mut after), 0);
        assert_eq!(after, address);
    }
    let x = Expr::reg(0, 64);
    let constant = Expr::unfolded(
        BinOp::Add,
        Expr::unfolded(
            BinOp::Add,
            x.clone(),
            Expr::unfolded(BinOp::Xor, x, Expr::number(u64::MAX)),
        ),
        Expr::number(1),
    );
    assert_eq!(replacement(&constant), Some(Expr::number(0)));
}
