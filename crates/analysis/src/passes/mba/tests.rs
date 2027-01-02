use super::*;

/// What the analysis finds an expression of 64 bits to be, in terms of `values` from the
/// first on.
fn normalize(expr: &Expr, values: &[Expr]) -> Option<Polynomial> {
    let mut analysis = Analysis::new(u64::MAX, None);
    for value in values {
        analysis.value(value);
    }
    Some(analysis.form(expr, 0)?.sum())
}

fn expression(sum: &Polynomial, values: &[Expr]) -> Expr {
    let limit = usize::MAX;
    let search = Search {
        mask: u64::MAX,
        values,
        limit,
        shifts: 0,
    };
    search.shortest(sum)
}

fn replaced(expr: &Expr) -> Option<Expr> {
    replacement(expr, 64, None)
}

fn rewritten(expr: &Expr) -> Expr {
    let mut expr = expr.clone();
    rewrite(&mut expr, u64::MAX, &Held::default());
    expr
}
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
            let after = replaced(&before).expect("the identity simplifies");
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
            Expr::load(x.clone(), 8),
            Expr::unfolded(BinOp::DivU, x, Expr::number(0)),
            Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
        ] {
            let before = Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Or, unsafe_value.clone(), y.clone()),
                Expr::unfolded(BinOp::And, unsafe_value, y.clone()),
            );
            assert!(replaced(&before).is_none());
        }
        let masked = Expr::unfolded(
            BinOp::And,
            identity_examples(bits).remove(0).0,
            Expr::number(0xff),
        );
        assert!(replaced(&masked).is_none());
    }
    let mut large = identity_examples(64).remove(0).0;
    for _ in 0..DEPTH {
        large = Expr::unfolded(BinOp::Add, large, Expr::number(1));
    }
    assert!(replaced(&large).is_none());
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
            let after = replaced(&before).unwrap();
            proofs.expression(format!("mba/shift/{bits}/{shift}"), &before, &after, 64);
        }
        for coefficient in [0, 1, 2, 3, 7, 0x8000000000000000, u64::MAX] {
            let before = Expr::unfolded(
                BinOp::Sub,
                Expr::unfolded(BinOp::Mul, Expr::number(coefficient), sum.clone()),
                Expr::unfolded(BinOp::Mul, Expr::number(coefficient), registers[0].clone()),
            );
            let after = replaced(&before).unwrap();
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
        let after = replaced(&before).unwrap();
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
        let after = replaced(&before).unwrap();
        assert_eq!(after, Expr::number(0));
        proofs.expression(
            format!("mba/complement-constant/{bits}"),
            &before,
            &after,
            64,
        );
        for op in [BinOp::Sar, BinOp::DivS, BinOp::ModS] {
            let before = Expr::unfolded(op, identity_examples(bits).remove(5).0, Expr::number(3));
            let after = rewritten(&before);
            proofs.expression(format!("mba/context/{bits}/{op:?}"), &before, &after, 64);
        }
        let before = Expr::unfolded(
            BinOp::Sub,
            Expr::unfolded(BinOp::Add, sum, registers[2].clone()),
            Expr::unfolded(BinOp::Add, registers[0].clone(), registers[2].clone()),
        );
        let after = replaced(&before).unwrap();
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
            let after = rewritten(&before);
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
            let after = rewritten(&before);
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
        assert_eq!(rewritten(&address), address);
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
    assert_eq!(replaced(&constant), Some(Expr::number(0)));
}

fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn register_values() -> Vec<Expr> {
    (0..6).map(|index| Expr::reg(index, 64)).collect()
}

#[test]
fn every_function_has_an_expression() {
    let values = register_values();
    let (mut state, mut tables) = (1, vec![0, ONES]);
    tables.extend((1..255).map(|table: u64| table * 0x0101_0101_0101_0101));
    for shape in 0..200 {
        // Functions of four values, of all six, and of few joined ones.
        let bits = random(&mut state);
        tables.push(match shape % 3 {
            0 => (bits & 0xffff) * 0x0001_0001_0001_0001,
            1 => bits,
            _ => (INPUTS[0] & INPUTS[4] | INPUTS[2]) ^ (bits & INPUTS[5]),
        });
    }
    for table in tables {
        let expr = bitwise::expression(table, &values);
        let found = normalize(&expr, &values).expect("a function of the values");
        assert_eq!(found, Polynomial::of(table), "{table:#x}: {expr:?}");
    }
}

#[test]
fn what_is_found_is_the_sum() {
    let values = register_values();
    let mut state = 7;
    for count in 0..400 {
        let mut sum = Polynomial::constant([0, 1, u64::MAX, 42][count % 4]);
        for _ in 0..1 + random(&mut state) % 4 {
            let table = random(&mut state) & 0xff;
            let coefficient = [1, u64::MAX, 2, 3, 0xdead_beef][random(&mut state) as usize % 5];
            let function = Polynomial::of(table * 0x0101_0101_0101_0101);
            sum.add_scaled(&function, coefficient);
            if count % 5 == 0
                && let Some(product) = sum.times(&function)
            {
                sum = product;
            }
        }
        let expr = expression(&sum, &values);
        assert_eq!(normalize(&expr, &values), Some(sum), "{expr:?}");
    }
}

/// A block that computes `value` from what `set` leaves in registers, after the pass.
fn simplified(set: Vec<(u32, Expr)>, value: Expr) -> Expr {
    let mut stmts: Vec<Stmt> = set
        .into_iter()
        .map(|(register, value)| Stmt::assign(RegRef::new(register, 64), value))
        .collect();
    stmts.push(Stmt::ret(value));
    let mut ir = FunctionIr::single_block(vlk_base::target::Isa::X86_64, stmts);
    simplify_unchecked(&mut ir);
    match &ir.code.blocks[0].stmts.last().expect("the return").kind {
        StmtKind::Ret { value, .. } => value.clone(),
        other => panic!("{other:?}"),
    }
}

#[test]
fn parts_in_registers_are_followed() {
    let [x, y, a, b] = [0, 1, 10, 11].map(|index| Expr::reg(index, 64));
    let bin = |op, lhs: &Expr, rhs: &Expr| Expr::unfolded(op, lhs.clone(), rhs.clone());
    let sum = |a: &Expr, b: &Expr| {
        let twice = Expr::unfolded(BinOp::Mul, b.clone(), Expr::number(2));
        Expr::unfolded(BinOp::Add, a.clone(), twice)
    };
    let parts = || vec![(10, bin(BinOp::Xor, &x, &y)), (11, bin(BinOp::And, &x, &y))];
    let plain = [bin(BinOp::Add, &x, &y), bin(BinOp::Add, &y, &x)];
    assert!(plain.contains(&simplified(parts(), sum(&a, &b))));
    // `a` is written again, but what was computed from it is still known.
    let mut again = parts();
    again.push((12, sum(&a, &b)));
    again.push((10, Expr::number(7)));
    let rest = Expr::unfolded(BinOp::Sub, Expr::reg(12, 64), x.clone());
    let rest = Expr::unfolded(BinOp::Add, rest, bin(BinOp::And, &y, &y));
    let twice = simplified(again.clone(), rest);
    assert_eq!(expr_size(&twice), 3, "{twice:?}");
    // `x` is gone, so that what needs it must stay.
    let mut lost = parts();
    lost.push((0, Expr::number(7)));
    assert_eq!(simplified(lost, sum(&a, &b)), sum(&a, &b));
}

/// A result of one byte stays a write of the lowest part of the register.
#[test]
fn a_partial_write_joined_with_another_value_keeps_its_form() {
    let bin = |op, lhs, rhs| Expr::unfolded(op, lhs, rhs);
    let equals = |number| {
        let [one, zero] = [1, 0].map(Expr::number);
        Expr::select(
            vlk_ir::ir::Cond::Eq,
            32,
            Expr::reg(1, 32),
            Expr::number(number),
            one,
            zero,
        )
    };
    let above = bin(BinOp::And, Expr::reg(0, 64), Expr::number(!0xff));
    let joined = bin(BinOp::Or, bin(BinOp::Or, above, equals(9)), equals(32));
    assert_eq!(simplified(Vec::new(), joined.clone()), joined);
}

#[test]
fn what_lies_above_the_width_does_not_count() {
    let [x, y] = [0, 1].map(|index| Expr::reg(index, 32));
    let word = |value| Expr::unfolded(BinOp::And, value, Expr::number(0xffff_ffff));
    let not = |value: &Expr| Expr::unfolded(BinOp::Xor, value.clone(), Expr::number(0xffff_ffff));
    // x - ~y - 1 is the sum of 32 bits only.
    let difference = Expr::unfolded(BinOp::Sub, x.clone(), not(&y));
    let sum = Expr::unfolded(BinOp::Sub, difference, Expr::number(1));
    assert_eq!(
        rewritten(&word(sum.clone())),
        word(Expr::unfolded(BinOp::Add, x, y))
    );
    assert_eq!(rewritten(&sum), sum);
}

#[test]
fn sums_inside_bitwise_functions_are_values() {
    let [x, y, z] = [0, 1, 2].map(|index| Expr::reg(index, 64));
    let bin = Expr::unfolded;
    let sum = bin(BinOp::Add, x.clone(), y.clone());
    // (s | z) + (s & z) for the sum s, with the sum taken off again.
    let both = bin(
        BinOp::Add,
        bin(BinOp::Or, sum.clone(), z.clone()),
        bin(BinOp::And, sum.clone(), z.clone()),
    );
    let left = bin(BinOp::Sub, bin(BinOp::Sub, both, y), x);
    assert_eq!(replaced(&left), Some(z.clone()));
    // s + z - 2 (s & z) is s ^ z.
    let twice = bin(
        BinOp::Mul,
        bin(BinOp::And, sum.clone(), z.clone()),
        Expr::number(2),
    );
    let mixed = bin(BinOp::Sub, bin(BinOp::Add, sum, z), twice);
    assert_eq!(expr_size(&replaced(&mixed).expect("a shorter one")), 5);
}
