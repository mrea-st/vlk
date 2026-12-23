//! What becomes a division is one for every dividend, asked of the solver.

use super::form::{Forms, Single};
use super::recognize::{Division, holds};
use super::tests::{
    assign, by, op, returned, signed_quotients, unsigned_quotients, with_remainder,
};
use super::wide::Wide;
use super::*;

use vlk_ir::ir::Cond;
use vlk_smt::smt::Proofs;

/// Proves the function the pass makes of `before` equal to it.
fn prove(proofs: &mut Proofs, name: String, before: &FunctionIr) {
    let mut after = before.clone();
    recover_divisions(&mut after);
    assert_ne!(before.render(), after.render(), "{name}: nothing was found");
    proofs.function(name, before, &after);
}

#[test]
fn quotients_and_remainders_of_narrow_dividends_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for (bits, divisors) in [
        (8u8, [3u64, 5, 6, 7, 10, 14, 25, 100, 127]),
        (16, [3, 7, 10, 14, 100, 641, 1000, 10_000, 32_767]),
    ] {
        for divisor in divisors {
            for (way, (stmts, value)) in unsigned_quotients(divisor, bits).into_iter().enumerate() {
                let name = format!("unsigned {bits}/{divisor}/{way}");
                let whole = with_remainder((stmts.clone(), value.clone()), divisor, false, bits);
                prove(
                    &mut proofs,
                    format!("{name}/quotient"),
                    &returned(stmts, value),
                );
                prove(&mut proofs, format!("{name}/remainder"), &whole);
            }
            for divisor in [divisor as i64, -(divisor as i64)] {
                for (way, (stmts, value)) in signed_quotients(divisor, bits).into_iter().enumerate()
                {
                    let name = format!("signed {bits}/{divisor}/{way}");
                    let whole =
                        with_remainder((stmts.clone(), value.clone()), divisor as u64, true, bits);
                    prove(
                        &mut proofs,
                        format!("{name}/quotient"),
                        &returned(stmts, value),
                    );
                    prove(&mut proofs, format!("{name}/remainder"), &whole);
                }
            }
        }
    }
    proofs.check();
}

#[test]
fn signed_powers_of_two_are_equivalent() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for bits in [8u8, 16, 32, 64] {
        for shift in [1, 2, 3, 6, 15, 30, 31, 62] {
            if shift + 1 >= u32::from(bits) {
                continue;
            }
            let divisor = 1u64 << shift;
            for (way, (stmts, value)) in signed_quotients(divisor as i64, bits)
                .into_iter()
                .enumerate()
            {
                let name = format!("power of two {bits}/{divisor}/{way}");
                let whole = with_remainder((stmts.clone(), value.clone()), divisor, true, bits);
                prove(
                    &mut proofs,
                    format!("{name}/quotient"),
                    &returned(stmts, value),
                );
                prove(&mut proofs, format!("{name}/remainder"), &whole);
            }
            if bits < 32 {
                continue;
            }
            // The low bits of the magnitude, with the dividend's sign.
            let x = Expr::reg(0, bits);
            let negative = op(BinOp::Sub, Expr::Const(0), x.clone());
            let masked = |value: Expr| by(BinOp::And, value, divisor - 1);
            let before = returned(
                vec![
                    assign(1, bits, negative),
                    assign(2, bits, masked(x.clone())),
                    assign(3, bits, masked(Expr::reg(1, bits))),
                    assign(
                        4,
                        bits,
                        Expr::Select {
                            cond: Cond::Lt,
                            lhs: Box::new(Expr::reg(1, bits)),
                            rhs: Box::new(Expr::Const(0)),
                            then: Box::new(Expr::reg(2, bits)),
                            els: Box::new(op(BinOp::Sub, Expr::Const(0), Expr::reg(3, bits))),
                        },
                    ),
                ],
                Expr::reg(4, bits),
            );
            prove(
                &mut proofs,
                format!("negated remainder/{bits}/{divisor}"),
                &before,
            );
        }
    }
    proofs.check();
}

/// Whether `floor((multiplier * x + offset) / 2^shift)` is `x / divisor` over a range is
/// what [`holds`] says from a few dividends; the solver is asked about every one, and for a
/// dividend that refutes each quotient that is refused.
#[test]
fn a_few_dividends_decide_a_whole_range() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let (mut accepted, mut refused) = (0, 0);
    for bits in [8u32, 16, 32, 64] {
        let half = 1i128 << (bits - 1);
        for (signed, first, last) in [
            (false, 1, half - 1),
            (false, half + 1, 2 * half - 1),
            (true, 1, half - 1),
            (true, half + 1, 2 * half - 1),
        ] {
            for divisor in [3i128, 5, 6, 7, 10, 11, 25, 100, 125] {
                for extra in [0, 1, 2, 3, 6] {
                    let shift = bits + extra;
                    let power = 1u128 << shift;
                    let nearest = (power / divisor as u128) as i128;
                    for multiplier in nearest - 1..=nearest + 2 {
                        for added in [0, multiplier, power as i128 - 1] {
                            let below = signed && first >= half;
                            let start = if below { 2 * half } else { 0 };
                            let wide = |value: i128| Wide::from(value);
                            let offset = wide(multiplier)
                                .multiply(wide(-start))
                                .and_then(|offset| offset.add(wide(added)))
                                .expect("within 256 bits");
                            let value = Single {
                                constant: Wide::ZERO,
                                unit: Wide::ZERO,
                                times: Wide::ONE,
                                slope: wide(multiplier),
                                offset,
                                by: Wide::power_of_two(shift),
                            };
                            let division = Division {
                                dividend: 0,
                                bits,
                                signed,
                                divisor,
                                remainder: false,
                                width: bits,
                            };
                            let range = Forms::new(0, wide(first), wide(last));
                            let holds = holds(&division, &range, &value).expect("within 256 bits");
                            let magnitude = format!("(+ (* q {divisor}) r)");
                            let (x, quotient) = if below {
                                (format!("(- {magnitude})"), "(- q)")
                            } else {
                                (magnitude, "q")
                            };
                            let u = format!("(+ {x} {start})");
                            let domain = format!(
                                "(and (>= q 0) (>= r 0) (< r {divisor}) (<= {first} {u} {last}))"
                            );
                            let product = format!("(+ (* {x} {multiplier}) {added})");
                            let exact = format!(
                                "(=> {domain} (and (<= (* {quotient} {power}) {product}) \
                                 (< {product} (* (+ {quotient} 1) {power}))))"
                            );
                            let name = format!(
                                "range/{bits}/{signed}/{first}/{divisor}/{multiplier}/{added}/{shift}"
                            );
                            if holds {
                                accepted += 1;
                                proofs.predicate(name, "true", &exact);
                            } else {
                                refused += 1;
                                proofs.counterexample(name, "true", &exact);
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(
        accepted > 500 && refused > 500,
        "{accepted} accepted, {refused} refused"
    );
    proofs.check();
}
