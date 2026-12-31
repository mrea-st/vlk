//! The exponent, the significand and the fraction of floats, and the choices made by their
//! class.

use super::super::{Cond, Expr, Lifter, Mnemonic, Operation, Precision, memory_address};
use super::floats::{Floats, fraction_rounded, rounding};
use super::form::{Form, lane, packed};
use crate::lift::constant_data::constant;
use vlk_ir::ir::{ChosenSign, Rounding, SignificandInterval};

/// The operands an instruction computes with, but for the table of a fix-up.
fn operands(mnemonic: Mnemonic) -> Option<&'static [u32]> {
    use Mnemonic::*;
    Some(match mnemonic {
        Vgetexpph | Vgetexpps | Vgetexppd | Vgetmantph | Vgetmantps | Vgetmantpd | Vreduceph
        | Vreduceps | Vreducepd => &[1],
        Vgetexpsh | Vgetexpss | Vgetexpsd | Vgetmantsh | Vgetmantss | Vgetmantsd | Vreducesh
        | Vreducess | Vreducesd => &[2],
        Vrangeps | Vrangepd | Vrangess | Vrangesd => &[1, 2],
        Vfixupimmps | Vfixupimmpd | Vfixupimmss | Vfixupimmsd => &[0, 1],
        _ => return None,
    })
}

/// What an instruction computes; none for what rounding takes from a float.
fn operation(mnemonic: Mnemonic, precision: Precision, immediate: u8) -> Option<Operation> {
    use Mnemonic::*;
    Some(match mnemonic {
        Vgetexpph | Vgetexpps | Vgetexppd | Vgetexpsh | Vgetexpss | Vgetexpsd => {
            Operation::FloatExponent(precision)
        }
        Vgetmantph | Vgetmantps | Vgetmantpd | Vgetmantsh | Vgetmantss | Vgetmantsd => {
            Operation::FloatSignificand {
                precision,
                interval: match immediate & 3 {
                    0 => SignificandInterval::OneToTwo,
                    1 => SignificandInterval::HalfToTwo,
                    2 => SignificandInterval::HalfToOne,
                    _ => SignificandInterval::ThreeQuartersToThreeHalves,
                },
                positive: immediate & 4 != 0,
                refused: immediate & 8 != 0,
            }
        }
        Vrangeps | Vrangepd | Vrangess | Vrangesd => Operation::FloatChoice {
            precision,
            larger: immediate & 1 != 0,
            absolute: immediate & 2 != 0,
            sign: match immediate >> 2 & 3 {
                0 => ChosenSign::First,
                1 => ChosenSign::Chosen,
                2 => ChosenSign::Positive,
                _ => ChosenSign::Negative,
            },
        },
        Vfixupimmps | Vfixupimmpd | Vfixupimmss | Vfixupimmsd => Operation::FloatFixup(precision),
        _ => return None,
    })
}

/// The table that fixes up lane `index`, if it is the same on every run and leaves nothing
/// open: its 2 makes a NaN quiet, and no manual says what it makes of the numbers and the
/// infinities, whose places are the last six.
fn table(form: &Form, lifter: &Lifter, index: usize, bits: u32) -> Option<Expr> {
    let Expr::Const(start, _) = memory_address(form.ins)? else {
        return None;
    };
    let bytes = bits / 8;
    let index = if form.ins.is_broadcast() { 0 } else { index };
    let address = start.checked_add(index as u64 * u64::from(bytes))?;
    let table = constant(lifter.image, address, bytes as u8)?;
    (2..8)
        .all(|place| table >> (4 * place) & 15 != 2)
        .then(|| Expr::number(table))
}

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let mnemonic = form.ins.mnemonic();
    let operands = operands(mnemonic)?;
    let floats = Floats::of(form.ins)?;
    let (precision, bits) = (floats.precision(), floats.bits);
    let immediate = form.ins.immediate8();
    let operation = operation(mnemonic, precision, immediate);
    let fixes_up = matches!(operation, Some(Operation::FloatFixup(_)));
    let rounding = match operation {
        Some(_) => Rounding::NearestEven,
        None => rounding(lifter, immediate),
    };
    let computed = |lanes| {
        floats.through(rounding, lanes, |mut args| match operation {
            Some(operation) => Expr::apply(operation, args),
            None => reduced(precision, rounding, immediate, args.remove(0)),
        })
    };
    if floats.scalar {
        let mut args = operands
            .iter()
            .map(|index| form.lowest(lifter, *index, bits))
            .collect::<Option<Vec<_>>>()?;
        if fixes_up {
            args.push(table(form, lifter, 0, bits)?);
        }
        return form.write_low(lifter, computed(args), bits);
    }
    let sources = operands
        .iter()
        .map(|index| form.read_each(lifter, *index, bits))
        .collect::<Option<Vec<_>>>()?;
    let lanes = (0..form.parts * (64 / bits) as usize)
        .map(|index| {
            let mut args: Vec<Expr> = sources
                .iter()
                .map(|source| lane(source, index, bits))
                .collect();
            if fixes_up {
                args.push(table(form, lifter, index, bits)?);
            }
            Some(computed(args))
        })
        .collect::<Option<_>>()?;
    form.write(lifter, packed(lanes, bits), bits)
}

/// What rounding to as many bits after the point as the immediate says takes from a float;
/// zero for an infinity.
fn reduced(precision: Precision, rounding: Rounding, immediate: u8, value: Expr) -> Expr {
    let infinity = match precision {
        Precision::Double => f64::INFINITY.to_bits(),
        Precision::Single => f32::INFINITY.to_bits().into(),
    };
    let magnitude = Expr::apply(Operation::FloatAbs(precision), vec![value.clone()]);
    let subtract = Operation::FloatSub(precision).rounded(rounding);
    let kept = fraction_rounded(precision, rounding, immediate, value.clone());
    Expr::select(
        Cond::Eq,
        64,
        magnitude,
        Expr::number(infinity),
        Expr::number(0),
        Expr::apply(subtract, vec![value, kept]),
    )
}
