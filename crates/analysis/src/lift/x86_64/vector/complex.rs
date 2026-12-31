//! Products of complex numbers, each of two halves with the real part first.

use super::super::{Expr, Lifter, Mnemonic, Operation};
use super::floats::{Floats, fused};
use super::form::{Form, lane, packed};
use vlk_ir::ir::Rounding;

/// The width of a number.
const PAIR: u32 = 32;

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let mnemonic = form.ins.mnemonic();
    let (scalar, added) = match mnemonic {
        Vfmulcph | Vfcmulcph => (false, false),
        Vfmaddcph | Vfcmaddcph => (false, true),
        Vfmulcsh | Vfcmulcsh => (true, false),
        Vfmaddcsh | Vfcmaddcsh => (true, true),
        _ => return None,
    };
    // By the conjugate of the second source.
    let conjugate = matches!(mnemonic, Vfcmulcph | Vfcmaddcph | Vfcmulcsh | Vfcmaddcsh);
    let read: &[u32] = if added { &[1, 2, 0] } else { &[1, 2] };
    let floats = Floats { bits: 16, scalar };
    let rounding = form.rounding(lifter);
    let product = |numbers: &[Expr]| product(rounding, floats, conjugate, numbers);
    if scalar {
        let numbers = read
            .iter()
            .map(|index| form.lowest(lifter, *index, PAIR))
            .collect::<Option<Vec<_>>>()?;
        return form.write_low(lifter, product(&numbers)?, PAIR);
    }
    let sources = read
        .iter()
        .map(|index| form.read_each(lifter, *index, PAIR))
        .collect::<Option<Vec<_>>>()?;
    let numbers = (0..2 * form.parts)
        .map(|index| {
            let numbers: Vec<Expr> = sources
                .iter()
                .map(|source| lane(source, index, PAIR))
                .collect();
            product(&numbers)
        })
        .collect::<Option<_>>()?;
    form.write(lifter, packed(numbers, PAIR), PAIR)
}

/// The product of the first two numbers, added to a third: that by the real part of the
/// second is rounded before the other is added to it.
fn product(rounding: Rounding, floats: Floats, conjugate: bool, numbers: &[Expr]) -> Option<Expr> {
    let part = |number: usize, index| lane(&numbers[number..], index, 16);
    let parts = (0..2)
        .map(|index| {
            let (a, b) = (part(0, index), part(1, 0));
            let first = if numbers.len() == 3 {
                fused(floats, rounding, [a, b, part(2, index)], (false, false))
            } else {
                let multiply = Operation::FloatMul(floats.precision());
                floats.apply(multiply, rounding, vec![a, b])
            };
            let negated = (index == 0) != conjugate;
            let args = [part(0, 1 - index), part(1, 1), first];
            fused(floats, rounding, args, (negated, false))
        })
        .collect();
    packed(parts, 16).pop()
}
