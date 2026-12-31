//! Dot products of short vectors.

use iced_x86::OpKind;
use vlk_ir::ir::{BinOp, Cond};

use super::super::{Expr, LaneOp, Lifter, Mnemonic, Operation, Precision};
use super::form::{Form, lane, low_bits, packed};
use crate::lift::lanes::{flushed, lane_shift, lanewise, shifted_right};

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    match form.ins.mnemonic() {
        Mnemonic::Vdpbf16ps => {}
        Mnemonic::Dpps | Mnemonic::Vdpps => return floats(form, lifter, 32),
        Mnemonic::Dppd | Mnemonic::Vdppd => return floats(form, lifter, 64),
        _ => return integers(form, lifter),
    }
    let sums = form.read(0)?;
    let first = form.read_each(lifter, 1, 32)?;
    let mut second = form.read_each(lifter, 2, 32)?;
    if form.ins.op_kind(2) == OpKind::Memory && form.mask.is_none() {
        second = second
            .into_iter()
            .map(|slot| form.hold(lifter, slot))
            .collect();
    }
    let added = |sums: &[Expr], single: fn(Expr) -> Expr| {
        let lanes = (0..2 * form.parts)
            .map(|index| {
                let [a, b] = [&first, &second].map(|slots| single(lane(slots, index, 32)));
                sum(a, b, lane(sums, index, 32))
            })
            .collect();
        packed(lanes, 32)
    };
    // A bfloat is the upper half of a single.
    let upper = |pair| Expr::bin(BinOp::And, pair, Expr::number(0xffff_0000));
    let lower = |pair| {
        let low = Expr::bin(BinOp::And, pair, Expr::number(0xffff));
        Expr::bin(BinOp::Shl, low, Expr::number(16))
    };
    let sums: Vec<Expr> = added(&sums, upper)
        .into_iter()
        .map(|slot| form.hold(lifter, slot))
        .collect();
    form.write(lifter, added(&sums, lower), 32)
}

/// The products of the floats the upper half of the immediate chooses in each 128 bits, added
/// two by two, in the places the lower half chooses.
fn floats(form: &Form, lifter: &mut Lifter, bits: u32) -> Option<()> {
    let precision = if bits == 32 {
        Precision::Single
    } else {
        Precision::Double
    };
    let immediate = form.ins.immediate8();
    let chosen = |bit: usize| immediate >> bit & 1 != 0;
    let multiply = form.rounded(lifter, Operation::FloatMul(precision));
    let add = form.rounded(lifter, Operation::FloatAdd(precision));
    let (a, b) = form.sources()?;
    let lanes = (128 / bits) as usize;
    let mut values = Vec::new();
    for (a, b) in a.chunks(2).zip(b.chunks(2)) {
        let mut terms: Vec<Expr> = (0..lanes)
            .map(|index| {
                if chosen(4 + index) {
                    Expr::apply(multiply, vec![lane(a, index, bits), lane(b, index, bits)])
                } else {
                    Expr::number(0)
                }
            })
            .collect();
        while terms.len() > 1 {
            terms = terms
                .chunks(2)
                .map(|pair| Expr::apply(add, pair.to_vec()))
                .collect();
        }
        let sum = form.hold(lifter, terms.pop()?);
        values.extend((0..lanes).map(|index| {
            if chosen(index) {
                sum.clone()
            } else {
                Expr::number(0)
            }
        }));
    }
    form.write(lifter, packed(values, bits), bits)
}

/// Whether the first and the second source are signed, and whether a sum is held at the
/// limits of 32 bits.
struct Integers {
    bits: u32,
    signed: [bool; 2],
    held: bool,
}

fn kind(mnemonic: Mnemonic) -> Option<Integers> {
    use Mnemonic::*;
    let of = |bits, first, second, held| Integers {
        bits,
        signed: [first, second],
        held,
    };
    Some(match mnemonic {
        Vpdpbusd => of(8, false, true, false),
        Vpdpbusds => of(8, false, true, true),
        Vpdpbssd => of(8, true, true, false),
        Vpdpbssds => of(8, true, true, true),
        Vpdpbsud => of(8, true, false, false),
        Vpdpbsuds => of(8, true, false, true),
        Vpdpbuud => of(8, false, false, false),
        Vpdpbuuds => of(8, false, false, true),
        Vpdpwssd => of(16, true, true, false),
        Vpdpwssds => of(16, true, true, true),
        Vpdpwusd => of(16, false, true, false),
        Vpdpwusds => of(16, false, true, true),
        Vpdpwsud => of(16, true, false, false),
        Vpdpwsuds => of(16, true, false, true),
        Vpdpwuud => of(16, false, false, false),
        Vpdpwuuds => of(16, false, false, true),
        _ => return None,
    })
}

/// The products of the integers in each 32 bits of the sources added to those of the
/// destination.
fn integers(form: &Form, lifter: &mut Lifter) -> Option<()> {
    let kind = kind(form.ins.mnemonic())?;
    let sums = form.read(0)?;
    let a = form.read_each(lifter, 1, 32)?;
    let b = form.read_each(lifter, 2, 32)?;
    let pairs = |a, b| Expr::apply(Operation::MultiplyAddPairs, vec![a, b]);
    let signed = kind.signed != [false; 2];
    let values = if kind.bits == 8 {
        // Bytes in lanes of 16 bits are signed ones of these either way, and four products of
        // them fit in 32 bits.
        let op = match (kind.held, signed) {
            (false, _) => LaneOp::Add,
            (true, true) => LaneOp::AddSaturatingSigned,
            (true, false) => LaneOp::AddSaturatingUnsigned,
        };
        let halves = |slot: Expr, signed| {
            let even = lane_shift(LaneOp::ShiftLeft, 16, slot.clone(), 8);
            [even, slot].map(|slot| shifted_right(16, slot, 8, (signed, false)))
        };
        sums.into_iter()
            .zip(a.into_iter().zip(b))
            .map(|(sum, (a, b))| {
                let [a_even, a_odd] = halves(a, kind.signed[0]);
                let [b_even, b_odd] = halves(b, kind.signed[1]);
                let products =
                    lanewise(LaneOp::Add, 32, pairs(a_even, b_even), pairs(a_odd, b_odd));
                lanewise(op, 32, sum, products)
            })
            .collect()
    } else if kind.signed == [true; 2] && !kind.held {
        sums.into_iter()
            .zip(a.into_iter().zip(b))
            .map(|(sum, (a, b))| lanewise(LaneOp::Add, 32, sum, pairs(a, b)))
            .collect()
    } else {
        let word = |slots: &[Expr], index, signed| extended(lane(slots, index, 16), 16, signed);
        let lanes = (0..2 * form.parts)
            .map(|index| {
                let sum = [2 * index, 2 * index + 1]
                    .into_iter()
                    .map(|index| {
                        let a = word(&a, index, kind.signed[0]);
                        Expr::bin(BinOp::Mul, a, word(&b, index, kind.signed[1]))
                    })
                    .fold(
                        extended(lane(&sums, index, 32), 32, signed),
                        |sum, product| Expr::bin(BinOp::Add, sum, product),
                    );
                if !kind.held {
                    return low_bits(sum, 32);
                }
                let sum = form.hold(lifter, sum);
                low_bits(held(sum, signed), 32)
            })
            .collect();
        packed(lanes, 32)
    };
    form.write(lifter, values, 32)
}

fn extended(value: Expr, bits: u32, signed: bool) -> Expr {
    if signed {
        Expr::SignExtend {
            value: Box::new(value),
            width: (bits / 8) as u8,
        }
    } else {
        value
    }
}

/// A number held at the limits of 32 bits, signed or not.
fn held(value: Expr, signed: bool) -> Expr {
    let limit = |cond, value: Expr, limit: u64| {
        let limit = Expr::number(limit);
        Expr::select(cond, 64, value.clone(), limit.clone(), limit, value)
    };
    if signed {
        let below = limit(Cond::Gt, value, i32::MAX as u64);
        limit(Cond::Lt, below, i32::MIN as i64 as u64)
    } else {
        limit(Cond::Hi, value, u32::MAX.into())
    }
}

/// The product of two bfloats, given as singles, added to a single, rounded once to nearest,
/// ties to even. Subnormal operands count as zeros, and so does a result that is below the
/// normal singles when it is rounded as if the exponent had no bound.
fn sum(a: Expr, b: Expr, addend: Expr) -> Expr {
    use Precision::{Double, Single};
    // Halfway between the least normal single and the number before it with as many digits.
    const LEAST: u64 = 0x380f_ffff_f000_0000;
    let and = |value, bits| Expr::bin(BinOp::And, value, Expr::number(bits));
    let args = [a, b, addend].map(flushed);
    let rounded = Expr::apply(Operation::FloatMulAdd(Single), args.to_vec());
    let widen = Operation::FloatConvert {
        from: Single,
        to: Double,
    };
    // The product has sixteen digits, so a sum other than the bound is too far from it for a
    // double to be rounded there.
    let sum = Expr::apply(
        Operation::FloatMulAdd(Double),
        args.map(|value| Expr::apply(widen, vec![value])).to_vec(),
    );
    Expr::select(
        Cond::Cc,
        64,
        and(sum, u64::MAX >> 1),
        Expr::number(LEAST),
        and(rounded.clone(), 0x8000_0000),
        rounded,
    )
}
