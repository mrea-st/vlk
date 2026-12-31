//! Sums of absolute differences of blocks of four bytes, and the least of eight words.

use super::super::{BinOp, Expr, LaneOp, Lifter, Mnemonic, Operation};
use super::form::{Form, lane, low_bits, packed};
use crate::lift::lanes::{lane_shift, lanewise, window};

pub(super) fn lift(form: &Form, lifter: &mut Lifter) -> Option<()> {
    use Mnemonic::*;
    let immediate = form.ins.immediate8();
    match form.ins.mnemonic() {
        Mpsadbw | Vmpsadbw => by_128(form, lifter, |index, a, b| {
            // The second 128 bits have three bits of the immediate of their own.
            let order = immediate >> (3 * (index & 1));
            let fixed = lane(b, usize::from(order & 3), 32);
            let first = 32 * u64::from(order >> 2 & 1);
            (0..8)
                .map(|word| difference(window(a, first + 8 * word), fixed.clone()))
                .collect()
        }),
        Vdbpsadbw => by_128(form, lifter, |_, a, b| {
            let chosen = (0..4)
                .map(|to| lane(b, usize::from(immediate >> (2 * to) & 3), 32))
                .collect();
            let chosen = packed(chosen, 32);
            (0..8)
                .map(|word: u64| {
                    let fixed = lane(a, (word / 2) as usize, 32);
                    let start = 64 * (word / 4) + 8 * (word % 4);
                    difference(window(&chosen, start), fixed)
                })
                .collect()
        }),
        Phminposuw | Vphminposuw => {
            let words = form.read(1)?;
            // Each word with its number below it, so that of equal ones the first is less.
            let least = words
                .iter()
                .enumerate()
                .flat_map(|(slot, words)| {
                    [false, true].map(|high| {
                        let op = Operation::Widen {
                            bits: 16,
                            signed: false,
                            high,
                        };
                        let wide = Expr::apply(op, vec![words.clone()]);
                        let wide = lane_shift(LaneOp::ShiftLeft, 32, wide, 3);
                        let first = 4 * slot as u64 + 2 * u64::from(high);
                        let numbers = first | (first + 1) << 32;
                        Expr::bin(BinOp::Or, wide, Expr::number(numbers))
                    })
                })
                .reduce(|a, b| lanewise(LaneOp::MinUnsigned, 32, a, b))?;
            let least = form.hold(lifter, least);
            let above = Expr::bin(BinOp::Shr, least.clone(), Expr::number(32));
            let least = lanewise(LaneOp::MinUnsigned, 32, least, above);
            let least = form.hold(lifter, low_bits(least, 32));
            let word = Expr::bin(BinOp::Shr, least.clone(), Expr::number(3));
            let number = Expr::bin(BinOp::Shl, low_bits(least, 3), Expr::number(16));
            let value = Expr::bin(BinOp::Or, word, number);
            form.write(lifter, vec![value, Expr::number(0)], 64)
        }
        _ => None,
    }
}

/// The words `f` gives for each 128 bits of the sources.
fn by_128(
    form: &Form,
    lifter: &mut Lifter,
    f: impl Fn(usize, &[Expr], &[Expr]) -> Vec<Expr>,
) -> Option<()> {
    let (a, b) = form.sources()?;
    let words = a
        .chunks(2)
        .zip(b.chunks(2))
        .enumerate()
        .flat_map(|(index, (a, b))| f(index, a, b))
        .collect();
    form.write(lifter, packed(words, 16), 16)
}

/// The sum of the absolute differences of the lowest four bytes of two slots.
fn difference(a: Expr, b: Expr) -> Expr {
    Expr::apply(
        Operation::SumAbsoluteDifferences,
        vec![low_bits(a, 32), low_bits(b, 32)],
    )
}
