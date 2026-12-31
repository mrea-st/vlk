//! The steps of the SHA hashes that several architectures have instructions for. A vector is
//! its low and its high half, each of two 32-bit words or one of 64 bits.

use super::lanes::{lane_shift, lanewise, rotated, window};
use vlk_ir::ir::{BinOp, Expr, LaneOp, Operation, Sha1Function};

pub(super) type Pair = [Expr; 2];

pub(super) fn xor(a: Expr, b: Expr) -> Expr {
    Expr::bin(BinOp::Xor, a, b)
}

fn and(a: Expr, b: Expr) -> Expr {
    Expr::bin(BinOp::And, a, b)
}

fn plus(bits: u8, a: Expr, b: Expr) -> Expr {
    if bits == 64 {
        Expr::bin(BinOp::Add, a, b)
    } else {
        lanewise(LaneOp::Add, bits, a, b)
    }
}

pub(super) fn sum(a: Expr, b: Expr) -> Expr {
    plus(32, a, b)
}

/// Four rounds of SHA-1 on the words a to d, the first lowest, and e: the new a to d.
pub(super) fn sha1_rounds(function: Sha1Function, [ab, cd]: Pair, e: Expr, sums: Pair) -> Pair {
    let [first, second] = sums;
    let arguments = vec![ab, cd, e, first, second];
    [false, true].map(|high| Expr::apply(Operation::Sha1 { function, high }, arguments.clone()))
}

/// The halves `parts` of the words a to h after two rounds of SHA-256 for each of `sums`.
pub(super) fn sha256_rounds(state: [Pair; 2], sums: &[Expr], parts: [u8; 2]) -> Pair {
    let rounds = 2 * sums.len() as u8;
    let arguments: Vec<Expr> = state.as_flattened().iter().chain(sums).cloned().collect();
    parts.map(|part| Expr::apply(Operation::Sha256 { rounds, part }, arguments.clone()))
}

/// Each lane rotated right by two counts and shifted right by the third, and the three
/// combined by exclusive or: a function of the message schedule of SHA-2.
fn scheduled(bits: u8, word: &Expr, [first, second, shift]: [u64; 3]) -> Expr {
    let turned = |count| rotated(bits, word.clone(), u64::from(bits) - count);
    let shifted = lane_shift(LaneOp::ShiftRight, bits, word.clone(), shift);
    xor(xor(turned(first), turned(second)), shifted)
}

/// Each of four words of the schedule of SHA-256 plus the first function of the word after
/// it; `next` holds the one after the last.
pub(super) fn sha256_first([low, high]: Pair, next: Expr) -> Pair {
    let parts = [low.clone(), high.clone(), next];
    [(low, 32), (high, 96)]
        .map(|(word, start)| sum(word, scheduled(32, &window(&parts, start), [7, 18, 3])))
}

/// `sums` plus the second function of the words two places before each. The first two of
/// those are `last`, the others the low half of the result, which `hold` may keep.
pub(super) fn sha256_second(
    [low, high]: Pair,
    last: &Expr,
    hold: impl FnOnce(Expr) -> Expr,
) -> Pair {
    let add = |word, before| sum(word, scheduled(32, before, [17, 19, 10]));
    let low = hold(add(low, last));
    [low.clone(), add(high, &low)]
}

/// A word of the schedule of SHA-512 plus the first or the second function of `word`.
pub(super) fn sha512_scheduled(to: Expr, word: &Expr, second: bool) -> Expr {
    let counts = if second { [19, 61, 6] } else { [1, 8, 7] };
    plus(64, to, scheduled(64, word, counts))
}

fn turned(word: &Expr, counts: [u64; 3]) -> Expr {
    let [first, second, third] = counts.map(|count| rotated(64, word.clone(), 64 - count));
    xor(xor(first, second), third)
}

/// What a round of SHA-512 adds to `addend` for e, f and g.
pub(super) fn sha512_chosen(e: &Expr, f: Expr, g: Expr, addend: Expr) -> Expr {
    let chosen = xor(and(e.clone(), xor(f, g.clone())), g);
    plus(64, plus(64, chosen, turned(e, [14, 18, 41])), addend)
}

/// What a round of SHA-512 adds to `addend` for a, b and c.
pub(super) fn sha512_majority(a: &Expr, b: Expr, c: Expr, addend: Expr) -> Expr {
    let either = and(a.clone(), xor(b.clone(), c.clone()));
    let majority = xor(either, and(b, c));
    plus(64, plus(64, majority, turned(a, [28, 34, 39])), addend)
}
