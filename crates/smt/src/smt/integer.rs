use super::term::{Sort, Term, Terms};
use vlk_ir::ir::{Estimated, Operation};

/// The low or the high half of the product of two values below `2^bits` whose partial
/// products are added without a carry.
pub(super) fn carryless(t: &Terms, a: Term, b: Term, bits: u32, high: bool) -> Term {
    let [x, y] = ["x", "y"].map(|name| t.symbol(name, Sort::Bits(64)));
    let product = (0..bits).fold(t.constant(0), |product, index| {
        let partial = if high {
            t.apply("bvlshr", &[x, t.constant(u64::from(bits - index))])
        } else {
            t.apply("bvshl", &[x, t.constant(u64::from(index))])
        };
        let added = t.choose(t.set(y, index), partial, t.constant(0));
        t.apply("bvxor", &[product, added])
    });
    t.bound(&[(x, a), (y, b)], product)
}

pub(super) fn zero_count(t: &Terms, a: Term, bits: u32, leading: bool) -> Term {
    (0..bits).fold(t.constant(u64::from(bits)), |result, bit| {
        let index = if leading { bit } else { bits - 1 - bit };
        let count = bits - 1 - bit;
        t.choose(t.set(a, index), t.constant(u64::from(count)), result)
    })
}

/// The 8-bit estimate the 9-bit `index` term chooses, as a decision on its
/// bits from the top. The index is bound to a name, since the decision reads
/// it at each of its hundreds of branches.
fn estimate_table(t: &Terms, index: Term, square_root: bool) -> Term {
    fn decide(t: &Terms, index: Term, square_root: bool, bit: i32, chosen: u32) -> Term {
        let Ok(place) = u32::try_from(bit) else {
            let lowest = if square_root { 128 } else { 256 };
            let value = if chosen < lowest {
                0
            } else {
                vlk_ir::ir::semantics::estimate(chosen, square_root)
            };
            return t.constant(u64::from(value));
        };
        let one = decide(t, index, square_root, bit - 1, chosen | 1 << bit);
        let zero = decide(t, index, square_root, bit - 1, chosen);
        if one == zero {
            return one;
        }
        t.choose(t.set(index, place), one, zero)
    }
    let name = t.symbol("index", Sort::Bits(64));
    t.bound(&[(name, index)], decide(t, name, square_root, 8, 0))
}

fn shift(t: &Terms, value: Term, by: u64) -> Term {
    t.apply("bvshl", &[value, t.constant(by)])
}

/// `value` moved up to `offset` beside the bits of `result`.
pub(super) fn placed(t: &Terms, result: Term, value: Term, offset: u32) -> Term {
    t.apply("bvor", &[result, shift(t, value, u64::from(offset))])
}

fn integer_estimate(t: &Terms, a: Term, square_root: bool) -> Term {
    let top = t.field(a, 23, 9);
    t.choose(
        t.test(
            "bvult",
            &[top, t.constant(if square_root { 128 } else { 256 })],
        ),
        t.constant(0xffff_ffff),
        shift(t, estimate_table(t, top, square_root), 23),
    )
}

fn float_estimate(t: &Terms, a: Term, square_root: bool, of: Estimated) -> Term {
    let flushed = of == Estimated::Single { flushed: true };
    // The bits of the fraction and of the exponent.
    let (fraction_bits, exponent_bits) = if of == Estimated::Double {
        (52, 11)
    } else {
        (23, 8)
    };
    let one = 1u64 << fraction_bits;
    let exponents = (1u64 << exponent_bits) - 1;
    let bias = exponents >> 1;
    let number = |value: u64| t.constant(value);
    let [sign, exponent, fraction, first] =
        ["sign", "exponent", "fraction", "first"].map(|name| t.symbol(name, Sort::Bits(64)));
    let estimate = |index: Term| {
        let estimate = t.apply(
            "bvand",
            &[estimate_table(t, index, square_root), number(255)],
        );
        shift(t, estimate, u64::from(fraction_bits - 8))
    };
    // The fraction's top eight bits after a one, or its top seven after 01.
    let top = |from: u32| {
        let moved = t.apply("bvlshr", &[fraction, number(from.into())]);
        t.apply("bvor", &[number(one >> from), moved])
    };
    let finite = if square_root {
        let scaled = t.choose(
            t.set(exponent, 0),
            top(fraction_bits - 7),
            top(fraction_bits - 8),
        );
        let doubled = t.apply("bvsub", &[number(3 * bias - 1), exponent]);
        let power = t.apply("bvudiv", &[doubled, number(2)]);
        t.apply(
            "bvor",
            &[shift(t, power, fraction_bits.into()), estimate(scaled)],
        )
    } else {
        let power = t.apply("bvsub", &[number(2 * bias - 1), exponent]);
        let normal = t.apply(
            "bvor",
            &[sign, shift(t, power, fraction_bits.into()), fraction],
        );
        let least = |at: u64, by: u64, otherwise: Term| {
            let result = if flushed {
                sign
            } else {
                let whole = t.apply("bvor", &[fraction, number(one)]);
                t.apply("bvor", &[sign, t.apply("bvlshr", &[whole, number(by)])])
            };
            t.choose(t.equal(exponent, number(at)), result, otherwise)
        };
        let result = least(2 * bias - 1, 1, least(2 * bias, 2, normal));
        t.bound(&[(fraction, estimate(top(fraction_bits - 8)))], result)
    };
    // A subnormal has the exponent and the fraction it would have with its first one before
    // the point.
    let finite = if flushed {
        finite
    } else {
        let found = (0..fraction_bits).fold(number(0), |found, bit| {
            let moved = number(u64::from(fraction_bits - bit));
            t.choose(t.set(fraction, bit), moved, found)
        });
        let subnormal = t.equal(exponent, number(0));
        let moved = t.choose(subnormal, t.apply("bvsub", &[number(1), first]), exponent);
        let normal = t.apply(
            "bvand",
            &[t.apply("bvshl", &[fraction, first]), number(one - 1)],
        );
        t.bound(
            &[(first, t.choose(subnormal, found, number(0)))],
            t.bound(&[(exponent, moved), (fraction, normal)], finite),
        )
    };
    let infinity = t.apply("bvor", &[sign, number(exponents << fraction_bits)]);
    let default_nan = number(exponents << fraction_bits | one >> 1);
    let nan = if flushed {
        default_nan
    } else {
        t.apply("bvor", &[sign, default_nan, fraction])
    };
    let least = match (flushed, square_root) {
        (true, _) => number(one),
        (false, true) => number(1),
        (false, false) => number(one >> 2),
    };
    let zero = t.test(
        "and",
        &[
            t.equal(exponent, number(0)),
            t.test("bvult", &[fraction, least]),
        ],
    );
    let positive = t.equal(sign, number(0));
    let of_infinity = if square_root {
        t.choose(positive, number(0), default_nan)
    } else {
        sign
    };
    let special = t.choose(t.equal(fraction, number(0)), of_infinity, nan);
    let finite = if square_root {
        t.choose(positive, finite, default_nan)
    } else {
        finite
    };
    let sign_bit = number(1 << (fraction_bits + exponent_bits));
    t.bound(
        &[
            (sign, t.apply("bvand", &[a, sign_bit])),
            (exponent, t.field(a, fraction_bits, exponent_bits)),
            (fraction, t.field(a, 0, fraction_bits)),
        ],
        t.choose(
            t.equal(exponent, number(exponents)),
            special,
            t.choose(zero, infinity, finite),
        ),
    )
}

pub(super) fn operation(t: &Terms, op: Operation, args: &[Term]) -> Option<Term> {
    let a = args[0];
    let mut result = t.constant(0);
    match op {
        Operation::CountLeadingZeros(bits) | Operation::CountTrailingZeros(bits) => {
            let leading = matches!(op, Operation::CountLeadingZeros(_));
            return Some(zero_count(t, a, u32::from(bits), leading));
        }
        Operation::ReverseBits(bits) => {
            let bits = u32::from(bits);
            for index in 0..bits {
                result = placed(t, result, t.field(a, index, 1), bits - 1 - index);
            }
        }
        Operation::SignBits(bits) => {
            let bits = u32::from(bits);
            for index in 0..64 / bits {
                result = placed(t, result, t.field(a, (index + 1) * bits - 1, 1), index);
            }
        }
        Operation::InterleaveLow(bits) | Operation::InterleaveHigh(bits) => {
            let bits = u32::from(bits);
            let start = if matches!(op, Operation::InterleaveHigh(_)) {
                32
            } else {
                0
            };
            for index in 0..32 / bits {
                for (half, &value) in (0..).zip(args) {
                    let lane = t.field(value, start + index * bits, bits);
                    result = placed(t, result, lane, (2 * index + half) * bits);
                }
            }
        }
        Operation::Widen {
            bits,
            signed: is_signed,
            high,
        } => {
            let bits = u32::from(bits);
            let start = if high { 32 } else { 0 };
            for index in 0..32 / bits {
                let lane = t.field(a, start + index * bits, bits);
                let wide = if is_signed {
                    t.low(t.signed(lane, bits), 2 * bits)
                } else {
                    lane
                };
                result = placed(t, result, wide, index * 2 * bits);
            }
        }
        Operation::Narrow(from) => {
            let from = u32::from(from);
            for index in 0..128 / from {
                let source = if index < 64 / from { a } else { args[1] };
                let lane = t.field(source, (index % (64 / from)) * from, from / 2);
                result = placed(t, result, lane, index * from / 2);
            }
        }
        Operation::Pack { from, unsigned } => {
            let from = u32::from(from);
            let narrow = from / 2;
            let minimum = t.constant(if unsigned {
                0
            } else {
                -(1i64 << (narrow - 1)) as u64
            });
            let maximum = t.constant(if unsigned {
                vlk_ir::ir::semantics::mask(narrow)
            } else {
                (1u64 << (narrow - 1)) - 1
            });
            for index in 0..128 / from {
                let source = if index < 64 / from { a } else { args[1] };
                let lane = t.signed(t.field(source, (index % (64 / from)) * from, from), from);
                let held = t.choose(
                    t.test("bvslt", &[lane, minimum]),
                    minimum,
                    t.choose(t.test("bvsgt", &[lane, maximum]), maximum, lane),
                );
                result = placed(t, result, t.low(held, narrow), index * narrow);
            }
        }
        Operation::Permute { bits, tables } => {
            let bits = u32::from(bits);
            let width = 64 * u32::from(tables);
            let count = width / bits;
            // The table as one value, lowest half in the lowest bits, shifted
            // down to each chosen lane.
            let table = joined(t, &args[1..]);
            let index_bits = count.trailing_zeros();
            for lane in 0..64 / bits {
                let chosen = t.extract(a, lane * bits + index_bits - 1, lane * bits);
                let chosen = t.zero_extend(chosen, width - index_bits);
                let offset = t.apply("bvmul", &[chosen, t.number(bits.into(), width)]);
                let value = t.extract(t.apply("bvlshr", &[table, offset]), bits - 1, 0);
                let value = t.zero_extend(value, 64 - bits);
                result = placed(t, result, value, lane * bits);
            }
        }
        Operation::Lookup { tables } => {
            let width = 64 * u32::from(tables);
            let table = joined(t, &args[2..]);
            for lane in 0..8u32 {
                let byte = |value: Term| t.extract(value, 8 * lane + 7, 8 * lane);
                let (index, outside) = (byte(a), byte(args[1]));
                let offset = t.apply(
                    "bvmul",
                    &[t.zero_extend(index, width - 8), t.number(8, width)],
                );
                let found = t.extract(t.apply("bvlshr", &[table, offset]), 7, 0);
                let within = t.test("bvult", &[index, t.number((8 * tables).into(), 8)]);
                let value = t.zero_extend(t.choose(within, found, outside), 56);
                result = placed(t, result, value, 8 * lane);
            }
        }
        Operation::Gf2Affine(transform_constant) => {
            let matrix = args[1];
            let mut bits = Vec::new();
            for byte in (0..8).rev() {
                for bit in (0..8).rev() {
                    let sum = (0..8)
                        .map(|k| {
                            let row = 8 * (7 - bit) + k;
                            let column = 8 * byte + k;
                            t.apply(
                                "bvand",
                                &[t.extract(matrix, row, row), t.extract(a, column, column)],
                            )
                        })
                        .reduce(|x, y| t.apply("bvxor", &[x, y]))
                        .expect("eight products");
                    let flip = (transform_constant >> bit) & 1;
                    bits.push(t.apply("bvxor", &[sum, t.number(flip.into(), 1)]));
                }
            }
            return Some(t.concat(&bits));
        }
        Operation::Compress {
            bits,
            parts,
            position,
        }
        | Operation::Expand {
            bits,
            parts,
            position,
        } => {
            let bits = u32::from(bits);
            let per_part = 64 / bits;
            let lanes = u32::from(parts) * per_part;
            let rest = args[1 + usize::from(parts)];
            // The number of selected lanes below each.
            let below: Vec<Term> = (0..lanes)
                .map(|lane| t.symbol(&format!("below{lane}"), Sort::Bits(64)))
                .collect();
            let moves = |selected: u32, count: u32| {
                let count = t.constant(u64::from(count));
                let counted = t.equal(below[selected as usize], count);
                t.test("and", &[t.set(a, selected), counted])
            };
            for lane in 0..per_part {
                let to = u32::from(position) * per_part + lane;
                let mut value = t.field(rest, lane * bits, bits);
                for from in 0..lanes {
                    // A lane has at most as many below it as its number.
                    let moved = match op {
                        Operation::Compress { .. } if to <= from => moves(from, to),
                        Operation::Expand { .. } if from <= to => moves(to, from),
                        _ => continue,
                    };
                    let source = args[1 + (from / per_part) as usize];
                    let source = t.field(source, from % per_part * bits, bits);
                    value = t.choose(moved, source, value);
                }
                result = placed(t, result, value, lane * bits);
            }
            for lane in (1..lanes).rev() {
                let before = below[lane as usize - 1];
                let count = t.apply("bvadd", &[before, t.field(a, lane - 1, 1)]);
                result = t.bound(&[(below[lane as usize], count)], result);
            }
            return Some(t.bound(&[(below[0], t.constant(0))], result));
        }
        Operation::SumAbsoluteDifferences => {
            for index in 0..8 {
                let [x, y] = [a, args[1]].map(|value| t.field(value, 8 * index, 8));
                let difference = t.choose(
                    t.test("bvuge", &[x, y]),
                    t.apply("bvsub", &[x, y]),
                    t.apply("bvsub", &[y, x]),
                );
                result = t.apply("bvadd", &[result, difference]);
            }
        }
        Operation::LaneMask(bits) => {
            let bits = u32::from(bits);
            for lane in 0..64 / bits {
                let ones = vlk_ir::ir::semantics::mask(bits) << (lane * bits);
                let chosen = t.choose(t.set(a, lane), t.constant(ones), t.constant(0));
                result = t.apply("bvor", &[result, chosen]);
            }
        }
        Operation::ReciprocalEstimate {
            square_root,
            of: Estimated::Fraction,
        } => return Some(integer_estimate(t, a, square_root)),
        Operation::ReciprocalEstimate { square_root, of } => {
            return Some(float_estimate(t, a, square_root, of));
        }
        Operation::SumLanes(bits) => {
            let bits = u32::from(bits);
            for &value in args {
                for index in 0..64 / bits {
                    result = t.apply("bvadd", &[result, t.field(value, index * bits, bits)]);
                }
            }
            result = t.low(result, bits);
        }
        _ => return None,
    }
    Some(result)
}

/// The words of a table as one value, the first in the lowest bits.
fn joined(t: &Terms, words: &[Term]) -> Term {
    words
        .iter()
        .rev()
        .copied()
        .reduce(|high, low| t.concat(&[high, low]))
        .unwrap_or_else(|| t.constant(0))
}
