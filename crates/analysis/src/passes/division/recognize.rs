//! Which values are quotients and remainders of others.
//!
//! A value that depends on one other value `u` alone is a function of it. Over each range of
//! `u` in which no sign and no comparison changes, that function is made of quotients rounded
//! down, and it is compared with the quotient by a divisor at the few dividends that decide
//! the whole range. No order or choice of the instructions is assumed.

use vlk_ir::ir::BinOp;
use vlk_ir::ir::semantics::mask;

use super::form::{Forms, Found, Single};
use super::value::{Graph, Id, Node};
use super::wide::Wide;

/// `dividend / divisor`, or what it leaves, modulo two to the power `width`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Division {
    pub dividend: Id,
    /// The width of the dividend.
    pub bits: u32,
    pub signed: bool,
    pub divisor: i128,
    pub remainder: bool,
    /// 8, 16, 32 or 64.
    pub width: u32,
}

/// The widths a register or an integer type has.
pub(super) fn whole(bits: u32) -> u32 {
    bits.max(8).next_power_of_two()
}

pub(super) fn find(graph: &Graph) -> Found {
    let mut found = Found::default();
    let mut ranges: rustc_hash::FxHashMap<Id, Vec<Forms>> = rustc_hash::FxHashMap::default();
    for id in 0..graph.len() {
        if !graph.may_divide(id) || negates_found(graph, &found, id) {
            continue;
        }
        let sources = std::iter::successors(graph.source(id), |source| graph.source(*source));
        let division = sources
            .flat_map(|source| {
                let low = move |bits| graph.find(Node::Low(source, bits)).filter(|low| *low != id);
                std::iter::once(source).chain([32, 16, 8].into_iter().filter_map(low))
            })
            .find_map(|dividend| {
                let forms = ranges
                    .entry(dividend)
                    .or_insert_with(|| forms(dividend, graph.bits(dividend)));
                division(graph, &found, forms, id, dividend)
            });
        if let Some(division) = division {
            found.insert(id, undone_shift(graph, division));
        }
    }
    found
}

/// `-(x / d)` is `x / -d` too; it stays what it is.
fn negates_found(graph: &Graph, found: &Found, id: Id) -> bool {
    let id = match graph.node(id) {
        Node::Low(inner, _) => inner,
        _ => id,
    };
    matches!(graph.node(id), Node::Bin(BinOp::Sub, _, zero, quotient)
        if graph.known(zero) == Some(0) && found.contains_key(&quotient))
}

/// The ranges of a dividend of `bits` bits in which its sign as a number and as a two's
/// complement number, and that of its negative, stay the same.
fn forms(dividend: Id, bits: u32) -> Vec<Forms> {
    if bits < 2 {
        return Vec::new();
    }
    let half = 1i128 << (bits - 1);
    [
        (0, 0),
        (1, half - 1),
        (half, half),
        (half + 1, 2 * half - 1),
    ]
    .into_iter()
    .map(|(first, last)| Forms::new(dividend, Wide::from(first), Wide::from(last)))
    .collect()
}

/// What `id` is of `dividend`.
fn division(
    graph: &Graph,
    found: &Found,
    forms: &mut [Forms],
    id: Id,
    dividend: Id,
) -> Option<Division> {
    let bits = graph.bits(dividend);
    let width = whole(graph.bits(id));
    let mut values = Vec::new();
    for range in forms.iter_mut() {
        let linear = range.value(graph, found, id, width, 0)?;
        values.push(range.single(&linear)?);
    }
    let congruent = |factor: Wide| {
        let (_, low) = factor.divide(Wide::power_of_two(width))?;
        let half = Wide::power_of_two(width - 1);
        if low >= half {
            low.subtract(Wide::power_of_two(width))
        } else {
            Some(low)
        }
    };
    // The divisor follows from how steep the function is.
    let mut divisors = Vec::new();
    for value in &values {
        let remainder = value.times != Wide::ONE;
        let magnitudes = if value.slope.is_zero() {
            continue;
        } else if remainder {
            let times = congruent(value.times)?.magnitude()?;
            [times, times]
        } else {
            let nearest = value.by.floor(value.slope.magnitude()?)?;
            [nearest, nearest.add(Wide::ONE)?]
        };
        for magnitude in magnitudes {
            let Some(magnitude) = magnitude.to_u64().filter(|divisor| *divisor > 1) else {
                continue;
            };
            if !divisors.contains(&(magnitude, remainder)) {
                divisors.push((magnitude, remainder));
            }
        }
    }
    for (magnitude, remainder) in divisors {
        for (signed, negative) in [(false, false), (true, false), (true, true)] {
            // A mask or a shift says as much of an unsigned value. A dividend's sign does
            // not count for what it leaves.
            if (!signed && magnitude.is_power_of_two())
                || (signed && (whole(bits) != bits || width < bits))
                || (signed && magnitude >= 1 << (bits - 1))
                || (negative && remainder)
            {
                continue;
            }
            let candidate = Division {
                dividend,
                bits,
                signed,
                divisor: if negative {
                    -i128::from(magnitude)
                } else {
                    i128::from(magnitude)
                },
                remainder,
                width,
            };
            if forms
                .iter()
                .zip(&values)
                .all(|(range, value)| holds(&candidate, range, value).is_some_and(|holds| holds))
            {
                return Some(candidate);
            }
        }
    }
    None
}

/// Whether the value is the quotient or remainder over the whole range.
///
/// Both are quotients rounded down. With the dividend's magnitude written as `q * d + r`, the
/// numerator of the value's quotient less `q` times its denominator is linear in `q` and
/// `r`, and the two agree while it stays within the denominator. It is least and greatest at
/// an end of the range, or where `r` is 0 or `d - 1` in the first or last whole interval.
pub(super) fn holds(division: &Division, range: &Forms, value: &Single) -> Option<bool> {
    let modulus = Wide::power_of_two(division.width);
    let half = Wide::power_of_two(division.bits - 1);
    let below = division.signed && range.first >= half;
    let read = |u: Wide| {
        if below {
            u.subtract(Wide::power_of_two(division.bits))
        } else {
            Some(u)
        }
    };
    let divisor = Wide::from(division.divisor);
    let magnitude = divisor.magnitude()?;
    let quotient = |u: Wide| {
        let quotient = read(u)?.magnitude()?.floor(magnitude)?;
        if below == divisor.is_negative() {
            Some(quotient)
        } else {
            quotient.negate()
        }
    };
    let expected = |u: Wide| {
        let quotient = quotient(u)?;
        if division.remainder {
            read(u)?.subtract(quotient.multiply(divisor)?)
        } else {
            Some(quotient)
        }
    };
    let same = |u: Wide| {
        let difference = value.at(u)?.subtract(expected(u)?)?;
        Some(difference.is_multiple_of(modulus))
    };
    let (first, last) = (range.first, range.last);
    if !same(first)? || !same(last)? {
        return Some(false);
    }
    if first == last {
        return Some(true);
    }
    // Besides its quotient, the value changes with the dividend as the expected one does.
    let unit = if division.remainder {
        Wide::ONE
    } else {
        Wide::ZERO
    };
    if !value.unit.subtract(unit)?.is_multiple_of(modulus) {
        return Some(false);
    }
    if value.slope.is_zero() {
        return Some(quotient(first)? == quotient(last)?);
    }
    // The two quotients then need to differ by one number throughout.
    let times = if division.remainder {
        divisor.negate()?
    } else {
        Wide::ONE
    };
    let value = if value.times.subtract(times)?.is_multiple_of(modulus) {
        *value
    } else {
        let flipped = value.flipped()?;
        if !flipped.times.subtract(times)?.is_multiple_of(modulus) {
            return Some(false);
        }
        flipped
    };
    let apart = value.floor_at(first)?.subtract(quotient(first)?)?;
    let (a, b) = (read(first)?.magnitude()?, read(last)?.magnitude()?);
    let (least, most) = (a.min(b), a.max(b));
    let tail = magnitude.subtract(Wide::ONE)?;
    let mut points = vec![least, most];
    for left in [Wide::ZERO, tail] {
        // The least and the greatest magnitude in the range that leave this much.
        let up = least.subtract(left)?.add(tail)?.floor(magnitude)?;
        let down = most.subtract(left)?.floor(magnitude)?;
        for q in [up, down] {
            let point = q.multiply(magnitude)?.add(left)?;
            if least <= point && point <= most {
                points.push(point);
            }
        }
    }
    for point in points {
        let u = if below {
            Wide::power_of_two(division.bits).subtract(point)?
        } else {
            point
        };
        if value.floor_at(u)?.subtract(quotient(u)?)? != apart {
            return Some(false);
        }
    }
    Some(true)
}

/// `(x >> k) / d` is `x / (d << k)` for an unsigned `x`: a compiler shifts first where that
/// leaves a shorter multiplier.
fn undone_shift(graph: &Graph, division: Division) -> Division {
    if division.signed || division.remainder {
        return division;
    }
    let Node::Bin(BinOp::Shr, _, dividend, amount) = graph.node(division.dividend) else {
        return division;
    };
    let divisor = graph
        .known(amount)
        .and_then(|amount| division.divisor.checked_shl((amount & 63) as u32))
        .filter(|divisor| *divisor <= i128::from(mask(graph.bits(dividend))));
    match divisor {
        Some(divisor) => Division {
            dividend,
            bits: graph.bits(dividend),
            divisor,
            ..division
        },
        None => division,
    }
}
