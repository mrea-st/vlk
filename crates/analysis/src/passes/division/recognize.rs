//! Which values are quotients and remainders of others.
//!
//! A value that depends on one other value `u` alone is a function of it. Over each range of
//! `u` in which no sign and no comparison changes, that function is made of quotients rounded
//! down, and it is compared with the quotient by a divisor at the few dividends that decide
//! the whole range. No order or choice of the instructions is assumed.

use vlk_ir::ir::BinOp;
use vlk_ir::ir::semantics::mask;

use super::form::{self, Forms, Found, Linear, Single};
use super::value::{Graph, Id, Node};
use super::wide::Wide;

/// A dividend and its quotient, each so many times, modulo two to the power `width`. Both
/// numbers are the nearest to zero that say it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Division {
    pub dividend: Id,
    /// The width of the dividend.
    pub bits: u32,
    pub signed: bool,
    pub divisor: u64,
    pub dividends: i128,
    pub quotients: i128,
    /// 8, 16, 32 or 64.
    pub width: u32,
    /// How it is written; None where the code says as much already.
    pub written: Option<Written>,
}

/// A sum of a dividend, its quotient and its remainder, each so many times.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Written {
    pub dividends: i128,
    pub quotients: i128,
    pub remainders: i128,
}

/// The quotient of a dividend of `bits` bits, rounded toward zero, or its negative.
pub(super) struct Quotient {
    pub bits: u32,
    pub signed: bool,
    pub divisor: u64,
    pub negated: bool,
}

/// What it takes to say something: its operations, then the largest number in it.
type Cost = (usize, u128);

impl Written {
    /// The least costly of the ways to write `division`.
    fn of(division: &Division) -> Option<Self> {
        let Division {
            dividends,
            quotients,
            divisor,
            width,
            ..
        } = *division;
        let divisor = i128::from(divisor);
        let nearest =
            |factor: i128| form::nearest_to_zero(Wide::from(factor), width).and_then(Wide::to_i128);
        let mut ways = vec![Self {
            dividends,
            quotients,
            remainders: 0,
        }];
        if dividends != 0 {
            ways.push(Self {
                dividends: 0,
                quotients: nearest(quotients + dividends * divisor)?,
                remainders: dividends,
            });
            if quotients % divisor == 0 {
                let times = quotients / divisor;
                ways.push(Self {
                    dividends: nearest(dividends + times)?,
                    quotients: 0,
                    remainders: nearest(-times)?,
                });
            }
        }
        ways.into_iter().min_by_key(|way| way.cost(division))
    }

    fn cost(&self, division: &Division) -> Cost {
        let mut operations = 0;
        let mut largest = u128::from(division.divisor);
        let mut terms = 0;
        for (times, own) in [
            (self.dividends, 0),
            (self.quotients, 1),
            (self.remainders, 1),
        ] {
            if times != 0 {
                terms += 1;
                operations += own + usize::from(times.unsigned_abs() != 1);
                largest = largest.max(times.unsigned_abs());
            }
        }
        // A quotient is negated by its divisor.
        let negated = [self.dividends, self.quotients, self.remainders]
            .iter()
            .all(|times| *times <= 0)
            && !(terms == 1 && self.quotients == -1 && division.signed);
        (operations + terms - 1 + usize::from(negated), largest)
    }

    /// Whether it is a quotient or a remainder alone.
    pub fn alone(&self, signed: bool) -> bool {
        match (self.dividends, self.quotients, self.remainders) {
            (0, 1, 0) | (0, 0, 1) => true,
            (0, -1, 0) => signed,
            _ => false,
        }
    }

    pub fn reads_the_dividend_twice(&self) -> bool {
        [self.dividends, self.quotients, self.remainders]
            .iter()
            .filter(|times| **times != 0)
            .count()
            > 1
    }
}

/// The widths a register or an integer type has.
pub(super) fn whole(bits: u32) -> u32 {
    bits.max(8).next_power_of_two()
}

pub(super) fn find(graph: &Graph) -> Found {
    let mut found = Found::default();
    let mut ranges: rustc_hash::FxHashMap<Id, Vec<Forms>> = rustc_hash::FxHashMap::default();
    for id in 0..graph.len() {
        if !graph.may_divide(id) {
            continue;
        }
        let sources = std::iter::successors(graph.source(id), |source| graph.source(*source))
            .take(form::DEPTH as usize);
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
            let mut division = undone_shift(graph, division);
            division.written = Written::of(&division).filter(|way| {
                way.alone(division.signed)
                    || way.cost(&division) < cost(graph, &found, id, division.dividend)
            });
            found.insert(id, division);
        }
    }
    found
}

/// What it takes to compute `id` from `dividend` as the code does, with the quotients and
/// remainders found in it.
fn cost(graph: &Graph, found: &Found, mut id: Id, dividend: Id) -> Cost {
    let mut cost = (0, 0);
    // A part of a value takes what the value takes.
    while let Node::Low(inner, _) | Node::Signed(inner, _) = graph.node(id) {
        id = inner;
    }
    let whole = id;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut pending = vec![id];
    while let Some(id) = pending.pop() {
        if id <= dividend && graph.known(id).is_none() || !seen.insert(id) {
            continue;
        }
        if id != whole
            && let Some(division) = found.get(&id)
            && let Some(written) = division.written
        {
            let (operations, largest) = written.cost(division);
            cost = (cost.0 + operations, cost.1.max(largest));
            continue;
        }
        match graph.node(id) {
            Node::Leaf { .. } => {}
            Node::Const(value) => cost.1 = cost.1.max(u128::from((value as i64).unsigned_abs())),
            Node::Low(inner, _) | Node::Signed(inner, _) => pending.push(inner),
            Node::Bin(_, _, a, b) => {
                cost.0 += 1;
                pending.extend([a, b]);
            }
            Node::Select {
                compared, chosen, ..
            } => {
                cost.0 += 2;
                pending.extend(compared.into_iter().chain(chosen));
            }
        }
    }
    cost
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
    .map(|(first, last)| Forms::new(dividend, bits, Wide::from(first), Wide::from(last)))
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
    let mut values: Vec<Linear> = Vec::new();
    let mut found_terms = Vec::new();
    for range in forms.iter_mut() {
        let value = range.value(graph, found, id, width, 0)?;
        let (value, terms) = range.terms(&value, width)?;
        values.push(value);
        found_terms.extend(terms);
    }
    for terms in found_terms {
        for signed in [false, true] {
            let candidate = Division {
                dividend,
                bits,
                signed,
                divisor: terms.divisor,
                dividends: terms.dividend.to_i128()?,
                quotients: terms.quotient.to_i128()?,
                width,
                written: None,
            };
            // A mask or a shift says as much of an unsigned value.
            if (!signed && terms.divisor.is_power_of_two())
                || (signed && (whole(bits) != bits || width < bits))
                || (signed && terms.divisor >= 1 << (bits - 1))
                || (whole(bits) != bits && !candidate.is_simple())
            {
                continue;
            }
            if forms
                .iter_mut()
                .zip(&values)
                .all(|(range, value)| range.agrees(&candidate, value) == Some(true))
            {
                return Some(candidate);
            }
        }
    }
    None
}

impl Division {
    /// Whether it is a quotient or a remainder, and nothing more.
    fn is_simple(&self) -> bool {
        Written::of(self).is_some_and(|written| written.alone(self.signed))
    }
}

/// How much more `value`, a quotient rounded down, is than `quotient` where that is one
/// number over the whole range.
///
/// Both are quotients rounded down. With the dividend's magnitude written as `q * d + r`, the
/// numerator of the value less `q` times its denominator is linear in `q` and `r`, and the
/// two differ by the same number while it stays within the denominator. It is least and
/// greatest at an end of the range, or where `r` is 0 or `d - 1` in the first or last whole
/// interval.
pub(super) fn apart(quotient: &Quotient, range: &Forms, value: &Single) -> Option<Wide> {
    let power = Wide::power_of_two(quotient.bits);
    let below = quotient.signed && range.first >= Wide::power_of_two(quotient.bits - 1);
    let magnitude = |u: Wide| if below { power.subtract(u) } else { Some(u) };
    let divisor = Wide::from(quotient.divisor);
    let apart = |u: Wide| {
        let expected = magnitude(u)?.floor(divisor)?;
        let value = value.floor_at(u)?;
        if below == quotient.negated {
            value.subtract(expected)
        } else {
            value.add(expected)
        }
    };
    let (first, last) = (range.first, range.last);
    let same = apart(first)?;
    if apart(last)? != same {
        return None;
    }
    let (a, b) = (magnitude(first)?, magnitude(last)?);
    let (least, most) = (a.min(b), a.max(b));
    let tail = divisor.subtract(Wide::ONE)?;
    for left in [Wide::ZERO, tail] {
        // The least and the greatest magnitude in the range that leave this much.
        let up = least.subtract(left)?.add(tail)?.floor(divisor)?;
        let down = most.subtract(left)?.floor(divisor)?;
        for q in [up, down] {
            let point = q.multiply(divisor)?.add(left)?;
            if least <= point && point <= most && apart(magnitude(point)?)? != same {
                return None;
            }
        }
    }
    Some(same)
}

/// `(x >> k) / d` is `x / (d << k)` for an unsigned `x`: a compiler shifts first where that
/// leaves a shorter multiplier.
fn undone_shift(graph: &Graph, division: Division) -> Division {
    if division.signed || division.dividends != 0 {
        return division;
    }
    let shifted = match graph.node(division.dividend) {
        Node::Low(shifted, _) => shifted,
        _ => division.dividend,
    };
    let Node::Bin(BinOp::Shr, _, whole, amount) = graph.node(shifted) else {
        return division;
    };
    let Some(amount) = graph.known(amount).map(|amount| (amount & 63) as u32) else {
        return division;
    };
    // The bits that are left after the shift are those of a part of what is shifted.
    let bits = amount + division.bits;
    let part = match graph.node(whole) {
        Node::Low(whole, _) => whole,
        _ => whole,
    };
    let dividend = if bits >= graph.bits(whole) {
        Some(whole)
    } else {
        graph.find(Node::Low(part, bits))
    };
    let Some(dividend) = dividend else {
        return division;
    };
    let divisor = Some(u128::from(division.divisor) << amount)
        .filter(|divisor| *divisor <= u128::from(mask(graph.bits(dividend))));
    match divisor {
        Some(divisor) => Division {
            dividend,
            bits: graph.bits(dividend),
            divisor: divisor as u64,
            ..division
        },
        None => division,
    }
}
