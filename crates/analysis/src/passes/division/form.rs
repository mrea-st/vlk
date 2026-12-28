//! A value as an exact function of a dividend `u` over a range of it: a sum of `u`, a
//! constant and quotients rounded down, each with a factor.

use std::cell::OnceCell;

use rustc_hash::FxHashMap;

use vlk_ir::ir::semantics::{mask, sign_extend};
use vlk_ir::ir::{BinOp, Cond};

use super::recognize::{Division, Quotient, apart};
use super::value::{Graph, Id, Node};
use super::wide::Wide;

/// No quotient takes more steps from its dividend; deeper values are not followed.
pub(super) const DEPTH: u32 = 64;

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Linear {
    constant: Wide,
    unit: Wide,
    /// The quotients by their number, ascending, and what each is multiplied by.
    floors: Vec<(usize, Wide)>,
}

impl Linear {
    fn constant(value: Wide) -> Self {
        Self {
            constant: value,
            ..Self::default()
        }
    }

    fn is_constant(&self) -> bool {
        self.unit.is_zero() && self.floors.is_empty()
    }

    fn scaled(&self, by: Wide) -> Option<Self> {
        if by.is_zero() {
            return Some(Self::default());
        }
        Some(Self {
            constant: self.constant.multiply(by)?,
            unit: self.unit.multiply(by)?,
            floors: self
                .floors
                .iter()
                .map(|(floor, times)| Some((*floor, times.multiply(by)?)))
                .collect::<Option<_>>()?,
        })
    }

    fn plus(&self, other: &Self) -> Option<Self> {
        let mut floors = self.floors.clone();
        for (floor, times) in &other.floors {
            match floors.binary_search_by_key(floor, |(floor, _)| *floor) {
                Ok(at) => {
                    floors[at].1 = floors[at].1.add(*times)?;
                    if floors[at].1.is_zero() {
                        floors.remove(at);
                    }
                }
                Err(at) => floors.insert(at, (*floor, *times)),
            }
        }
        Some(Self {
            constant: self.constant.add(other.constant)?,
            unit: self.unit.add(other.unit)?,
            floors,
        })
    }

    fn minus(&self, other: &Self) -> Option<Self> {
        self.plus(&other.scaled(Wide::ONE.negate()?)?)
    }

    /// The function congruent to this one modulo two to the power `width` whose factors
    /// are nearest to zero.
    fn reduced(&self, width: u32) -> Option<Self> {
        let nearest = |factor: Wide| nearest_to_zero(factor, width);
        Some(Self {
            constant: nearest(self.constant)?,
            unit: nearest(self.unit)?,
            floors: self
                .floors
                .iter()
                .map(|(floor, times)| Some((*floor, nearest(*times)?)))
                .filter(|floor| floor.is_none_or(|(_, times)| !times.is_zero()))
                .collect::<Option<_>>()?,
        })
    }
}

/// `constant + unit * u + times * floor((slope * u + offset) / by)`. Where `times` is
/// one, everything is in the quotient.
#[derive(Clone, Copy, Debug)]
pub(super) struct Single {
    pub constant: Wide,
    pub unit: Wide,
    pub times: Wide,
    pub slope: Wide,
    pub offset: Wide,
    pub by: Wide,
}

impl Single {
    fn quotient(slope: Wide, offset: Wide, by: Wide) -> Self {
        Self {
            constant: Wide::ZERO,
            unit: Wide::ZERO,
            times: Wide::ONE,
            slope,
            offset,
            by,
        }
    }

    /// The quotient with the opposite factor: `-floor(n / d)` is
    /// `floor((-n + d - 1) / d)`.
    pub fn flipped(self) -> Option<Self> {
        Some(Self {
            times: self.times.negate()?,
            slope: self.slope.negate()?,
            offset: self.offset.negate()?.add(self.by.subtract(Wide::ONE)?)?,
            ..self
        })
    }

    /// Takes the rest into a quotient that is multiplied by one or minus one.
    fn joined(self) -> Option<Self> {
        let whole = if self.times == Wide::ONE.negate()? {
            self.flipped()?
        } else {
            self
        };
        if whole.times != Wide::ONE {
            return Some(self);
        }
        Some(Self::quotient(
            whole.slope.add(whole.unit.multiply(whole.by)?)?,
            whole.offset.add(whole.constant.multiply(whole.by)?)?,
            whole.by,
        ))
    }

    /// What it has beside the quotient.
    fn rest(&self) -> Linear {
        Linear {
            constant: self.constant,
            unit: self.unit,
            floors: Vec::new(),
        }
    }

    /// The two ways to take the dividend out of the quotient a whole number of times: how
    /// often, and the slope that is left. The way that leaves less comes first.
    fn splits(&self) -> Option<[(Wide, Wide); 2]> {
        let (units, slope) = self.slope.divide(self.by)?;
        let less = (units, slope);
        let more = (units.add(Wide::ONE)?, slope.subtract(self.by)?);
        Some(if more.1.magnitude()? < slope {
            [more, less]
        } else {
            [less, more]
        })
    }

    /// The quotient alone at `u`.
    pub fn floor_at(self, u: Wide) -> Option<Wide> {
        self.slope.multiply(u)?.add(self.offset)?.floor(self.by)
    }

    pub fn at(self, u: Wide) -> Option<Wide> {
        let rest = self.constant.add(self.unit.multiply(u)?)?;
        if self.times.is_zero() {
            return Some(rest);
        }
        rest.add(self.times.multiply(self.floor_at(u)?)?)
    }
}

/// The number congruent to `value` modulo two to the power `width` that is nearest to zero.
pub(super) fn nearest_to_zero(value: Wide, width: u32) -> Option<Wide> {
    let (_, low) = value.divide(Wide::power_of_two(width))?;
    if low >= Wide::power_of_two(width - 1) {
        low.subtract(Wide::power_of_two(width))
    } else {
        Some(low)
    }
}

/// A sum of a dividend and its quotient by `divisor`, each so many times.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Terms {
    pub dividend: Wide,
    pub quotient: Wide,
    pub divisor: u64,
}

struct Floor {
    of: Linear,
    by: Wide,
    /// The two as one quotient, once it was asked for.
    single: OnceCell<Option<Single>>,
}

/// The values of a graph as functions of one of them, over a range of its values.
pub(super) struct Forms {
    dividend: Id,
    bits: u32,
    pub first: Wide,
    pub last: Wide,
    floors: Vec<Floor>,
    rounded: FxHashMap<(Linear, Wide), Linear>,
    /// The values asked for, by their bits and whether each was found to be a quotient or
    /// remainder by then: that gives it another form.
    known: FxHashMap<(Id, u32, bool), Option<Linear>>,
}

impl Forms {
    pub fn new(dividend: Id, bits: u32, first: Wide, last: Wide) -> Self {
        Self {
            dividend,
            bits,
            first,
            last,
            floors: Vec::new(),
            rounded: FxHashMap::default(),
            known: FxHashMap::default(),
        }
    }

    fn single(&self, linear: &Linear) -> Option<Single> {
        // A quotient whose factor divides the rest takes the rest in: a later one is
        // computed from earlier ones, so what they have in common cancels.
        let alone = linear.unit.is_zero() && linear.floors.len() == 1;
        let joining = (0..linear.floors.len()).rev().find(|at| {
            let factor = linear.floors[*at].1.magnitude();
            factor.is_some_and(|factor| {
                factor == Wide::ONE
                    || !alone
                        && linear.unit.is_multiple_of(factor)
                        && linear
                            .floors
                            .iter()
                            .all(|(_, times)| times.is_multiple_of(factor))
            })
        });
        if let Some(value) = joining.and_then(|at| self.joined(linear, at)) {
            return Some(value);
        }
        match linear.floors.as_slice() {
            [] => Some(Single {
                constant: linear.constant,
                unit: linear.unit,
                times: Wide::ZERO,
                slope: Wide::ZERO,
                offset: Wide::ZERO,
                by: Wide::ONE,
            }),
            [(floor, times)] => {
                let inner = self.numbered_single(*floor)?;
                Single {
                    constant: linear.constant.add(inner.constant.multiply(*times)?)?,
                    unit: linear.unit.add(inner.unit.multiply(*times)?)?,
                    times: inner.times.multiply(*times)?,
                    ..inner
                }
                .joined()
            }
            _ => None,
        }
    }

    /// The quotient with the number `floor`. It is made of earlier ones, so it stays the same.
    fn numbered_single(&self, floor: usize) -> Option<Single> {
        let Floor { of, by, single } = &self.floors[floor];
        *single.get_or_init(|| self.divided(of, *by))
    }

    /// `linear` as its quotient at `at`, whose factor divides all the others.
    fn joined(&self, linear: &Linear, at: usize) -> Option<Single> {
        let mut rest = linear.clone();
        let (floor, times) = rest.floors.remove(at);
        let factor = times.magnitude()?;
        let (constant, left) = linear.constant.divide(factor)?;
        rest.constant = constant;
        rest.unit = rest.unit.floor(factor)?;
        for (_, times) in &mut rest.floors {
            *times = times.floor(factor)?;
        }
        let Floor { of, by, .. } = &self.floors[floor];
        let value = if times.is_negative() {
            // `-floor(n / d)` is `floor((-n + d - 1) / d)`.
            let of = of
                .scaled(Wide::ONE.negate()?)?
                .plus(&Linear::constant(by.subtract(Wide::ONE)?))?;
            self.divided(&of.plus(&rest.scaled(*by)?)?, *by)?
        } else if rest == Linear::default() {
            self.numbered_single(floor)?
        } else {
            self.divided(&of.plus(&rest.scaled(*by)?)?, *by)?
        };
        Some(Single {
            constant: value.constant.multiply(factor)?.add(left)?,
            unit: value.unit.multiply(factor)?,
            times: value.times.multiply(factor)?,
            ..value
        })
    }

    /// `floor(of / by)`.
    fn divided(&self, of: &Linear, by: Wide) -> Option<Single> {
        let inner = self.single(of)?;
        if inner.times.is_zero() {
            return Some(Single::quotient(inner.unit, inner.constant, by));
        }
        if inner.times == Wide::ONE {
            // floor(floor(n / a) / b) is floor(n / (a * b)).
            return Some(Single {
                by: inner.by.multiply(by)?,
                ..inner
            });
        }
        let inner = if inner.times.is_negative() {
            inner.flipped()?
        } else {
            inner
        };
        let common = inner.times;
        let divides = |value: Wide| value.is_multiple_of(common);
        if divides(inner.constant) && divides(inner.unit) && divides(by) {
            let whole = Single {
                constant: inner.constant.floor(common)?,
                unit: inner.unit.floor(common)?,
                times: Wide::ONE,
                ..inner
            }
            .joined()?;
            return Some(Single {
                by: whole.by.multiply(by.floor(common)?)?,
                ..whole
            });
        }
        let divides = |value: Wide| value.is_multiple_of(by);
        if divides(inner.constant) && divides(inner.unit) && divides(inner.times) {
            return Single {
                constant: inner.constant.floor(by)?,
                unit: inner.unit.floor(by)?,
                times: inner.times.floor(by)?,
                ..inner
            }
            .joined();
        }
        self.divided_again(&inner, by)
    }

    /// `floor(value / by)`, where that is a quotient of the quotient in `value` by a whole
    /// number over the values that one has.
    fn divided_again(&self, value: &Single, by: Wide) -> Option<Single> {
        if !value.unit.is_zero() {
            return None;
        }
        let (a, b) = (value.floor_at(self.first)?, value.floor_at(self.last)?);
        if a.min(b).is_negative() {
            return None;
        }
        let range = Self::new(self.dividend, u64::BITS, a.min(b), a.max(b));
        let part = Single::quotient(value.times, value.constant, by);
        let nearest = by.floor(value.times)?;
        [nearest, nearest.add(Wide::ONE)?]
            .into_iter()
            .find_map(|divisor| {
                let quotient = Quotient {
                    bits: u64::BITS,
                    signed: false,
                    divisor: divisor.to_u64().filter(|divisor| *divisor > 1)?,
                    negated: false,
                };
                let apart = apart(&quotient, &range, &part)?;
                Single {
                    constant: apart,
                    times: Wide::ONE,
                    by: value.by.multiply(divisor)?,
                    ..*value
                }
                .joined()
            })
    }

    /// The least and the greatest value over the range, or bounds of them.
    fn bounds(&self, linear: &Linear) -> Option<(Wide, Wide)> {
        let single = self.single(linear)?;
        // What only rises or only falls is least and greatest at the ends.
        let turned = single.slope.multiply(single.times)?;
        if turned.is_zero()
            || single.unit.is_zero()
            || turned.is_negative() == single.unit.is_negative()
        {
            let (a, b) = (single.at(self.first)?, single.at(self.last)?);
            return Some((a.min(b), a.max(b)));
        }
        // The quotient is the fraction less at most (by - 1) / by.
        let slack = single.times.multiply(single.by.subtract(Wide::ONE)?)?;
        let at = |u: Wide| {
            let rest = single.constant.add(single.unit.multiply(u)?)?;
            let fraction = single.slope.multiply(u)?.add(single.offset)?;
            rest.multiply(single.by)?
                .add(fraction.multiply(single.times)?)
        };
        let (a, b) = (at(self.first)?, at(self.last)?);
        let (mut least, mut most) = (a.min(b), a.max(b));
        if slack.is_negative() {
            most = most.subtract(slack)?;
        } else {
            least = least.subtract(slack)?;
        }
        let up = least.add(single.by.subtract(Wide::ONE)?)?;
        Some((up.floor(single.by)?, most.floor(single.by)?))
    }

    fn floor(&mut self, of: &Linear, by: Wide) -> Option<Linear> {
        let key = (of.clone(), by);
        if let Some(rounded) = self.rounded.get(&key) {
            return Some(rounded.clone());
        }
        let (whole, rest): (Vec<_>, Vec<_>) = of
            .floors
            .iter()
            .copied()
            .partition(|(_, times)| times.is_multiple_of(by));
        let rounded = match self.unrounded(of, by) {
            Some(value) => value,
            // Whole multiples of the divisor are not rounded.
            None if !whole.is_empty() => {
                let rest = Linear {
                    floors: rest,
                    ..of.clone()
                };
                let whole = Linear {
                    floors: whole,
                    ..Linear::default()
                };
                self.floor(&rest, by)?.plus(&self.unrounded(&whole, by)?)?
            }
            // A quotient of another stays one, so that what both have in common cancels.
            None if !of.floors.is_empty() => self.numbered(of, by),
            None => match self.divided(of, by).and_then(|value| self.whole(&value)) {
                Some(value) => value,
                None => self.numbered(of, by),
            },
        };
        self.rounded.insert(key, rounded.clone());
        Some(rounded)
    }

    fn numbered(&mut self, of: &Linear, by: Wide) -> Linear {
        let same = |floor: &Floor| floor.of == *of && floor.by == by;
        let number = self.floors.iter().position(same).unwrap_or_else(|| {
            self.floors.push(Floor {
                of: of.clone(),
                by,
                single: OnceCell::new(),
            });
            self.floors.len() - 1
        });
        Linear {
            floors: vec![(number, Wide::ONE)],
            ..Linear::default()
        }
    }

    /// The dividend read as a number of its width.
    fn number(&self, signed: bool) -> Option<Linear> {
        let below = signed && self.first >= Wide::power_of_two(self.bits - 1);
        let constant = if below {
            Wide::power_of_two(self.bits).negate()?
        } else {
            Wide::ZERO
        };
        if self.first == self.last {
            return Some(Linear::constant(constant.add(self.first)?));
        }
        Some(Linear {
            constant,
            unit: Wide::ONE,
            floors: Vec::new(),
        })
    }

    /// The quotient of the dividend, rounded toward zero.
    fn quotient(&mut self, signed: bool, divisor: u64) -> Option<Linear> {
        let number = self.number(signed)?;
        let by = Wide::from(divisor);
        let (number, sign) = if number.constant.is_negative() {
            let minus_one = Wide::ONE.negate()?;
            (number.scaled(minus_one)?, minus_one)
        } else {
            (number, Wide::ONE)
        };
        let quotient = match self.unrounded(&number, by) {
            Some(value) => value,
            None => self.numbered(&number, by),
        };
        quotient.scaled(sign)
    }

    /// `value` in terms of the quotient of the dividend by a whole number, so that a quotient
    /// computed from the dividend in two ways is the same one.
    fn whole(&mut self, value: &Single) -> Option<Linear> {
        if value.times.is_zero() {
            return Some(value.rest());
        }
        for split in value.splits()? {
            if split.1.is_zero() {
                continue;
            }
            let nearest = value.by.floor(split.1.magnitude()?)?;
            for divisor in [nearest, nearest.add(Wide::ONE)?] {
                let Some(divisor) = divisor.to_u64().filter(|divisor| *divisor > 1) else {
                    continue;
                };
                for signed in [false, true] {
                    if let Some(whole) = self.in_terms_of(value, split, signed, divisor) {
                        return Some(whole);
                    }
                }
            }
        }
        None
    }

    /// `value`, whose quotient has the dividend and the rest of the slope as `split` says, in
    /// terms of the quotient of the dividend by `divisor`.
    fn in_terms_of(
        &mut self,
        value: &Single,
        (units, slope): (Wide, Wide),
        signed: bool,
        divisor: u64,
    ) -> Option<Linear> {
        let quotient = Quotient {
            bits: self.bits,
            signed,
            divisor,
            negated: slope.is_negative(),
        };
        let part = Single::quotient(slope, value.offset, value.by);
        let apart = apart(&quotient, self, &part)?;
        let whole = self.quotient(signed, divisor)?;
        let whole = if quotient.negated {
            whole.scaled(Wide::ONE.negate()?)?
        } else {
            whole
        };
        let whole = whole.plus(&Linear {
            constant: apart,
            unit: units,
            floors: Vec::new(),
        })?;
        value.rest().plus(&whole.scaled(value.times)?)
    }

    /// `linear` with each quotient in terms of one of the dividend by a whole number, where
    /// it is one.
    fn settled(&mut self, linear: &Linear) -> Option<Linear> {
        let mut settled = Linear {
            floors: Vec::new(),
            ..linear.clone()
        };
        for (floor, times) in &linear.floors {
            let alone = Linear {
                floors: vec![(*floor, Wide::ONE)],
                ..Linear::default()
            };
            let whole = self.single(&alone).and_then(|value| self.whole(&value));
            settled = settled.plus(&whole.unwrap_or(alone).scaled(*times)?)?;
        }
        Some(settled)
    }

    /// How often a value congruent to `linear` modulo two to the power `width` has the
    /// dividend and its quotient by a whole number, and that number.
    pub fn terms(&mut self, linear: &Linear, width: u32) -> Option<(Linear, Option<Terms>)> {
        let reduced = linear.reduced(width)?;
        let whole = |forms: &Self, linear: &Linear| match linear.floors.as_slice() {
            [] => Some(None),
            [(floor, times)] => {
                let Floor { of, by, .. } = &forms.floors[*floor];
                let sign = of.unit;
                let whole = of.floors.is_empty() && sign.magnitude()? == Wide::ONE;
                whole.then_some(Some(Terms {
                    dividend: linear.unit,
                    quotient: times.multiply(sign)?,
                    divisor: by.to_u64()?,
                }))
            }
            _ => None,
        };
        if let Some(terms) = whole(self, &reduced) {
            return Some((reduced, terms));
        }
        let single = self.single(&reduced);
        let value = match single.and_then(|value| self.whole(&value)) {
            Some(value) => value,
            None => self.settled(&reduced)?,
        };
        let reduced = value.reduced(width)?;
        let terms = whole(self, &reduced)?;
        Some((reduced, terms))
    }

    /// Whether the value is what `division` says over the whole range.
    pub fn agrees(&mut self, division: &Division, value: &Linear) -> Option<bool> {
        let expected = self.combined(division)?;
        let same = |value: &Linear| {
            let apart = value.minus(&expected)?.reduced(division.width)?;
            Some(apart == Linear::default())
        };
        if same(value)? {
            return Some(true);
        }
        // Quotients by two numbers may be the same over the range.
        let single = self.single(value)?;
        for split in single.splits()? {
            let value = self.in_terms_of(&single, split, division.signed, division.divisor);
            if value.is_some_and(|value| same(&value) == Some(true)) {
                return Some(true);
            }
        }
        Some(false)
    }

    fn combined(&mut self, division: &Division) -> Option<Linear> {
        let dividend = self.number(division.signed)?;
        let quotient = self.quotient(division.signed, division.divisor)?;
        dividend
            .scaled(Wide::from(division.dividends))?
            .plus(&quotient.scaled(Wide::from(division.quotients))?)
    }

    /// `floor(of / by)` where nothing is rounded, or all to one number.
    fn unrounded(&self, of: &Linear, by: Wide) -> Option<Linear> {
        if by == Wide::ONE {
            return Some(of.clone());
        }
        let whole = of.unit.is_multiple_of(by)
            && of.floors.iter().all(|(_, times)| times.is_multiple_of(by));
        if whole {
            return Some(Linear {
                constant: of.constant.floor(by)?,
                unit: of.unit.floor(by)?,
                floors: of
                    .floors
                    .iter()
                    .map(|(floor, times)| Some((*floor, times.floor(by)?)))
                    .collect::<Option<_>>()?,
            });
        }
        if let Some((least, most)) = self.bounds(of)
            && let (Some(least), Some(most)) = (least.floor(by), most.floor(by))
            && least == most
        {
            return Some(Linear::constant(least));
        }
        None
    }

    /// The low bits of a value congruent to `linear`.
    fn low(&mut self, linear: &Linear, bits: u32) -> Option<Linear> {
        let power = Wide::power_of_two(bits);
        let above = self.floor(linear, power)?;
        linear.minus(&above.scaled(power)?)
    }

    /// The low bits of a value congruent to `linear`, read as a signed number.
    fn low_signed(&mut self, linear: &Linear, bits: u32) -> Option<Linear> {
        let half = Linear::constant(Wide::power_of_two(bits - 1));
        self.low(&linear.plus(&half)?, bits)?.minus(&half)
    }

    /// The value itself, of 64 bits.
    fn exact(&mut self, graph: &Graph, found: &Found, id: Id, depth: u32) -> Option<Linear> {
        self.part(graph, found, id, u64::BITS, depth)
    }

    /// The low `bits` bits of the value.
    fn part(
        &mut self,
        graph: &Graph,
        found: &Found,
        id: Id,
        bits: u32,
        depth: u32,
    ) -> Option<Linear> {
        let bits = graph.bits(id).clamp(1, bits);
        let congruent = self.value(graph, found, id, bits, depth)?;
        self.low(&congruent, bits)
    }

    fn exact_signed(
        &mut self,
        graph: &Graph,
        found: &Found,
        id: Id,
        bits: u32,
        depth: u32,
    ) -> Option<Linear> {
        let congruent = self.value(graph, found, id, bits, depth)?;
        self.low_signed(&congruent, bits)
    }

    /// The quotient of `dividend`, rounded toward zero, where its sign is known.
    fn truncated(&mut self, dividend: &Linear, divisor: i128) -> Option<Linear> {
        let magnitude = Wide::from(divisor).magnitude()?;
        if magnitude.is_zero() {
            return None;
        }
        let (least, most) = self.bounds(dividend)?;
        let minus_one = Wide::ONE.negate()?;
        let (positive, quotient) = if !least.is_negative() {
            (true, self.floor(dividend, magnitude)?)
        } else if most <= Wide::ZERO {
            let dividend = dividend.scaled(minus_one)?;
            (false, self.floor(&dividend, magnitude)?)
        } else {
            return None;
        };
        if positive == (divisor > 0) {
            Some(quotient)
        } else {
            quotient.scaled(minus_one)
        }
    }

    /// What a quotient or remainder found earlier is, as a function of its dividend.
    fn divided_value(
        &mut self,
        graph: &Graph,
        found: &Found,
        division: &Division,
        depth: u32,
    ) -> Option<Linear> {
        let dividend = if division.signed {
            self.exact_signed(graph, found, division.dividend, division.bits, depth)?
        } else {
            self.exact(graph, found, division.dividend, depth)?
        };
        let quotient = self.truncated(&dividend, i128::from(division.divisor))?;
        dividend
            .scaled(Wide::from(division.dividends))?
            .plus(&quotient.scaled(Wide::from(division.quotients))?)
    }

    /// A function congruent to the value of the node modulo two to the power `bits`.
    pub fn value(
        &mut self,
        graph: &Graph,
        found: &Found,
        id: Id,
        bits: u32,
        depth: u32,
    ) -> Option<Linear> {
        let id = graph.assumed(id, bits);
        // The dividend may be the low part of another value, which other parts are cut from.
        let (whole, width) = match graph.node(self.dividend) {
            Node::Low(whole, width) => (whole, width),
            _ => (self.dividend, 0),
        };
        if id == self.dividend || id == whole && bits <= width {
            return self.number(false);
        }
        if let Some(value) = graph.known(id) {
            return Some(Linear::constant(Wide::from(i128::from(sign_extend(
                value, bits,
            )))));
        }
        // A value computed before the dividend does not depend on it.
        if depth == DEPTH || id < whole {
            return None;
        }
        let division = found.get(&id);
        let key = (id, bits, division.is_some());
        if let Some(known) = self.known.get(&key) {
            return known.clone();
        }
        let mut value = None;
        if let Some(division) = division
            && division.width >= bits.min(graph.bits(id))
        {
            value = self.divided_value(graph, found, division, depth + 1);
            if division.width < bits {
                value = value.and_then(|value| self.low(&value, division.width));
            }
        }
        if value.is_none() {
            value = self.computed(graph, found, id, bits, depth + 1);
        }
        // A multiple of two to the power `bits` changes none of them.
        let power = Wide::power_of_two(bits);
        if let Some(value) = &mut value {
            value
                .floors
                .retain(|(_, times)| !times.is_multiple_of(power));
        }
        self.known.insert(key, value.clone());
        value
    }

    fn computed(
        &mut self,
        graph: &Graph,
        found: &Found,
        id: Id,
        bits: u32,
        depth: u32,
    ) -> Option<Linear> {
        match graph.node(id) {
            Node::Leaf { .. } | Node::Const(_) => None,
            Node::Low(a, width) => {
                let value = self.value(graph, found, a, bits.min(width), depth)?;
                if bits <= width {
                    Some(value)
                } else {
                    self.low(&value, width)
                }
            }
            Node::Signed(a, width) => {
                if bits <= width {
                    self.value(graph, found, a, bits, depth)
                } else {
                    self.exact_signed(graph, found, a, width, depth)
                }
            }
            Node::Select {
                cond,
                width,
                compared: [a, b],
                chosen: [then, els],
            } => match self.decided(graph, found, cond, width, [a, b], depth) {
                Some(true) => self.value(graph, found, then, bits, depth),
                Some(false) => self.value(graph, found, els, bits, depth),
                None => {
                    let then = self.value(graph, found, then, bits, depth)?;
                    let els = self.value(graph, found, els, bits, depth)?;
                    let a = self.exact(graph, found, a, depth)?;
                    let b = self.exact(graph, found, b, depth)?;
                    let apart = self.differs(&a.minus(&b)?)?;
                    match cond {
                        Cond::Ne => Self::chosen(&apart, &then, &els),
                        Cond::Eq => Self::chosen(&apart, &els, &then),
                        _ => None,
                    }
                }
            },
            Node::Bin(op, width, a, b) => {
                self.operation(graph, found, op, width, [a, b], bits, depth)
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "an operation, and what its value is asked with"
    )]
    fn operation(
        &mut self,
        graph: &Graph,
        found: &Found,
        op: BinOp,
        width: u32,
        [a, b]: [Id; 2],
        bits: u32,
        depth: u32,
    ) -> Option<Linear> {
        let known = graph.known(b);
        match op {
            BinOp::Add | BinOp::Sub => {
                let a = self.value(graph, found, a, bits, depth)?;
                let b = self.value(graph, found, b, bits, depth)?;
                if op == BinOp::Add {
                    a.plus(&b)
                } else {
                    a.minus(&b)
                }
            }
            BinOp::Mul => {
                let factor = Wide::from(i128::from(sign_extend(known?, bits)));
                self.value(graph, found, a, bits, depth)?.scaled(factor)
            }
            BinOp::Shl => {
                let amount = (known? & 63) as u32;
                if amount >= bits {
                    return Some(Linear::default());
                }
                self.value(graph, found, a, bits - amount, depth)?
                    .scaled(Wide::power_of_two(amount))
            }
            BinOp::MulHigh => {
                let product = self
                    .exact(graph, found, a, depth)?
                    .scaled(Wide::from(known?))?;
                self.floor(&product, Wide::power_of_two(64))
            }
            BinOp::MulHighS => {
                let product = self
                    .exact_signed(graph, found, a, 64, depth)?
                    .scaled(Wide::from(i128::from(known? as i64)))?;
                self.floor(&product, Wide::power_of_two(64))
            }
            BinOp::Shr => {
                let amount = (known? & 63) as u32;
                let value = if bits + amount < graph.bits(a) {
                    self.value(graph, found, a, bits + amount, depth)?
                } else {
                    self.exact(graph, found, a, depth)?
                };
                self.floor(&value, Wide::power_of_two(amount))
            }
            BinOp::Sar => {
                let amount = (known? & 63) as u32;
                let by = Wide::power_of_two(amount);
                if bits + amount <= width {
                    let value = self.value(graph, found, a, bits + amount, depth)?;
                    return self.floor(&value, by);
                }
                let value = self.exact_signed(graph, found, a, width, depth)?;
                let shifted = self.floor(&value, by)?;
                self.cut(shifted, width, bits)
            }
            BinOp::DivU | BinOp::ModU => {
                let value = self.exact(graph, found, a, depth)?;
                let divisor = i128::from(known?);
                let quotient = self.truncated(&value, divisor)?;
                if op == BinOp::DivU {
                    Some(quotient)
                } else {
                    value.minus(&quotient.scaled(Wide::from(divisor))?)
                }
            }
            BinOp::DivS | BinOp::ModS => {
                let value = self.exact_signed(graph, found, a, width, depth)?;
                let divisor = i128::from(sign_extend(known?, width));
                let quotient = self.truncated(&value, divisor)?;
                let result = if op == BinOp::DivS {
                    quotient
                } else {
                    value.minus(&quotient.scaled(Wide::from(divisor))?)?
                };
                self.cut(result, width, bits)
            }
            BinOp::And => {
                let read = known.map_or(bits, |mask| bits.min(64 - mask.leading_zeros()));
                let (value, chosen) = self.beside_constant(graph, found, a, b, read, depth)?;
                // A mask of every bit the value may have keeps it.
                let most = mask(graph.bits(a).max(graph.bits(b)));
                if chosen & most == most {
                    self.cut(value, read, bits)
                } else {
                    self.masked(&value, chosen & mask(read))
                }
            }
            BinOp::Xor => {
                let (value, chosen) = self.beside_constant(graph, found, a, b, bits, depth)?;
                if chosen & mask(bits) == 0 {
                    Some(value)
                } else if chosen & mask(bits) == mask(bits) {
                    // `~x` is `-x - 1`.
                    Linear::constant(Wide::ONE.negate()?).minus(&value)
                } else {
                    None
                }
            }
            BinOp::Or => {
                // Bits that no more than one side has add up.
                let a = self.part(graph, found, a, bits, depth)?;
                let b = self.part(graph, found, b, bits, depth)?;
                if self.apart(&a, &b)? || self.apart(&b, &a)? {
                    a.plus(&b)
                } else {
                    None
                }
            }
        }
    }

    /// Whether `above` has no bit at or below the highest that `below` may have.
    fn apart(&self, above: &Linear, below: &Linear) -> Option<bool> {
        let (least, most) = self.bounds(below)?;
        let power = |bits: &u32| Wide::power_of_two(*bits);
        let end = (0..=64).find(|bits| most < power(bits))?;
        let multiple = |factor: Wide| factor.is_multiple_of(power(&end));
        Some(
            !least.is_negative()
                && multiple(above.constant)
                && multiple(above.unit)
                && above.floors.iter().all(|(_, times)| multiple(*times)),
        )
    }

    /// The low `width` bits of a result where more of them are read.
    fn cut(&mut self, value: Linear, width: u32, bits: u32) -> Option<Linear> {
        if bits <= width {
            Some(value)
        } else {
            self.low(&value, width)
        }
    }

    /// Two operands of which one is constant over the range, that one second.
    fn beside_constant(
        &mut self,
        graph: &Graph,
        found: &Found,
        a: Id,
        b: Id,
        bits: u32,
        depth: u32,
    ) -> Option<(Linear, u64)> {
        let a = self.value(graph, found, a, bits, depth)?;
        let b = self.value(graph, found, b, bits, depth)?;
        let constant = |value: &Linear| {
            if !value.is_constant() {
                return None;
            }
            value.constant.divide(Wide::power_of_two(bits))?.1.to_u64()
        };
        if let Some(b) = constant(&b) {
            return Some((a, b));
        }
        Some((b, constant(&a)?))
    }

    /// The bits of one run of ones.
    fn masked(&mut self, value: &Linear, chosen: u64) -> Option<Linear> {
        if chosen == 0 {
            return Some(Linear::default());
        }
        let below = chosen.trailing_zeros();
        let run = (chosen >> below).trailing_ones();
        if (chosen >> below) & !mask(run) != 0 {
            return None;
        }
        let whole = self.low(value, below + run)?;
        whole.minus(&self.low(value, below)?)
    }

    /// One where `value`, which is never negative, is not zero, and zero where it is.
    fn differs(&mut self, value: &Linear) -> Option<Linear> {
        let (least, most) = self.bounds(value)?;
        if least.is_negative() {
            return None;
        }
        self.floor(&value.plus(&Linear::constant(most))?, most.add(Wide::ONE)?)
    }

    /// `then` where `condition` is one, `els` where it is zero.
    fn chosen(condition: &Linear, then: &Linear, els: &Linear) -> Option<Linear> {
        let more = then.minus(els)?;
        if !more.is_constant() {
            return None;
        }
        els.plus(&condition.scaled(more.constant)?)
    }

    /// Whether the comparison holds over the whole range, or fails over all of it.
    fn decided(
        &mut self,
        graph: &Graph,
        found: &Found,
        cond: Cond,
        width: u32,
        [a, b]: [Id; 2],
        depth: u32,
    ) -> Option<bool> {
        let difference = match cond {
            Cond::Eq | Cond::Ne | Cond::Cs | Cond::Cc | Cond::Hi | Cond::Ls => {
                let a = self.exact(graph, found, a, depth)?;
                a.minus(&self.exact(graph, found, b, depth)?)?
            }
            Cond::Lt | Cond::Ge | Cond::Gt | Cond::Le => {
                let a = self.exact_signed(graph, found, a, width, depth)?;
                a.minus(&self.exact_signed(graph, found, b, width, depth)?)?
            }
            Cond::Mi | Cond::Pl => {
                let a = self.value(graph, found, a, width, depth)?;
                let difference = a.minus(&self.value(graph, found, b, width, depth)?)?;
                self.low_signed(&difference, width)?
            }
            Cond::Vs | Cond::Vc => return None,
        };
        let (least, most) = self.bounds(&difference)?;
        let zero = Wide::ZERO;
        let below = if most < zero {
            Some(true)
        } else if least >= zero {
            Some(false)
        } else {
            None
        };
        let above = if least > zero {
            Some(true)
        } else if most <= zero {
            Some(false)
        } else {
            None
        };
        match cond {
            Cond::Cc | Cond::Lt | Cond::Mi => below,
            Cond::Cs | Cond::Ge | Cond::Pl => below.map(|below| !below),
            Cond::Hi | Cond::Gt => above,
            Cond::Ls | Cond::Le => above.map(|above| !above),
            Cond::Eq | Cond::Ne => {
                let equal = if least.is_zero() && most.is_zero() {
                    true
                } else if most < zero || least > zero {
                    false
                } else {
                    return None;
                };
                Some(equal == (cond == Cond::Eq))
            }
            Cond::Vs | Cond::Vc => None,
        }
    }
}

/// The quotients and remainders found so far, by the value they are.
pub(super) type Found = FxHashMap<Id, Division>;
