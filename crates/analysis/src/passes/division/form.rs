//! A value as an exact function of a dividend `u` over a range of it: a sum of `u`, a
//! constant and quotients rounded down, each with a factor.

use rustc_hash::FxHashMap;

use vlk_ir::ir::semantics::{mask, sign_extend};
use vlk_ir::ir::{BinOp, Cond};

use super::Division;
use super::value::{Graph, Id, Node};
use super::wide::Wide;

/// No quotient takes more steps from its dividend; deeper values are not followed.
const DEPTH: u32 = 64;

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

struct Floor {
    of: Linear,
    by: Wide,
}

/// The values of a graph as functions of one of them, over a range of its values.
pub(super) struct Forms {
    dividend: Id,
    pub first: Wide,
    pub last: Wide,
    floors: Vec<Floor>,
    numbers: FxHashMap<(Linear, Wide), usize>,
    known: FxHashMap<(Id, u32), Option<Linear>>,
}

impl Forms {
    pub fn new(dividend: Id, first: Wide, last: Wide) -> Self {
        Self {
            dividend,
            first,
            last,
            floors: Vec::new(),
            numbers: FxHashMap::default(),
            known: FxHashMap::default(),
        }
    }

    pub fn single(&self, linear: &Linear) -> Option<Single> {
        let minus_one = Wide::ONE.negate()?;
        // A quotient that is not multiplied takes the rest in: a later one is computed
        // from earlier ones, so what they have in common cancels.
        if let Some(at) = linear
            .floors
            .iter()
            .rposition(|(_, times)| *times == Wide::ONE || *times == minus_one)
        {
            let mut rest = linear.clone();
            let (floor, times) = rest.floors.remove(at);
            let Floor { of, by } = &self.floors[floor];
            let of = if times == Wide::ONE {
                of.clone()
            } else {
                of.scaled(minus_one)?
                    .plus(&Linear::constant(by.subtract(Wide::ONE)?))?
            };
            return self.divided(&of.plus(&rest.scaled(*by)?)?, *by);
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
                let Floor { of, by } = &self.floors[*floor];
                let inner = self.divided(of, *by)?;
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
        None
    }

    /// The least and the greatest value over the range, or bounds of them.
    fn bounds(&self, linear: &Linear) -> Option<(Wide, Wide)> {
        let single = self.single(linear)?;
        if single.times.is_zero() || single.times == Wide::ONE {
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
        let key = (of.clone(), by);
        let next = self.floors.len();
        let number = *self.numbers.entry(key).or_insert(next);
        if number == next {
            self.floors.push(Floor { of: of.clone(), by });
        }
        Some(Linear {
            floors: vec![(number, Wide::ONE)],
            ..Linear::default()
        })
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
        let bits = graph.bits(id).max(1);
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
        let quotient = self.truncated(&dividend, division.divisor)?;
        if division.remainder {
            dividend.minus(&quotient.scaled(Wide::from(division.divisor))?)
        } else {
            Some(quotient)
        }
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
        // The dividend may be the low part of another value, which other parts are cut from.
        let (whole, width) = match graph.node(self.dividend) {
            Node::Low(whole, width) => (whole, width),
            _ => (self.dividend, 0),
        };
        if id == self.dividend || id == whole && bits <= width {
            return Some(Linear {
                unit: Wide::ONE,
                ..Linear::default()
            });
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
        if let Some(known) = self.known.get(&(id, bits)) {
            return known.clone();
        }
        let mut value = None;
        if let Some(division) = found.get(&id)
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
        self.known.insert((id, bits), value.clone());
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
            } => {
                let chosen = if self.decided(graph, found, cond, width, [a, b], depth)? {
                    then
                } else {
                    els
                };
                self.value(graph, found, chosen, bits, depth)
            }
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
                let factor = Wide::power_of_two((known? & 63) as u32);
                self.value(graph, found, a, bits, depth)?.scaled(factor)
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
                let by = Wide::power_of_two((known? & 63) as u32);
                let value = self.exact(graph, found, a, depth)?;
                self.floor(&value, by)
            }
            BinOp::Sar => {
                let by = Wide::power_of_two((known? & 63) as u32);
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
                let (value, chosen) = self.beside_constant(graph, found, a, b, bits, depth)?;
                self.masked(&value, chosen & mask(bits))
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
            BinOp::Or => None,
        }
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
