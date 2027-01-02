//! The shortest expression that the search finds for a polynomial of bitwise functions.

use std::cmp::Reverse;

use vlk_ir::ir::{BinOp, Expr};

use super::bitwise::{self, INPUTS, ONES, Table, VALUES, expression};
use super::expr_size;
use super::polynomial::{Factors, Polynomial};

/// How large the functions are that a sum of three is tried with.
const PLAIN: usize = 3;

/// The sum of bitwise functions with their coefficients, and of a constant.
#[derive(Clone)]
struct Sum {
    terms: Vec<(u64, Table)>,
    constant: u64,
    size: usize,
}

/// Arithmetic modulo a power of two, and what stands for the values.
pub(super) struct Search<'a> {
    pub(super) mask: u64,
    pub(super) values: &'a [Expr],
    /// Longer expressions than this are of no use.
    pub(super) limit: usize,
    /// Factors written as shifts, a bit for each amount.
    pub(super) shifts: u64,
}

impl Search<'_> {
    pub(super) fn shortest(&self, sum: &Polynomial) -> Expr {
        // The factor of the most products is taken out of them, until none is left.
        let (mut rest, mut products) = (sum.clone(), Vec::new());
        while let Some(common) = common_factor(&rest) {
            let mut inside = Polynomial::default();
            rest.0.retain(|factors, coefficient| {
                let without = without(*factors, common).filter(|_| factors[1] != 0);
                if let Some(factors) = without {
                    inside.add(factors, *coefficient);
                }
                without.is_none()
            });
            let mut other = self.shortest(&inside);
            // The factor alone may belong to the sum that it multiplies.
            let alone = [common, 0, 0, 0];
            if let Some(coefficient) = rest.0.get(&alone) {
                inside.add([0; 4], *coefficient);
                inside.cut(self.mask);
                let whole = self.shortest(&inside);
                if expr_size(&whole) <= expr_size(&other) + 2 {
                    other = whole;
                    rest.0.remove(&alone);
                }
            }
            let factor = expression(conjunction(common), self.values);
            products.push(match negated(&other) {
                Some(other) => (BinOp::Sub, Expr::bin(BinOp::Mul, factor, other.clone())),
                None => (BinOp::Add, Expr::bin(BinOp::Mul, factor, other)),
            });
        }
        let rest = self.linear(&rest);
        products.push(match negated(&rest) {
            Some(rest) => (BinOp::Sub, rest.clone()),
            None => (BinOp::Add, rest),
        });
        // A sum starts with what is added.
        products.sort_by_key(|(op, _)| *op == BinOp::Sub);
        products
            .into_iter()
            .fold(Expr::number(0), |sum, (op, term)| Expr::bin(op, sum, term))
    }

    fn linear(&self, sum: &Polynomial) -> Expr {
        let parts = independent(sum);
        let constant = sum.number();
        // The constant stands alone or completes one of the parts.
        let mut best: Option<Sum> = None;
        for holder in 0..=parts.len() {
            let mut whole = Sum {
                terms: Vec::new(),
                constant: 0,
                size: 0,
            };
            for (at, part) in parts.iter().enumerate() {
                let found = self.part(part, if at == holder { constant } else { 0 });
                whole.terms.extend(found.terms);
                whole.constant = whole.constant.wrapping_add(found.constant) & self.mask;
            }
            if holder == parts.len() {
                whole.constant = whole.constant.wrapping_add(constant) & self.mask;
            }
            whole.size = self.size(whole.terms.iter().copied(), whole.constant, function_size);
            if best.as_ref().is_none_or(|best| whole.size < best.size) {
                best = Some(whole);
            }
        }
        let best = self.build(&best.expect("a sum has an expression"));
        // What divides every coefficient may stand before the sum.
        let common = sum
            .0
            .iter()
            .filter(|(factors, _)| factors[0] != 0)
            .fold(0, |common, (_, coefficient)| {
                gcd(common, self.signed(*coefficient).unsigned_abs())
            });
        if common < 2 {
            return best;
        }
        let divided = |constant: i64| {
            let mut divided = Polynomial::constant(constant as u64);
            for (factors, coefficient) in sum.0.iter().filter(|(factors, _)| factors[0] != 0) {
                let coefficient = self.signed(*coefficient) as i128 / i128::from(common);
                divided.add(*factors, coefficient as u64);
            }
            divided.cut(self.mask);
            divided
        };
        let scaled = |constant: i64, rest: u64| {
            let inside = self.linear(&divided(constant));
            let product = self.times(inside, common);
            self.plus(product, rest)
        };
        let best = shorter(best, scaled(0, constant));
        match i64::try_from(common) {
            Ok(common) if constant != 0 && self.signed(constant) % common == 0 => {
                shorter(best, scaled(self.signed(constant) / common, 0))
            }
            _ => best,
        }
    }

    /// The fewest and smallest functions found for a sum whose values belong together.
    fn part(&self, part: &Polynomial, constant: u64) -> Sum {
        let sums = part.sums();
        let used = part.0.keys().fold(0, |used, factors| used | factors[0]);
        let places: Vec<usize> = (0..VALUES).filter(|at| used >> at & 1 != 0).collect();
        let conjunctions: Vec<(u64, Table)> = part
            .0
            .iter()
            .map(|(factors, coefficient)| (*coefficient, conjunction(factors[0])))
            .collect();
        // The values themselves, with their coefficients.
        let alone: Vec<(u64, Table)> = places
            .iter()
            .filter_map(|&at| Some((*part.0.get(&[1 << at, 0, 0, 0])?, INPUTS[at])))
            .collect();
        if places.len() > 3 {
            let mut trial = Trial::new(self, function_size);
            trial.take(&conjunctions, None, constant);
            trial.follow(&sums, constant, &[]);
            trial.follow(&trial.rest(&sums, &alone), constant, &alone);
            return trial.best;
        }
        // All functions of up to three values are known, so work on them alone.
        let sums: [u64; 8] = std::array::from_fn(|at| sums[spread(at, &places)]);
        let narrow = |terms: &[(u64, Table)]| -> Vec<(u64, Table)> {
            let narrow = |table| bitwise::moved(table, &places) & 0xff;
            terms
                .iter()
                .map(|(by, table)| (*by, narrow(*table)))
                .collect()
        };
        let mut trial = Trial::new(self, |table| bitwise::size(table as u8));
        trial.take(&narrow(&conjunctions), None, constant);
        trial.search(&sums, constant, &narrow(&alone), places.len() as u32);
        let mut best = trial.best;
        for (_, table) in &mut best.terms {
            *table = (0..64).fold(0, |wide, assignment| {
                let from = gathered(assignment, &places);
                wide | (*table >> from & 1) << assignment
            });
        }
        best
    }

    fn build(&self, sum: &Sum) -> Expr {
        // Terms with the same factor share it.
        let mut groups: Vec<(u64, Vec<(bool, Table)>)> = Vec::new();
        for (coefficient, table) in &sum.terms {
            let coefficient = self.signed(*coefficient);
            let (factor, term) = (coefficient.unsigned_abs(), (coefficient < 0, *table));
            match groups.iter_mut().find(|(other, _)| *other == factor) {
                Some((_, terms)) if factor != 1 => terms.push(term),
                _ => groups.push((factor, vec![term])),
            }
        }
        let mut products: Vec<(bool, Expr)> = groups
            .into_iter()
            .map(|(factor, terms)| {
                let negative = terms.iter().all(|(negative, _)| *negative);
                let inside = match terms.as_slice() {
                    [(_, table)] => expression(*table, self.values),
                    terms => self.build(&Sum {
                        terms: terms
                            .iter()
                            .map(|(taken, table)| match taken ^ negative {
                                true => (self.mask, *table),
                                false => (1, *table),
                            })
                            .collect(),
                        constant: 0,
                        size: 0,
                    }),
                };
                (negative, self.times(inside, factor))
            })
            .collect();
        // A sum starts with what is added.
        products.sort_by_key(|(negative, _)| *negative);
        let mut constant = sum.constant;
        let mut result = Expr::number(0);
        if products.first().is_none_or(|(negative, _)| *negative) {
            result = Expr::number(self.signed(std::mem::take(&mut constant)) as u64);
        }
        for (negative, term) in products {
            let op = if negative { BinOp::Sub } else { BinOp::Add };
            result = Expr::bin(op, result, term);
        }
        self.plus(result, constant)
    }

    /// How many nodes the expression of a sum has.
    fn size(
        &self,
        terms: impl IntoIterator<Item = (u64, Table)>,
        constant: u64,
        function: impl Fn(Table) -> usize,
    ) -> usize {
        let held = usize::from(constant != 0);
        let (mut size, mut joined, mut negative) = (held, held, constant == 0);
        for (coefficient, table) in terms {
            let coefficient = self.signed(coefficient);
            let scaled = coefficient.unsigned_abs() != 1;
            size += function(table) + if scaled { 2 } else { 0 };
            joined += 1;
            negative &= coefficient < 0;
        }
        let first = if negative && joined != 0 { 2 } else { 0 };
        size + 2 * joined.saturating_sub(1) + first
    }

    fn times(&self, expr: Expr, factor: u64) -> Expr {
        // A shift stays one.
        if factor != 1 && factor.is_power_of_two() && self.shifts & factor != 0 {
            return Expr::bin(BinOp::Shl, expr, Expr::number(factor.ilog2().into()));
        }
        Expr::bin(BinOp::Mul, expr, Expr::number(factor))
    }

    fn plus(&self, expr: Expr, constant: u64) -> Expr {
        let constant = self.signed(constant);
        if constant < 0 {
            return Expr::bin(BinOp::Sub, expr, Expr::number(constant.unsigned_abs()));
        }
        Expr::bin(BinOp::Add, expr, Expr::number(constant as u64))
    }

    fn signed(&self, value: u64) -> i64 {
        vlk_ir::ir::semantics::sign_extend(value, self.mask.count_ones())
    }
}

/// Looks for sums of few functions that have given sums for each choice of the values.
struct Trial<'a, F> {
    search: &'a Search<'a>,
    /// The size of the shortest expression of a function.
    size: F,
    best: Sum,
}

impl<'a, F: Fn(Table) -> usize> Trial<'a, F> {
    fn new(search: &'a Search<'a>, size: F) -> Self {
        let best = Sum {
            terms: Vec::new(),
            constant: 0,
            size: usize::MAX,
        };
        Trial { search, size, best }
    }

    fn bound(&self) -> usize {
        self.best.size.min(self.search.limit)
    }

    /// Keeps the sum of `taken`, `last` and the constant where it is the shortest so far.
    fn take(&mut self, taken: &[(u64, Table)], last: Option<(u64, Table)>, constant: u64) {
        let terms = taken.iter().copied().chain(last);
        let size = self.search.size(terms.clone(), constant, &self.size);
        if size < self.best.size {
            self.best = Sum {
                terms: terms.collect(),
                constant,
                size,
            };
        }
    }

    /// Tries all functions of up to three values in sums of two, and plain ones in sums of
    /// three.
    fn search(&mut self, sums: &[u64; 8], constant: u64, alone: &[(u64, Table)], values: u32) {
        let functions: Vec<(usize, Table)> = (1..255)
            .filter(|table| bitwise::used(table * 0x0101_0101_0101_0101) < 1 << values)
            .map(|table| ((self.size)(table), table))
            .collect();
        for (sums, constant) in self.shifts(sums, constant) {
            self.pair(&sums, constant, &[], &functions);
        }
        for (sums, constant) in self.shifts(&self.rest(sums, alone), constant) {
            self.pair(&sums, constant, alone, &functions);
        }
        for (sums, constant) in self.shifts(sums, constant) {
            for coefficient in distinct(&sums) {
                for &(size, table) in &functions {
                    // Three functions with what joins them are no shorter than this.
                    if coefficient != 0 && size <= PLAIN && size + 6 < self.bound() {
                        let term = (coefficient, table);
                        self.pair(&self.rest(&sums, &[term]), constant, &[term], &functions);
                    }
                }
            }
        }
    }

    /// Tries one and two of `functions` for what is left of a sum beside `taken`.
    fn pair<const N: usize>(
        &mut self,
        sums: &[u64; N],
        constant: u64,
        taken: &[(u64, Table)],
        functions: &[(usize, Table)],
    ) {
        if self.one(sums, constant, taken) {
            return;
        }
        let held = distinct(sums);
        if held.len() > 4 {
            return;
        }
        let mask = self.search.mask;
        let mut coefficients: Vec<u64> = held
            .iter()
            .flat_map(|a| held.iter().map(move |b| a.wrapping_sub(*b) & mask))
            .filter(|coefficient| *coefficient != 0)
            .collect();
        coefficients.sort_unstable();
        coefficients.dedup();
        let around = self
            .search
            .size(taken.iter().copied(), constant, &self.size);
        for coefficient in coefficients {
            for &(size, table) in functions {
                if around + size + 2 < self.bound() {
                    let term = (coefficient, table);
                    let left = self.rest(sums, &[term]);
                    if let Some(last) = single(&left) {
                        self.take(&[taken, &[term]].concat(), last, constant);
                    }
                }
            }
        }
    }

    /// Takes `taken` with the one function that is left of a sum, and gives whether nothing is
    /// left.
    fn one<const N: usize>(
        &mut self,
        sums: &[u64; N],
        constant: u64,
        taken: &[(u64, Table)],
    ) -> bool {
        let Some(last) = single(sums) else {
            return false;
        };
        self.take(taken, last, constant);
        last.is_none()
    }

    /// Tries the one or two functions that follow from the values of a sum.
    fn follow<const N: usize>(&mut self, sums: &[u64; N], constant: u64, taken: &[(u64, Table)]) {
        for (sums, constant) in self.shifts(sums, constant) {
            if self.one(&sums, constant, taken) {
                continue;
            }
            let held = distinct(&sums);
            if held.len() > 4 {
                continue;
            }
            for &a in held.iter().filter(|a| **a != 0) {
                for &b in held.iter().filter(|b| **b > a) {
                    let both = a.wrapping_add(b) & self.search.mask;
                    if held.iter().all(|sum| [0, a, b, both].contains(sum)) {
                        let first = (a, table(&sums, |sum| sum == a || sum == both && both != 0));
                        let second = (b, table(&sums, |sum| sum == b || sum == both && both != 0));
                        self.take(&[taken, &[first]].concat(), Some(second), constant);
                    }
                }
            }
        }
    }

    /// The sums with each number added that a part of them may be without: a function that is
    /// one everywhere is a constant.
    fn shifts<const N: usize>(&self, sums: &[u64; N], constant: u64) -> Vec<([u64; N], u64)> {
        let mask = self.search.mask;
        let mut shifts = distinct(sums);
        shifts.push(constant);
        shifts.sort_unstable();
        shifts.dedup();
        shifts
            .into_iter()
            .map(|shift| {
                (
                    sums.map(|sum| sum.wrapping_sub(shift) & mask),
                    constant.wrapping_sub(shift) & mask,
                )
            })
            .collect()
    }

    /// What is left of the sums beside `terms`.
    fn rest<const N: usize>(&self, sums: &[u64; N], terms: &[(u64, Table)]) -> [u64; N] {
        terms.iter().fold(*sums, |sums, (coefficient, table)| {
            std::array::from_fn(|at| {
                sums[at].wrapping_sub(coefficient * (table >> at & 1)) & self.search.mask
            })
        })
    }
}

/// The function with its coefficient that the sums are, or none where they are zero.
#[expect(clippy::option_option, reason = "no function is an answer too")]
fn single<const N: usize>(sums: &[u64; N]) -> Option<Option<(u64, Table)>> {
    let Some(first) = sums.iter().find(|sum| **sum != 0) else {
        return Some(None);
    };
    sums.iter()
        .all(|sum| *sum == 0 || sum == first)
        .then(|| Some((*first, table(sums, |sum| sum != 0))))
}

pub(super) fn shorter(a: Expr, b: Expr) -> Expr {
    if expr_size(&b) < expr_size(&a) { b } else { a }
}

/// The function that is one where all of the values of `factor` are.
pub(super) fn conjunction(factor: u8) -> Table {
    (0..VALUES)
        .filter(|index| factor >> index & 1 != 0)
        .fold(ONES, |table, index| table & INPUTS[index])
}

/// The factor of the most products of a sum, if it has products.
fn common_factor(sum: &Polynomial) -> Option<u8> {
    let mut count = [0; 1 << VALUES];
    for factors in sum.0.keys().filter(|factors| factors[1] != 0) {
        for (at, factor) in factors.iter().enumerate() {
            if *factor != 0 && !factors[..at].contains(factor) {
                count[usize::from(*factor)] += 1;
            }
        }
    }
    let first = |factor: &usize| (count[*factor], Reverse((factor.count_ones(), *factor)));
    let most = (1..count.len()).max_by_key(first)?;
    (count[most] != 0).then_some(most as u8)
}

/// What `expr` is the negative of.
fn negated(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(**lhs, Expr::Const(0, _)) => Some(rhs),
        _ => None,
    }
}

fn without(mut factors: Factors, factor: u8) -> Option<Factors> {
    let at = factors.iter().position(|held| *held == factor)?;
    factors.copy_within(at + 1.., at);
    factors[3] = 0;
    Some(factors)
}

/// The parts of a linear sum that have no value in common, without its constant.
fn independent(sum: &Polynomial) -> Vec<Polynomial> {
    let mut parts: Vec<(u8, Polynomial)> = Vec::new();
    for (factors, coefficient) in sum.0.iter().filter(|(factors, _)| factors[0] != 0) {
        let mut whole = (factors[0], Polynomial::default());
        whole.1.add(*factors, *coefficient);
        for (used, part) in parts.extract_if(.., |(used, _)| *used & factors[0] != 0) {
            whole.0 |= used;
            whole.1.add_scaled(&part, 1);
        }
        parts.push(whole);
    }
    parts.into_iter().map(|(_, part)| part).collect()
}

fn table<const N: usize>(sums: &[u64; N], holds: impl Fn(u64) -> bool) -> Table {
    (0..N)
        .filter(|at| holds(sums[*at]))
        .fold(0, |table, at| table | 1 << at)
}

fn distinct<const N: usize>(sums: &[u64; N]) -> Vec<u64> {
    let mut held = sums.to_vec();
    held.sort_unstable();
    held.dedup();
    held
}

/// The bits of `assignment` at `places`, next to each other.
fn gathered(assignment: usize, places: &[usize]) -> usize {
    places.iter().enumerate().fold(0, |bits, (to, place)| {
        bits | (assignment >> place & 1) << to
    })
}

/// The assignment that gives the values at `places` the low bits of `bits`.
fn spread(bits: usize, places: &[usize]) -> usize {
    places
        .iter()
        .enumerate()
        .fold(0, |assignment, (from, place)| {
            assignment | (bits >> from & 1) << place
        })
}

fn function_size(table: Table) -> usize {
    let places: Vec<usize> = (0..VALUES)
        .filter(|index| bitwise::used(table) >> index & 1 != 0)
        .collect();
    if places.len() <= 3 {
        return bitwise::size(bitwise::moved(table, &places) as u8);
    }
    let values: [Expr; VALUES] = std::array::from_fn(|index| Expr::reg(index as u32, 64));
    expr_size(&expression(table, &values))
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}
