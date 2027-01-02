//! Sums of products of conjunctions of values, in wrapping arithmetic.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use super::bitwise::{INPUTS, Table, VALUES};

/// How many terms a sum can have: all conjunctions of the values, and as many products.
const TERMS: usize = 128;

/// Up to four factors, the largest first and zeros after them. Each is the conjunction of
/// the values whose bits it has. Integer multiplication is not a conjunction, so a factor
/// can come more than once.
pub(super) type Factors = [u8; 4];

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Polynomial(pub(super) BTreeMap<Factors, u64>);

impl Polynomial {
    pub(super) fn constant(value: u64) -> Self {
        let mut result = Self::default();
        result.add([0; 4], value);
        result
    }

    pub(super) fn add(&mut self, factors: Factors, coefficient: u64) {
        match self.0.entry(factors) {
            Entry::Vacant(entry) => {
                if coefficient != 0 {
                    entry.insert(coefficient);
                }
            }
            Entry::Occupied(mut entry) => {
                let sum = entry.get().wrapping_add(coefficient);
                if sum == 0 {
                    entry.remove();
                } else {
                    entry.insert(sum);
                }
            }
        }
    }

    pub(super) fn add_scaled(&mut self, other: &Self, scale: u64) {
        for (factors, coefficient) in &other.0 {
            self.add(*factors, coefficient.wrapping_mul(scale));
        }
    }

    pub(super) fn scaled(&self, scale: u64) -> Self {
        let mut result = Self::default();
        result.add_scaled(self, scale);
        result
    }

    /// None where the product has too many factors or terms.
    pub(super) fn times(&self, other: &Self) -> Option<Self> {
        let mut result = Self::default();
        for (left, x) in &self.0 {
            for (right, y) in &other.0 {
                result.add(joined(*left, *right)?, x.wrapping_mul(*y));
            }
            if result.0.len() > TERMS {
                return None;
            }
        }
        Some(result)
    }

    /// A bitwise function as a sum of conjunctions, by Möbius inversion over the integers.
    /// A constant bit of one stands for a word of ones.
    pub(super) fn of(table: Table) -> Self {
        let mut coefficients: [u64; 1 << VALUES] = std::array::from_fn(|at| table >> at & 1);
        for index in 0..VALUES {
            for subset in 0..coefficients.len() {
                if subset >> index & 1 != 0 {
                    coefficients[subset] =
                        coefficients[subset].wrapping_sub(coefficients[subset ^ 1 << index]);
                }
            }
        }
        let mut result = Self::constant(coefficients[0].wrapping_neg());
        for (subset, coefficient) in coefficients.into_iter().enumerate().skip(1) {
            result.add([subset as u8, 0, 0, 0], coefficient);
        }
        result
    }

    /// The sum modulo a power of two.
    pub(super) fn cut(&mut self, mask: u64) {
        self.0.retain(|_, coefficient| {
            *coefficient &= mask;
            *coefficient != 0
        });
    }

    pub(super) fn number(&self) -> u64 {
        self.0.get(&[0; 4]).copied().unwrap_or(0)
    }

    /// Whether no term is a product.
    pub(super) fn linear(&self) -> bool {
        self.0.keys().all(|factors| factors[1] == 0)
    }

    /// The bitwise function that the sum is modulo a power of two, if it is one.
    pub(super) fn table(&self, mask: u64) -> Option<Table> {
        if !self.linear() {
            return None;
        }
        // A constant is its negation in every bit of a word of ones.
        let ones = self.number().wrapping_neg();
        let mut table = 0;
        for (at, sum) in self.sums().into_iter().enumerate() {
            match sum.wrapping_add(ones) & mask {
                0 => {}
                1 => table |= 1 << at,
                _ => return None,
            }
        }
        Some(table)
    }

    /// What the conjunctions add up to for each choice of the values with the bit.
    pub(super) fn sums(&self) -> [u64; 1 << VALUES] {
        let mut sums = [0; 1 << VALUES];
        for (factors, coefficient) in self.0.iter().skip_while(|(factors, _)| factors[0] == 0) {
            sums[usize::from(factors[0])] = *coefficient;
        }
        for index in 0..VALUES {
            for subset in 0..sums.len() {
                if INPUTS[index] >> subset & 1 != 0 {
                    sums[subset] = sums[subset].wrapping_add(sums[subset ^ 1 << index]);
                }
            }
        }
        sums
    }
}

fn joined(left: Factors, right: Factors) -> Option<Factors> {
    let mut all = [0; 8];
    all[..4].copy_from_slice(&left);
    all[4..].copy_from_slice(&right);
    all.sort_unstable_by(|a, b| b.cmp(a));
    (all[4] == 0).then(|| [all[0], all[1], all[2], all[3]])
}
