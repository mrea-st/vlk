use std::collections::BTreeMap;

use vlk_arch::arch::RegisterIndex;

use super::VALUE_BASE;

/// Something for each 64 registers in turn, by the first of them. The registers of the
/// machine, the temporaries and the variables are dense; what is numbered from
/// [`VALUE_BASE`] need not be.
#[derive(Default)]
pub struct ByWord<T> {
    dense: Vec<T>,
    others: BTreeMap<RegisterIndex, T>,
}

impl<T: Clone + Default> ByWord<T> {
    /// What is held for the 64 registers `register` is one of.
    #[inline]
    pub fn get(&self, register: RegisterIndex) -> Option<&T> {
        if register < VALUE_BASE {
            self.dense.get((register / 64) as usize)
        } else {
            self.others.get(&(register / 64 * 64))
        }
    }

    #[inline]
    pub fn get_mut(&mut self, register: RegisterIndex) -> &mut T {
        if register >= VALUE_BASE {
            return self.others.entry(register / 64 * 64).or_default();
        }
        let word = (register / 64) as usize;
        if word >= self.dense.len() {
            self.dense.resize(word + 1, T::default());
        }
        &mut self.dense[word]
    }

    pub fn iter(&self) -> impl Iterator<Item = (RegisterIndex, &T)> {
        let others = self.others.iter().map(|(first, held)| (*first, held));
        (0..).step_by(64).zip(&self.dense).chain(others)
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (RegisterIndex, &mut T)> {
        let others = self.others.iter_mut().map(|(first, held)| (*first, held));
        (0..).step_by(64).zip(&mut self.dense).chain(others)
    }
}

/// A set of registers.
#[derive(Default)]
pub struct RegisterSet(ByWord<u64>);

impl RegisterSet {
    #[inline]
    pub fn insert(&mut self, register: RegisterIndex) {
        *self.0.get_mut(register) |= 1 << (register % 64);
    }

    #[inline]
    pub fn contains(&self, register: RegisterIndex) -> bool {
        let word = self.0.get(register);
        word.is_some_and(|word| word & 1 << (register % 64) != 0)
    }

    pub fn clear(&mut self) {
        self.0.dense.fill(0);
        self.0.others.clear();
    }

    /// Those in the set, ascending.
    pub fn iter(&self) -> impl Iterator<Item = RegisterIndex> {
        self.0
            .iter()
            .flat_map(|(first, word)| bits(*word).map(move |bit| first + bit))
    }
}

/// The positions of the bits set in `word`, ascending.
#[inline]
pub fn bits(mut word: u64) -> impl Iterator<Item = u32> {
    std::iter::from_fn(move || {
        (word != 0).then(|| {
            let bit = word.trailing_zeros();
            word &= word - 1;
            bit
        })
    })
}
