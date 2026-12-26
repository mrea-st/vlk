use std::collections::BTreeMap;

use vlk_arch::arch::RegisterIndex;

use vlk_types::types::Registers;

use super::VALUE_BASE;

/// Something for each 64 registers in turn, by the first of them. The registers of the
/// machine, the temporaries and the variables are dense; what is numbered from
/// [`VALUE_BASE`] need not be.
#[derive(Debug, Default, PartialEq)]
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
}

/// A set of registers.
#[derive(Default)]
pub struct RegisterSet(ByWord<u64>);

impl RegisterSet {
    #[inline]
    pub fn insert(&mut self, register: RegisterIndex) {
        *self.0.get_mut(register) |= 1 << (register % 64);
    }

    /// Inserts those of the 64 registers `first` is one of that `among` has a bit for.
    pub fn insert_word(&mut self, first: RegisterIndex, among: u64) {
        *self.0.get_mut(first) |= among;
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

    /// Which of each 64 registers in turn are in the set, by the first of them, where some
    /// are.
    pub fn words(&self) -> impl Iterator<Item = (RegisterIndex, u64)> {
        let words = self.0.iter().map(|(first, word)| (first, *word));
        words.filter(|(_, word)| *word != 0)
    }

    /// Those in the set, ascending.
    pub fn iter(&self) -> impl Iterator<Item = RegisterIndex> {
        self.words()
            .flat_map(|(first, word)| bits(word).map(move |bit| first + bit))
    }
}

/// Registers by their position among them, which the bits of those below give.
#[derive(Debug, PartialEq)]
pub struct Numbered {
    /// Which of 64 registers are among them, and how many lower ones are.
    words: ByWord<(u64, usize)>,
    count: usize,
}

impl From<RegisterSet> for Numbered {
    fn from(set: RegisterSet) -> Self {
        let mut words = ByWord::default();
        let mut count = 0;
        for (first, word) in set.words() {
            *words.get_mut(first) = (word, count);
            count += word.count_ones() as usize;
        }
        Self { words, count }
    }
}

impl Numbered {
    /// How many there are.
    pub fn count(&self) -> usize {
        self.count
    }

    #[inline]
    pub fn position(&self, register: RegisterIndex) -> Option<usize> {
        let (word, before) = *self.words.get(register)?;
        let bit = 1 << (register % 64);
        (word & bit != 0).then(|| before + (word & (bit - 1)).count_ones() as usize)
    }

    /// The positions of those that are in `registers` too.
    pub fn among(&self, registers: Registers) -> impl Iterator<Item = usize> {
        let words = (0..).step_by(64).zip(registers.words());
        words.flat_map(|(first, among)| {
            let (word, before) = self.words.get(first).copied().unwrap_or_default();
            bits(word & among)
                .map(move |bit| before + (word & ((1 << bit) - 1)).count_ones() as usize)
        })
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
