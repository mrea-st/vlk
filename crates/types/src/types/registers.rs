use vlk_arch::arch::RegisterIndex;

/// How many words a set of registers takes.
const WORDS: usize = 6;

/// A set of machine registers, one bit for each index below `Registers::LIMIT`.
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize,
)]
pub struct Registers([u64; WORDS]);

impl Registers {
    pub const LIMIT: RegisterIndex = 64 * WORDS as RegisterIndex;

    #[inline]
    #[must_use]
    pub const fn from_low(bits: u128) -> Self {
        Self([bits as u64, (bits >> 64) as u64, 0, 0, 0, 0])
    }

    /// The set of `registers`, each below `Registers::LIMIT`.
    #[must_use]
    pub const fn of(registers: &[RegisterIndex]) -> Self {
        let mut set = Self([0; WORDS]);
        let mut at = 0;
        while at < registers.len() {
            set.0[(registers[at] / 64) as usize] |= 1 << (registers[at] % 64);
            at += 1;
        }
        set
    }

    /// The set as words, the lowest register in the lowest bit of the first.
    #[inline]
    #[must_use]
    pub fn words(self) -> [u64; WORDS] {
        self.0
    }

    #[inline]
    #[must_use]
    pub fn is_empty(self) -> bool {
        self.0.iter().all(|&word| word == 0)
    }

    #[inline]
    pub fn remove(&mut self, index: RegisterIndex) {
        if index < Self::LIMIT {
            self.0[(index / 64) as usize] &= !(1 << (index % 64));
        }
    }

    #[inline]
    pub fn insert(&mut self, index: RegisterIndex) {
        if index < Self::LIMIT {
            self.0[(index / 64) as usize] |= 1 << (index % 64);
        }
    }

    #[inline]
    #[must_use]
    pub fn contains(self, index: RegisterIndex) -> bool {
        index < Self::LIMIT && self.0[(index / 64) as usize] & 1 << (index % 64) != 0
    }

    #[inline]
    #[must_use]
    pub fn union(self, other: Self) -> Self {
        Self(std::array::from_fn(|word| self.0[word] | other.0[word]))
    }

    #[inline]
    #[must_use]
    pub fn intersection(self, other: Self) -> Self {
        Self(std::array::from_fn(|word| self.0[word] & other.0[word]))
    }

    #[inline]
    #[must_use]
    pub fn difference(self, other: Self) -> Self {
        Self(std::array::from_fn(|word| self.0[word] & !other.0[word]))
    }

    #[inline]
    pub fn iter(self) -> Iter {
        Iter {
            words: self.0,
            word: 0,
        }
    }
}

pub struct Iter {
    words: [u64; WORDS],
    word: usize,
}

impl Iterator for Iter {
    type Item = RegisterIndex;

    #[inline]
    fn next(&mut self) -> Option<RegisterIndex> {
        while let Some(bits) = self.words.get_mut(self.word) {
            if *bits != 0 {
                let index = bits.trailing_zeros();
                *bits &= *bits - 1;
                return Some(self.word as RegisterIndex * 64 + index);
            }
            self.word += 1;
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.words[self.word.min(WORDS)..]
            .iter()
            .map(|bits| bits.count_ones() as usize)
            .sum();
        (left, Some(left))
    }
}

impl ExactSizeIterator for Iter {}

impl IntoIterator for Registers {
    type Item = RegisterIndex;
    type IntoIter = Iter;

    #[inline]
    fn into_iter(self) -> Iter {
        self.iter()
    }
}

impl FromIterator<RegisterIndex> for Registers {
    #[inline]
    fn from_iter<I: IntoIterator<Item = RegisterIndex>>(iter: I) -> Self {
        let mut set = Registers::default();
        for index in iter {
            set.insert(index);
        }
        set
    }
}
