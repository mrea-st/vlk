use vlk_arch::arch::RegisterIndex;

/// A set of machine registers, one bit for each index below `Registers::LIMIT`.
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize,
)]
pub struct Registers([u128; 3]);

impl Registers {
    pub const LIMIT: RegisterIndex = 384;

    #[inline]
    #[must_use]
    pub const fn from_low(bits: u128) -> Self {
        Self([bits, 0, 0])
    }

    #[inline]
    #[must_use]
    pub fn is_empty(self) -> bool {
        self.0.iter().all(|&word| word == 0)
    }

    #[inline]
    pub fn remove(&mut self, index: RegisterIndex) {
        if index < Self::LIMIT {
            self.0[(index / 128) as usize] &= !(1 << (index % 128));
        }
    }

    #[inline]
    pub fn insert(&mut self, index: RegisterIndex) {
        if index < Self::LIMIT {
            self.0[(index / 128) as usize] |= 1 << (index % 128);
        }
    }

    #[inline]
    #[must_use]
    pub fn contains(self, index: RegisterIndex) -> bool {
        index < Self::LIMIT && self.0[(index / 128) as usize] & 1 << (index % 128) != 0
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
    words: [u128; 3],
    word: usize,
}

impl Iterator for Iter {
    type Item = RegisterIndex;

    #[inline]
    fn next(&mut self) -> Option<RegisterIndex> {
        while let Some(bits) = self.words.get_mut(self.word) {
            if *bits != 0 {
                let index = bits.trailing_zeros() as RegisterIndex;
                *bits &= *bits - 1;
                return Some(self.word as RegisterIndex * 128 + index);
            }
            self.word += 1;
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.words[self.word.min(3)..]
            .iter()
            .map(|bits| bits.count_ones() as usize)
            .sum();
        (left, Some(left))
    }
}

impl ExactSizeIterator for Iter {}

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
