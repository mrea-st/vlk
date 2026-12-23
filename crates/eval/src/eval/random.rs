//! The random number generator of the C library.

use vlk_base::target::Format;

/// What the generator of Apple's library takes for a state of zero.
pub(super) const NONZERO: u64 = 123_459_876;
pub(super) const MULTIPLIER: u64 = 16807;
pub(super) const MODULUS: u64 = 0x7fff_ffff;

#[derive(Clone)]
pub(super) enum Random {
    /// glibc's default one.
    Additive { words: [u32; 31], position: usize },
    /// The one of Apple's library: each number is the next state.
    Multiplicative(u32),
}

impl Random {
    /// The generator of a program that has not called `srand`.
    pub(super) fn of(format: Format) -> Self {
        Self::seeded(format, 1)
    }

    pub(super) fn seeded(format: Format, seed: u32) -> Self {
        if format == Format::MachO {
            return Self::Multiplicative(seed);
        }
        let seed = if seed == 0 { 1 } else { seed };
        let mut words = [0; 31];
        words[0] = seed;
        let mut value = i64::from(seed as i32);
        for word in &mut words[1..] {
            value = 16807 * (value % 127773) - 2836 * (value / 127773);
            if value < 0 {
                value += 2147483647;
            }
            *word = value as u32;
        }
        let mut random = Self::Additive { words, position: 0 };
        for _ in 0..310 {
            random.next();
        }
        random
    }

    pub(super) fn next(&mut self) -> u32 {
        match self {
            Self::Additive { words, position } => {
                let front = (*position + 3) % 31;
                let value = words[front].wrapping_add(words[*position]);
                words[front] = value;
                *position = (*position + 1) % 31;
                value >> 1
            }
            Self::Multiplicative(state) => {
                let value = match *state {
                    0 => NONZERO,
                    state => state.into(),
                };
                *state = (value * MULTIPLIER % MODULUS) as u32;
                *state
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_system_has_the_sequence_of_its_library() {
        let first = |mut random: Random| [random.next(), random.next(), random.next()];
        assert_eq!(
            first(Random::of(Format::MachO)),
            [16807, 282_475_249, 1_622_650_073]
        );
        assert_eq!(
            first(Random::of(Format::Elf)),
            [1_804_289_383, 846_930_886, 1_681_692_777]
        );
        let mut zero = Random::seeded(Format::MachO, 0);
        assert_eq!(u64::from(zero.next()), NONZERO * MULTIPLIER % MODULUS);
    }
}
