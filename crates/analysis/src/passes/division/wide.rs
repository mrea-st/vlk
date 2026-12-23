//! Signed integers of 256 bits, for products of a 64-bit dividend, its multiplier and
//! the power of two they are divided by. Every operation tells when it overflows.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Wide {
    high: i128,
    low: u128,
}

impl From<i128> for Wide {
    fn from(value: i128) -> Self {
        Self {
            high: value >> 127,
            low: value as u128,
        }
    }
}

impl From<u64> for Wide {
    fn from(value: u64) -> Self {
        Self::from(i128::from(value))
    }
}

impl Wide {
    pub const ZERO: Self = Self { high: 0, low: 0 };
    pub const ONE: Self = Self { high: 0, low: 1 };

    pub fn power_of_two(exponent: u32) -> Self {
        if exponent < 128 {
            Self {
                high: 0,
                low: 1 << exponent,
            }
        } else {
            Self {
                high: 1 << (exponent - 128),
                low: 0,
            }
        }
    }

    pub fn is_negative(self) -> bool {
        self.high < 0
    }

    pub fn is_zero(self) -> bool {
        self == Self::ZERO
    }

    pub fn add(self, other: Self) -> Option<Self> {
        let (low, carry) = self.low.overflowing_add(other.low);
        // The carry may bring a sum of the high halves back into range.
        let (high, first) = self.high.overflowing_add(other.high);
        let (high, second) = high.overflowing_add(i128::from(carry));
        (first == second).then_some(Self { high, low })
    }

    pub fn negate(self) -> Option<Self> {
        let (low, carry) = (!self.low).overflowing_add(1);
        let high = (!self.high).checked_add(i128::from(carry))?;
        Some(Self { high, low })
    }

    pub fn subtract(self, other: Self) -> Option<Self> {
        self.add(other.negate()?)
    }

    pub fn magnitude(self) -> Option<Self> {
        if self.is_negative() {
            self.negate()
        } else {
            Some(self)
        }
    }

    pub fn multiply(self, other: Self) -> Option<Self> {
        let limbs = |value: Self| {
            [
                value.low as u64,
                (value.low >> 64) as u64,
                value.high as u64,
                (value.high >> 64) as u64,
            ]
        };
        let (a, b) = (limbs(self.magnitude()?), limbs(other.magnitude()?));
        let mut product = [0u64; 4];
        for (i, a) in a.into_iter().enumerate() {
            let mut carry = 0u128;
            for (j, b) in b.into_iter().enumerate() {
                let term = u128::from(a) * u128::from(b) + carry;
                match product.get_mut(i + j) {
                    Some(limb) => {
                        let sum = term + u128::from(*limb);
                        *limb = sum as u64;
                        carry = sum >> 64;
                    }
                    None if term == 0 => {}
                    None => return None,
                }
            }
            if carry != 0 {
                return None;
            }
        }
        let join = |low: u64, high: u64| u128::from(low) | u128::from(high) << 64;
        let value = Self {
            high: i128::try_from(join(product[2], product[3])).ok()?,
            low: join(product[0], product[1]),
        };
        if self.is_negative() == other.is_negative() {
            Some(value)
        } else {
            value.negate()
        }
    }

    /// The quotient by a positive divisor, rounded down, and what it leaves.
    pub fn divide(self, by: Self) -> Option<(Self, Self)> {
        debug_assert!(by > Self::ZERO);
        if self.is_negative() {
            // -(n / d) rounded up is one more than the magnitude less one gives.
            let (quotient, _) = self.negate()?.subtract(Self::ONE)?.divide(by)?;
            let quotient = quotient.add(Self::ONE)?.negate()?;
            let left = self.subtract(quotient.multiply(by)?)?;
            return Some((quotient, left));
        }
        if self.high == 0 && by.high == 0 {
            let whole = |low| Self { high: 0, low };
            return Some((whole(self.low / by.low), whole(self.low % by.low)));
        }
        let mut quotient = Self::ZERO;
        let mut left = Self::ZERO;
        for bit in (0..255).rev() {
            left = left.add(left)?;
            if self.bit(bit) {
                left = left.add(Self::ONE)?;
            }
            if left >= by {
                left = left.subtract(by)?;
                quotient = quotient.add(Self::power_of_two(bit))?;
            }
        }
        Some((quotient, left))
    }

    fn bit(self, bit: u32) -> bool {
        if bit < 128 {
            self.low >> bit & 1 == 1
        } else {
            self.high >> (bit - 128) & 1 == 1
        }
    }

    pub fn floor(self, by: Self) -> Option<Self> {
        Some(self.divide(by)?.0)
    }

    pub fn is_multiple_of(self, by: Self) -> bool {
        self.divide(by).is_some_and(|(_, left)| left.is_zero())
    }

    pub fn to_i128(self) -> Option<i128> {
        let low = self.low as i128;
        (Self::from(low) == self).then_some(low)
    }

    pub fn to_u64(self) -> Option<u64> {
        (self.high == 0)
            .then(|| u64::try_from(self.low).ok())
            .flatten()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_agrees_with_128_bits() {
        let values = [
            0,
            1,
            -1,
            2,
            7,
            -7,
            10,
            1 << 40,
            -(1 << 40),
            i128::from(u64::MAX),
            i128::from(i64::MIN),
        ];
        for a in values {
            for b in values {
                let (x, y) = (Wide::from(a), Wide::from(b));
                assert_eq!(x.add(y), Some(Wide::from(a + b)));
                assert_eq!(x.subtract(y), Some(Wide::from(a - b)));
                assert_eq!(x.cmp(&y), a.cmp(&b));
                if let Some(product) = a.checked_mul(b) {
                    assert_eq!(x.multiply(y), Some(Wide::from(product)), "{a} * {b}");
                }
                if b > 0 {
                    let expected = (Wide::from(a.div_euclid(b)), Wide::from(a.rem_euclid(b)));
                    assert_eq!(x.divide(y), Some(expected), "{a} / {b}");
                }
            }
        }
    }

    #[test]
    fn products_past_128_bits_divide_back() {
        for exponent in [100, 127, 128, 180] {
            let power = Wide::power_of_two(exponent);
            for factor in [3i128, -5, i128::from(u64::MAX), 1 << 66] {
                let product = power.multiply(Wide::from(factor)).unwrap();
                assert_eq!(
                    product.divide(power),
                    Some((Wide::from(factor), Wide::ZERO))
                );
                let below = product.subtract(Wide::ONE).unwrap();
                assert_eq!(below.floor(power), Some(Wide::from(factor - 1)));
            }
        }
    }

    #[test]
    fn overflow_is_told() {
        let top = Wide::power_of_two(254);
        assert!(top.add(top).is_none());
        assert!(top.multiply(Wide::from(2u64)).is_none());
        assert!(top.multiply(top).is_none());
        let least = top.negate().unwrap().add(top.negate().unwrap());
        assert!(least.is_some_and(|least| least.negate().is_none()));
    }
}
