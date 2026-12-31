//! Comparisons of two strings of up to 16 bytes.

use super::{mask, sign_extend};
use crate::ir::{Inverted, StringRelation, StringsCompared};

impl StringsCompared {
    /// How many elements a string has at most.
    #[must_use]
    pub fn elements(self) -> u32 {
        128 / u32::from(self.bits)
    }

    pub(super) fn apply(self, args: &[u64]) -> u64 {
        let bits = u32::from(self.bits);
        let string = |from: usize| -> Vec<i64> {
            let per_slot = 64 / bits;
            (0..self.elements())
                .take(args[from + 2] as usize)
                .map(|index| {
                    let slot = args[from + (index / per_slot) as usize];
                    let value = slot >> (index % per_slot * bits) & mask(bits);
                    if self.signed {
                        sign_extend(value, bits)
                    } else {
                        value as i64
                    }
                })
                .collect()
        };
        let (first, second) = (string(0), string(3));
        (0..self.elements() as usize).fold(0, |out, place| {
            let at = second.get(place);
            let holds = match self.relation {
                StringRelation::Any => at.is_some_and(|at| first.contains(at)),
                StringRelation::Ranges => at.is_some_and(|at| {
                    let ranges = first.as_chunks::<2>().0;
                    ranges.iter().any(|[least, most]| least <= at && at <= most)
                }),
                StringRelation::Each => first.get(place) == at,
                StringRelation::Within => {
                    let room = self.elements() as usize - place;
                    (first.iter().take(room).zip(place..))
                        .all(|(value, place)| second.get(place) == Some(value))
                }
            };
            let inverted = match self.inverted {
                Inverted::Never => false,
                Inverted::Always => true,
                Inverted::InString => at.is_some(),
            };
            out | u64::from(holds != inverted) << place
        })
    }
}
