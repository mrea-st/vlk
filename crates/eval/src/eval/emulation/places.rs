use rustc_hash::FxHashMap;
use std::cell::Cell;

use super::memory::PAGE_SIZE;

const WORDS: usize = (PAGE_SIZE / u64::BITS as u64) as usize;

/// A set of addresses, as one bit for each byte of the pages that have any.
#[derive(Debug, Clone, Default)]
pub(crate) struct Places {
    /// Which of `bits` is that of a page.
    pages: FxHashMap<u64, usize>,
    bits: Vec<[u64; WORDS]>,
    /// The page asked for last, as most are again.
    last: Cell<Option<(u64, usize)>>,
}

/// The page of an address, and its word and bit there.
fn split(address: u64) -> (u64, usize, u32) {
    let place = address % PAGE_SIZE;
    let bits = u64::from(u64::BITS);
    (
        address / PAGE_SIZE,
        (place / bits) as usize,
        (place % bits) as u32,
    )
}

impl Places {
    fn page(&self, page: u64) -> Option<usize> {
        match self.last.get() {
            Some((last, index)) if last == page => Some(index),
            _ => {
                let index = *self.pages.get(&page)?;
                self.last.set(Some((page, index)));
                Some(index)
            }
        }
    }

    pub(crate) fn contains(&self, address: u64) -> bool {
        let (page, word, bit) = split(address);
        (self.page(page)).is_some_and(|index| self.bits[index][word] >> bit & 1 == 1)
    }

    /// Adds `size` addresses from `address`, except for those past the end of the address space.
    pub(crate) fn insert(&mut self, address: u64, size: u64) {
        self.each_word(address, size, |places, page, word, mask| {
            let index = places.page(page).unwrap_or_else(|| {
                places.pages.insert(page, places.bits.len());
                places.bits.push([0; WORDS]);
                places.bits.len() - 1
            });
            places.bits[index][word] |= mask;
        });
    }

    /// How many of the `size` addresses from `address` are not in the set.
    pub(crate) fn missing(&mut self, address: u64, size: u64) -> usize {
        let mut missing = 0;
        self.each_word(address, size, |places, page, word, mask| {
            let held = places
                .page(page)
                .map_or(0, |index| places.bits[index][word]);
            missing += (mask & !held).count_ones() as usize;
        });
        missing
    }

    fn each_word(
        &mut self,
        address: u64,
        size: u64,
        mut see: impl FnMut(&mut Self, u64, usize, u64),
    ) {
        let (mut at, mut left) = (address, size);
        while left != 0 {
            let (page, word, bit) = split(at);
            let now = left.min(u64::from(u64::BITS - bit));
            see(
                self,
                page,
                word,
                (u64::MAX >> (u64::from(u64::BITS) - now)) << bit,
            );
            left -= now;
            let Some(next) = at.checked_add(now) else {
                return;
            };
            at = next;
        }
    }

    /// Whether any of the `size` addresses from `start` is in the set.
    pub(crate) fn any_in(&self, start: u64, size: u64) -> bool {
        (self.iter()).any(|(page, words)| {
            let base = page * PAGE_SIZE;
            base < start.saturating_add(size)
                && start < base.saturating_add(PAGE_SIZE)
                && (0..PAGE_SIZE).any(|place| {
                    let (_, word, bit) = split(place);
                    words[word] >> bit & 1 == 1
                        && base + place >= start
                        && base + place - start < size
                })
        })
    }

    fn iter(&self) -> impl Iterator<Item = (u64, &[u64; WORDS])> {
        (self.pages.iter()).map(|(&page, &index)| (page, &self.bits[index]))
    }

    /// For each page, the addresses from the first in the set to the last, as start and size;
    /// those that touch are one.
    pub(crate) fn regions(&self) -> Vec<(u64, u64)> {
        let mut pages: Vec<_> = self.iter().collect();
        pages.sort_unstable_by_key(|(page, _)| *page);
        let mut regions: Vec<(u64, u64)> = Vec::with_capacity(pages.len());
        for (page, words) in pages {
            let place = |word: usize, bit: u32| word as u64 * u64::from(u64::BITS) + u64::from(bit);
            let (Some(first), Some(last)) = (
                words.iter().position(|word| *word != 0),
                words.iter().rposition(|word| *word != 0),
            ) else {
                continue;
            };
            let base = page * PAGE_SIZE;
            let first = place(first, words[first].trailing_zeros());
            let held = place(last, u64::BITS - words[last].leading_zeros()) - first;
            let start = base + first;
            match regions.last_mut() {
                Some((before, size)) if start - *before <= *size => *size = start - *before + held,
                _ => regions.push((start, held)),
            }
        }
        regions
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addresses_are_held_over_words_and_pages() {
        let mut places = Places::default();
        assert!(!places.contains(0));
        let start = 2 * PAGE_SIZE - 3;
        assert_eq!(places.missing(start, 8), 8);
        places.insert(start, 8);
        assert_eq!(places.missing(start - 1, 10), 2);
        let held: Vec<u64> = (start - 70..start + 80)
            .filter(|address| places.contains(*address))
            .collect();
        assert_eq!(held, (start..start + 8).collect::<Vec<_>>());
        places.insert(0x10_0010, 1);
        places.insert(0x10_0100, 2);
        places.insert(u64::MAX, 8);
        assert!(places.contains(u64::MAX) && !places.contains(0));
        places.insert(0x10_0000 + PAGE_SIZE - 1, 1);
        places.insert(0x10_0000 + PAGE_SIZE, 1);
        assert_eq!(
            places.regions()[..2],
            [(start, 8), (0x10_0010, PAGE_SIZE - 0xf)]
        );
        assert!(places.any_in(0x10_0000, 0x11) && !places.any_in(0x10_0000, 0x10));
        assert!(!places.any_in(0x10_0011, 0xef) && places.any_in(0, u64::MAX));
    }
}
