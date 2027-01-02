//! The bytes that a run has written, by address.

use std::ops::Range;

use rustc_hash::FxHashMap;

const LINE: u64 = 64;

#[derive(Clone)]
struct Line<T> {
    /// One bit for each byte that holds a value.
    held: u64,
    bytes: [T; LINE as usize],
}

/// A value for each byte that was written: the byte itself, or what is known of it.
#[derive(Clone, Default)]
pub(super) struct Written<T = u8>(FxHashMap<u64, Line<T>>);

fn split(address: u64) -> (u64, usize) {
    (address / LINE, (address % LINE) as usize)
}

impl<T: Copy + Default> Written<T> {
    pub(super) fn get(&self, address: u64) -> Option<T> {
        let (line, place) = split(address);
        let line = self.0.get(&line)?;
        (line.held >> place & 1 == 1).then(|| line.bytes[place])
    }

    pub(super) fn contains(&self, address: u64) -> bool {
        self.get(address).is_some()
    }

    /// Whether a line that holds one of `width` bytes has any value.
    pub(super) fn touches(&self, address: u64, width: u8) -> bool {
        let (first, place) = split(address);
        self.0.contains_key(&first)
            || (place + usize::from(width) > LINE as usize
                && self.0.contains_key(&split(address.wrapping_add(LINE)).0))
    }

    /// Gives what was there before.
    pub(super) fn insert(&mut self, address: u64, byte: T) -> Option<T> {
        let previous = self.get(address);
        self.insert_all(address, &[byte]);
        previous
    }

    pub(super) fn insert_all(&mut self, address: u64, bytes: &[T]) {
        let mut at = address;
        let mut rest = bytes;
        while !rest.is_empty() {
            let (line, place) = split(at);
            let (now, later) = rest.split_at(rest.len().min(LINE as usize - place));
            let line = self.0.entry(line).or_insert(Line {
                held: 0,
                bytes: [T::default(); LINE as usize],
            });
            line.bytes[place..place + now.len()].copy_from_slice(now);
            line.held |= (u64::MAX >> (LINE as usize - now.len())) << place;
            at = at.wrapping_add(now.len() as u64);
            rest = later;
        }
    }

    pub(super) fn remove(&mut self, address: u64) {
        let (line, place) = split(address);
        if let Some(line) = self.0.get_mut(&line) {
            line.held &= !(1 << place);
        }
    }

    pub(super) fn remove_range(&mut self, range: Range<u64>) {
        if range.is_empty() {
            return;
        }
        let lines = range.start / LINE..=(range.end - 1) / LINE;
        let clear = |line: u64, held: &mut Line<T>| {
            for place in 0..LINE {
                if range.contains(&(line * LINE + place)) {
                    held.held &= !(1 << place);
                }
            }
        };
        if lines.end() - lines.start() < self.0.len() as u64 {
            for line in lines {
                if let Some(held) = self.0.get_mut(&line) {
                    clear(line, held);
                }
            }
        } else {
            for (&line, held) in &mut self.0 {
                clear(line, held);
            }
        }
    }

    /// Each value with its address, in no order.
    pub(super) fn iter(&self) -> impl Iterator<Item = (u64, T)> {
        self.0.iter().flat_map(|(&line, held)| of_line(line, held))
    }

    /// Each value with its address, in the order of the addresses.
    pub(super) fn sorted(&self) -> impl Iterator<Item = (u64, T)> {
        let mut lines: Vec<_> = self.0.iter().collect();
        lines.sort_unstable_by_key(|(line, _)| **line);
        lines
            .into_iter()
            .flat_map(|(&line, held)| of_line(line, held))
    }
}

impl Written {
    /// The little-endian value of `width` bytes, at most eight, where a line holds them all.
    pub(super) fn word(&self, address: u64, width: u8) -> Option<u64> {
        let (line, place) = split(address);
        let bytes = place..place + usize::from(width);
        let line = self.0.get(&line)?;
        let wanted = (1 << width) - 1;
        if bytes.end > LINE as usize || line.held >> place & wanted != wanted {
            return None;
        }
        let mut value = [0; 8];
        value[..usize::from(width)].copy_from_slice(&line.bytes[bytes]);
        Some(u64::from_le_bytes(value))
    }
}

fn of_line<T: Copy>(line: u64, held: &Line<T>) -> impl Iterator<Item = (u64, T)> {
    (0..LINE)
        .filter(|place| held.held >> place & 1 == 1)
        .map(move |place| (line * LINE + place, held.bytes[place as usize]))
}

impl Extend<(u64, u8)> for Written {
    fn extend<I: IntoIterator<Item = (u64, u8)>>(&mut self, bytes: I) {
        for (address, byte) in bytes {
            self.insert(address, byte);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_are_held_across_lines() {
        let mut written = Written::default();
        written.insert_all(0x3d, &[1, 2, 3, 4, 5]);
        assert_eq!(written.get(0x3c), None);
        assert_eq!(written.get(0x3f), Some(3));
        assert_eq!(written.get(0x41), Some(5));
        assert_eq!(written.word(0x3d, 2), Some(0x201));
        assert_eq!(written.word(0x3e, 4), None);
        written.insert_all(0x80, &[7; 64]);
        assert_eq!(written.word(0xb8, 8), Some(0x0707_0707_0707_0707));
        written.remove(0x80);
        written.remove_range(0x40..0xbf);
        written.insert(0, 9);
        let all: Vec<(u64, u8)> = written.sorted().collect();
        assert_eq!(all, [(0, 9), (0x3d, 1), (0x3e, 2), (0x3f, 3), (0xbf, 7)]);
        assert_eq!(written.iter().count(), 5);
    }
}
