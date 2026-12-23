use std::collections::BTreeMap;
use std::ops::Range;

use serde::{Deserialize, Serialize};

/// What of a file could not be read, or has no model here. Loading fails only
/// where no address space can be built; anything else stays unknown, and is
/// recorded here.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unread {
    parts: BTreeMap<String, (usize, String)>,
    /// The addresses whose contents are unknown, as disjoint ranges.
    hidden: BTreeMap<u64, u64>,
}

impl Unread {
    pub(crate) fn note(&mut self, part: &str, cause: String) {
        self.parts
            .entry(part.to_owned())
            .or_insert_with(|| (0, cause))
            .0 += 1;
    }

    /// Reads of any of `range` give nothing from here on.
    pub(crate) fn hide(&mut self, mut range: Range<u64>) {
        if range.is_empty() {
            return;
        }
        while let Some((&start, &end)) = self.hidden.range(..=range.end).next_back()
            && end >= range.start
        {
            self.hidden.remove(&start);
            range = range.start.min(start)..range.end.max(end);
        }
        self.hidden.insert(range.start, range.end);
    }

    pub fn hides(&self, range: &Range<u64>) -> bool {
        self.hidden
            .range(..range.end)
            .next_back()
            .is_some_and(|(_, end)| *end > range.start)
    }

    /// The parts of `range` whose contents are known.
    pub(crate) fn known(&self, range: Range<u64>) -> Vec<Range<u64>> {
        let mut found = Vec::new();
        let mut start = range.start;
        let before = self.hidden.range(..range.start).next_back();
        for (&from, &to) in before.into_iter().chain(self.hidden.range(range.clone())) {
            if from > start {
                found.push(start..from);
            }
            start = start.max(to);
        }
        if start < range.end {
            found.push(start..range.end);
        }
        found
    }

    /// Each part with how much of it was unreadable and the first cause.
    pub fn parts(&self) -> impl Iterator<Item = (&str, usize, &str)> {
        self.parts
            .iter()
            .map(|(part, (count, first))| (part.as_str(), *count, first.as_str()))
    }

    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::Unread;

    #[test]
    fn hidden_ranges_are_merged_and_cut_from_what_is_known() {
        let mut unread = Unread::default();
        for range in [10..20, 30..40, 20..25, 5..11, 7..8, 50..50] {
            unread.hide(range);
        }
        assert_eq!(unread.known(0..60), [0..5, 25..30, 40..60]);
        assert_eq!(unread.known(6..35), std::slice::from_ref(&(25..30)));
        assert!(unread.known(12..14).is_empty());
        for (range, hidden) in [
            (0..5, false),
            (0..6, true),
            (24..30, true),
            (25..30, false),
            (0..60, true),
            (40..60, false),
        ] {
            assert_eq!(unread.hides(&range), hidden, "{range:?}");
        }
    }
}
