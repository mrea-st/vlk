use std::hash::BuildHasher;
use std::sync::{OnceLock, RwLock};

use hashbrown::HashTable;
use rustc_hash::{FxBuildHasher, FxHashMap};
use serde::Deserialize;

/// A JSON object with one entry on each line, in the order of the names, that stays as it is: a
/// large table that few programs ask for takes no room when it is not.
pub(super) struct Lines {
    text: &'static str,
    /// Where the line of each name starts, found when one is first asked for.
    places: OnceLock<HashTable<u32>>,
}

impl Lines {
    pub(super) const fn of(text: &'static str) -> Self {
        Self {
            text,
            places: OnceLock::new(),
        }
    }

    /// The value of the entry of `kind` called `name`: where entries have kinds, each starts with
    /// its own and a space.
    pub(super) fn get(&self, kind: &str, name: &str) -> Option<&'static str> {
        let wanted = (kind, name);
        let line = |place: &u32| entry(self.text[*place as usize..].lines().next()?);
        let is_wanted = |place: &u32| line(place).is_some_and(|(found, _)| parts(found) == wanted);
        let places = self.places.get_or_init(|| self.places());
        line(places.find(hash(wanted), is_wanted)?).map(|(_, value)| value)
    }

    fn places(&self) -> HashTable<u32> {
        let start = |name: &str| name.as_ptr() as usize - self.text.as_ptr() as usize - 1;
        let hash_at = |place: &u32| {
            let line = self.text[*place as usize..].lines().next();
            hash(
                line.and_then(entry)
                    .map_or(("", ""), |(name, _)| parts(name)),
            )
        };
        let lines = self.text.bytes().filter(|byte| *byte == b'\n').count();
        let mut places = HashTable::with_capacity(lines);
        for (name, _) in self.text.lines().filter_map(entry) {
            places.insert_unique(hash(parts(name)), start(name) as u32, hash_at);
        }
        places
    }

    /// The names that start with `prefix` and their values, in order.
    pub(super) fn starting_with(
        &self,
        prefix: &str,
    ) -> impl Iterator<Item = (&'static str, &'static str)> {
        (self.from(prefix)).take_while(move |(name, _)| name.starts_with(prefix))
    }

    /// The entries from the first whose name is not before `name`.
    fn from(&self, name: &str) -> impl Iterator<Item = (&'static str, &'static str)> {
        let bytes = self.text.as_bytes();
        let (mut low, mut high) = (0, bytes.len());
        while low < high {
            let middle = low.midpoint(high);
            let start = bytes[low..middle].iter().rposition(|byte| *byte == b'\n');
            let start = start.map_or(low, |at| low + at + 1);
            let end = bytes[middle..high].iter().position(|byte| *byte == b'\n');
            let end = end.map_or(high, |at| middle + at);
            // The braces of the object are before the first entry and after the last.
            let before = match entry(&self.text[start..end]) {
                Some((other, _)) => other < name,
                None => start == 0,
            };
            if before {
                low = end + 1;
            } else {
                high = start;
            }
        }
        let rest = self.text.get(low..).unwrap_or_default();
        rest.lines().map_while(entry)
    }
}

fn entry(line: &'static str) -> Option<(&'static str, &'static str)> {
    // A name holds no quotation mark.
    let (name, value) = line.strip_prefix('"')?.split_once('"')?;
    let value = value.strip_prefix(':')?;
    Some((name, value.strip_suffix(',').unwrap_or(value)))
}

/// The kind of an entry and its name.
fn parts(name: &str) -> (&str, &str) {
    name.split_once(' ').unwrap_or(("", name))
}

fn hash(name: (&str, &str)) -> u64 {
    FxBuildHasher.hash_one(name)
}

pub(super) fn parsed<T: Deserialize<'static>>(text: &'static str) -> T {
    serde_json::from_str(text).expect("valid generated entry")
}

/// What entries stand for, each under where its value is, made when it is first asked for.
pub(super) struct Asked<T: 'static>(RwLock<FxHashMap<usize, &'static T>>);

impl<T> Asked<T> {
    pub(super) const fn nothing() -> Self {
        Self(RwLock::new(FxHashMap::with_hasher(FxBuildHasher)))
    }

    pub(super) fn get(
        &self,
        value: &'static str,
        make: impl FnOnce(&'static str) -> T,
    ) -> &'static T {
        let place = value.as_ptr() as usize;
        let known = self
            .0
            .read()
            .expect("no writer panics")
            .get(&place)
            .copied();
        known.unwrap_or_else(|| {
            let made = Box::leak(Box::new(make(value)));
            let mut asked = self.0.write().expect("no writer panics");
            asked.entry(place).or_insert(made)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Lines;

    #[test]
    fn every_line_is_found_by_its_name_and_no_other_is() {
        let table = Lines::of("{\n\"a\":[1],\n\"ab\":2,\n\"b a\":4,\n\"c\":{\"d\":3}\n}\n");
        assert_eq!(table.get("", "a"), Some("[1]"));
        assert_eq!(table.get("", "ab"), Some("2"));
        assert_eq!(table.get("b", "a"), Some("4"));
        assert_eq!(table.get("", "c"), Some("{\"d\":3}"));
        for missing in ["", "A", "aa", "abc", "b", "b a", "d", "zz"] {
            assert_eq!(table.get("", missing), None, "{missing}");
        }
        let names = |prefix| -> Vec<&str> {
            let found = table.starting_with(prefix);
            found.map(|(name, _)| name).collect()
        };
        assert_eq!(names(""), ["a", "ab", "b a", "c"]);
        assert_eq!(names("a"), ["a", "ab"]);
        assert_eq!(names("ab"), ["ab"]);
        assert!(names("bb").is_empty() && names("zz").is_empty());
    }

    #[test]
    fn every_table_lists_its_names_in_order() {
        for text in [
            include_str!("apple.json"),
            include_str!("linux-aarch64.json"),
            include_str!("linux-headers.json"),
            include_str!("linux-x86_64.json"),
            include_str!("macos-headers.json"),
            include_str!("macos.json"),
            include_str!("windows-i686.json"),
            include_str!("windows-x86_64.json"),
        ] {
            let table = Lines::of(text);
            let entries: Vec<_> = table.starting_with("").collect();
            assert_eq!(entries.len(), text.lines().count() - 2);
            assert!(entries.is_sorted_by(|(one, _), (next, _)| one < next));
            for (name, value) in entries {
                let (kind, name) = super::parts(name);
                assert_eq!(table.get(kind, name), Some(value));
            }
        }
    }
}
