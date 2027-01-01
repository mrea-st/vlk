/// A JSON object with one entry on each line, in the order of the names, that is searched where it
/// is: a large table that few programs ask for takes no room when it is not.
pub(super) struct Lines(pub(super) &'static str);

impl Lines {
    /// The name and the value of the entry called `name`.
    pub(super) fn get(&self, name: &str) -> Option<(&'static str, &'static str)> {
        let bytes = self.0.as_bytes();
        let (mut low, mut high) = (0, bytes.len());
        while low < high {
            let middle = low.midpoint(high);
            let start = bytes[low..middle].iter().rposition(|byte| *byte == b'\n');
            let start = start.map_or(low, |at| low + at + 1);
            let end = bytes[middle..high].iter().position(|byte| *byte == b'\n');
            let end = end.map_or(high, |at| middle + at);
            // The braces of the object are before the first entry and after the last.
            let order = match entry(&self.0[start..end]) {
                Some(found) if found.0 == name => return Some(found),
                Some((other, _)) => other < name,
                None => start == 0,
            };
            if order {
                low = end + 1;
            } else {
                high = start;
            }
        }
        None
    }

    #[cfg(test)]
    pub(super) fn iter(&self) -> impl Iterator<Item = (&'static str, &'static str)> {
        self.0.lines().filter_map(entry)
    }
}

fn entry(line: &'static str) -> Option<(&'static str, &'static str)> {
    let (name, value) = line.strip_prefix('"')?.split_once("\":")?;
    Some((name, value.strip_suffix(',').unwrap_or(value)))
}

#[cfg(test)]
mod tests {
    use super::Lines;

    #[test]
    fn every_line_is_found_by_its_name_and_no_other_is() {
        let table = Lines("{\n\"a\":[1],\n\"ab\":2,\n\"c\":{\"d\":3}\n}\n");
        assert_eq!(table.get("a"), Some(("a", "[1]")));
        assert_eq!(table.get("ab"), Some(("ab", "2")));
        assert_eq!(table.get("c"), Some(("c", "{\"d\":3}")));
        for missing in ["", "A", "aa", "abc", "b", "d", "zz"] {
            assert_eq!(table.get(missing), None, "{missing}");
        }
        let table = &super::super::generated::APPLE;
        assert!(table.iter().is_sorted_by_key(|(name, _)| name));
        for entry in table.iter() {
            assert_eq!(table.get(entry.0), Some(entry));
        }
    }
}
