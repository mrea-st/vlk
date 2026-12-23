use std::ops::{Deref, DerefMut};
use std::sync::OnceLock;

use super::Section;

/// The sections of an image, with an index by address that lasts until they
/// are changed.
#[derive(Debug, Clone, Default, serde::Serialize)]
#[serde(transparent)]
pub struct Sections {
    list: Vec<Section>,
    /// Where the section that holds an address changes, and to which.
    #[serde(skip)]
    index: OnceLock<Vec<(u64, Option<usize>)>>,
}

impl From<Vec<Section>> for Sections {
    fn from(list: Vec<Section>) -> Self {
        Self {
            list,
            index: OnceLock::new(),
        }
    }
}

impl Deref for Sections {
    type Target = Vec<Section>;

    fn deref(&self) -> &Vec<Section> {
        &self.list
    }
}

impl DerefMut for Sections {
    fn deref_mut(&mut self) -> &mut Vec<Section> {
        self.index = OnceLock::new();
        &mut self.list
    }
}

impl<'a> IntoIterator for &'a Sections {
    type Item = &'a Section;
    type IntoIter = std::slice::Iter<'a, Section>;

    fn into_iter(self) -> Self::IntoIter {
        self.list.iter()
    }
}

impl<'a> IntoIterator for &'a mut Sections {
    type Item = &'a mut Section;
    type IntoIter = std::slice::IterMut<'a, Section>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl Sections {
    /// The loaded section that holds `address`: an executable one before
    /// others, and the smallest of those.
    pub fn at(&self, address: u64) -> Option<&Section> {
        let index = self.index.get_or_init(|| index(&self.list));
        let place = index.partition_point(|(start, _)| *start <= address);
        index[place.checked_sub(1)?].1.map(|at| &self.list[at])
    }
}

fn index(sections: &[Section]) -> Vec<(u64, Option<usize>)> {
    let mut bounds = Vec::new();
    for (at, section) in sections.iter().enumerate() {
        let end = section.vaddr.saturating_add(section.size);
        if section.loaded && section.vaddr < end {
            bounds.push((section.vaddr, true, at));
            bounds.push((end, false, at));
        }
    }
    bounds.sort_unstable();
    let mut open = std::collections::BTreeSet::new();
    let mut index = Vec::new();
    for group in bounds.chunk_by(|a, b| a.0 == b.0) {
        for &(_, opens, at) in group {
            let key = (!sections[at].executable, sections[at].size, at);
            if opens {
                open.insert(key);
            } else {
                open.remove(&key);
            }
        }
        index.push((group[0].0, open.first().map(|(_, _, at)| *at)));
    }
    index
}

#[cfg(test)]
mod tests {
    use super::{Section, Sections};

    #[test]
    fn the_index_prefers_code_and_then_the_smallest_section() {
        let section = |vaddr, size, executable, loaded| Section {
            name: String::new(),
            vaddr,
            size,
            file_offset: None,
            file_size: 0,
            executable,
            loaded,
            read_only: false,
        };
        let mut sections = Sections::from(vec![
            section(10, 50, false, true),
            section(20, 10, false, true),
            section(20, 10, false, true),
            section(25, 30, true, true),
            section(40, 5, true, true),
            section(0, 100, true, false),
            section(60, 0, true, true),
            section(u64::MAX - 5, 20, false, true),
        ]);
        for step in 0..2 {
            for address in (0..70).chain(u64::MAX - 8..=u64::MAX) {
                let expected = sections
                    .iter()
                    .filter(|section| {
                        section.loaded
                            && address >= section.vaddr
                            && address < section.vaddr.saturating_add(section.size)
                    })
                    .min_by_key(|section| (!section.executable, section.size));
                let found = sections.at(address);
                assert!(
                    match (found, expected) {
                        (Some(found), Some(expected)) => std::ptr::eq(found, expected),
                        (found, expected) => found.is_none() && expected.is_none(),
                    },
                    "step {step}: {address:#x}"
                );
            }
            sections.push(section(30, 3, true, true));
        }
    }
}
