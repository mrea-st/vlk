use std::ops::{Deref, DerefMut};
use std::sync::OnceLock;

use rustc_hash::FxHashMap;

use super::Section;

/// The sections of an image, with indexes by address and by name that last until
/// they are changed.
#[derive(Debug, Clone, Default, serde::Serialize)]
#[serde(transparent)]
pub struct Sections {
    list: Vec<Section>,
    /// Where the section that holds an address changes, and to which.
    #[serde(skip)]
    index: OnceLock<Vec<(u64, Option<usize>)>>,
    /// The first section of each name.
    #[serde(skip)]
    names: OnceLock<FxHashMap<String, usize>>,
}

impl From<Vec<Section>> for Sections {
    fn from(list: Vec<Section>) -> Self {
        Self {
            list,
            index: OnceLock::new(),
            names: OnceLock::new(),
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
        self.names = OnceLock::new();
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
        let index = self.index.get_or_init(|| {
            index(
                &self.list,
                |section| section.loaded,
                |section| (!section.executable, section.size),
            )
        });
        holder(index, address).map(|at| &self.list[at])
    }

    /// The first section called `name`.
    pub fn named(&self, name: &str) -> Option<&Section> {
        let names = self.names.get_or_init(|| {
            let sections = self.list.iter().enumerate().rev();
            sections
                .map(|(at, section)| (section.name.clone(), at))
                .collect()
        });
        names.get(name).map(|at| &self.list[*at])
    }
}

/// The executable sections of a list, by address.
pub(super) struct CodeSections<'a> {
    list: &'a [Section],
    index: Vec<(u64, Option<usize>)>,
}

impl<'a> CodeSections<'a> {
    pub(super) fn of(list: &'a [Section]) -> Self {
        let index = index(list, |section| section.executable, |_| ());
        Self { list, index }
    }

    /// The first of the list that holds `address`.
    pub(super) fn at(&self, address: u64) -> Option<&'a Section> {
        holder(&self.index, address).map(|at| &self.list[at])
    }
}

fn holder(index: &[(u64, Option<usize>)], address: u64) -> Option<usize> {
    let place = index.partition_point(|(start, _)| *start <= address);
    index[place.checked_sub(1)?].1
}

/// Where the section that holds an address changes, and to which of those `wanted`: the
/// first by `order`, then by its place in the list.
fn index<Order: Ord>(
    sections: &[Section],
    wanted: impl Fn(&Section) -> bool,
    order: impl Fn(&Section) -> Order,
) -> Vec<(u64, Option<usize>)> {
    let mut bounds = Vec::new();
    for (at, section) in sections.iter().enumerate() {
        let end = section.vaddr.saturating_add(section.size);
        if wanted(section) && section.vaddr < end {
            bounds.push((section.vaddr, true, at));
            bounds.push((end, false, at));
        }
    }
    bounds.sort_unstable();
    let mut open = std::collections::BTreeSet::new();
    let mut index = Vec::new();
    for group in bounds.chunk_by(|a, b| a.0 == b.0) {
        for &(_, opens, at) in group {
            let key = (order(&sections[at]), at);
            if opens {
                open.insert(key);
            } else {
                open.remove(&key);
            }
        }
        index.push((group[0].0, open.first().map(|(_, at)| *at)));
    }
    index
}

#[cfg(test)]
mod tests {
    use super::{Section, Sections};

    #[test]
    fn a_name_finds_the_first_section_that_has_it() {
        let section = |name: &str, vaddr| Section {
            name: name.to_owned(),
            vaddr,
            size: 1,
            file_offset: None,
            file_size: 0,
            executable: false,
            loaded: true,
            read_only: false,
        };
        let mut sections = Sections::from(vec![section("a", 1), section("b", 2), section("b", 3)]);
        assert_eq!(sections.named("b").map(|section| section.vaddr), Some(2));
        assert!(sections.named("c").is_none());
        sections.push(section("c", 4));
        assert_eq!(sections.named("c").map(|section| section.vaddr), Some(4));
    }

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
