//! The names a function may not give a variable: its own, over the sets
//! every function of the binary shares.

use super::symbols::Identifiers;
use rustc_hash::{FxHashMap, FxHashSet};

use vlk_types::types::{CType, reserved_identifier};

pub(crate) trait Taken {
    fn take(&mut self, name: String) -> bool;
}

impl Taken for FxHashSet<String> {
    fn take(&mut self, name: String) -> bool {
        self.insert(name)
    }
}

/// Names many functions share.
#[derive(Clone, Copy)]
pub(crate) enum Known<'shared> {
    Set(&'shared FxHashSet<String>),
    /// Those of a table of the program, as they are printed.
    Table(&'shared Identifiers, &'shared FxHashMap<u64, String>),
}

impl Known<'_> {
    pub(super) fn contains(self, name: &str) -> bool {
        match self {
            Self::Set(names) => names.contains(name),
            Self::Table(identifiers, table) => identifiers.addresses(table, name).next().is_some(),
        }
    }
}

/// A binary has as many function and data names as symbols, so copying them into a set
/// for each function costs more than the function.
#[derive(Clone, Default)]
pub(crate) struct Names<'shared> {
    shared: Vec<Known<'shared>>,
    own: FxHashSet<String>,
    /// The names of structures, unions and enumerations. C keeps them apart from the
    /// others, so the source may use one for a variable, but none is chosen here.
    tags: FxHashSet<String>,
}

impl<'shared> Names<'shared> {
    pub(crate) fn over(
        shared: impl IntoIterator<Item = Known<'shared>>,
        own: impl IntoIterator<Item = String>,
    ) -> Self {
        Self {
            shared: shared.into_iter().collect(),
            own: own.into_iter().collect(),
            tags: FxHashSet::default(),
        }
    }

    /// Those of the function itself, without the shared ones.
    pub(crate) fn own(&self) -> impl Iterator<Item = &String> {
        self.own.iter().chain(&self.tags)
    }

    /// Adds the names that `types` are written with.
    pub(crate) fn add_types<'t>(&mut self, types: impl IntoIterator<Item = &'t CType>) {
        for ty in types {
            self.add_type(&ty.to_string());
        }
    }

    pub(crate) fn add_type(&mut self, ty: &str) {
        let mut tag = false;
        for word in ty
            .split(|character: char| !character.is_ascii_alphanumeric() && character != '_')
            .filter(|word| !word.is_empty())
        {
            if std::mem::take(&mut tag) {
                self.tags.insert(word.to_owned());
            } else if matches!(word, "struct" | "union" | "enum") {
                tag = true;
            } else {
                self.own.insert(word.to_owned());
            }
        }
    }

    pub(crate) fn contains(&self, name: &str) -> bool {
        self.own.contains(name) || self.shared.iter().any(|shared| shared.contains(name))
    }

    pub(crate) fn insert(&mut self, name: String) -> bool {
        if self.shared.iter().any(|shared| shared.contains(&name)) {
            return false;
        }
        self.own.insert(name)
    }
}

impl Extend<String> for Names<'_> {
    fn extend<T: IntoIterator<Item = String>>(&mut self, names: T) {
        self.own.extend(names);
    }
}

impl Taken for Names<'_> {
    fn take(&mut self, name: String) -> bool {
        !self.tags.contains(&name) && self.insert(name)
    }
}

/// The first of `v1`, `v2`, ... that `reserved` does not hold, taken.
pub(super) fn variable_name(reserved: &mut impl Taken) -> String {
    for index in 1usize.. {
        let name = format!("v{index}");
        if reserved.take(name.clone()) {
            return name;
        }
    }
    unreachable!("all variable names are reserved")
}

/// `base`, or `base` with the first numeric suffix that makes it a name
/// `reserved` does not hold, taken.
pub(super) fn vacant_name(base: &str, reserved: &mut impl Taken) -> String {
    let mut name = base.to_owned();
    let mut suffix = 2;
    while !reserved.take(name.clone()) {
        name = format!("{base}_{suffix}");
        suffix += 1;
    }
    name
}

/// `name`, which the source gives a variable, or the first free name after it.
pub(super) fn source_name(name: &str, reserved: &mut Names<'_>) -> String {
    if !reserved_identifier(name) && reserved.insert(name.to_owned()) {
        return name.to_owned();
    }
    reserved.insert(name.to_owned());
    vacant_name(name, reserved)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_behave_as_one_set_of_their_own_and_shared_names() {
        let first = FxHashSet::from_iter(["main".to_owned(), "puts".to_owned()]);
        let second = FxHashSet::from_iter(["table".to_owned()]);
        let mut names = Names::over([Known::Set(&first), Known::Set(&second)], ["v1".to_owned()]);
        let mut plain: FxHashSet<String> = first
            .iter()
            .chain(&second)
            .cloned()
            .chain(["v1".to_owned()])
            .collect();
        for name in ["main", "table", "v1", "v2", "v2", "puts", "other"] {
            assert_eq!(names.contains(name), plain.contains(name), "{name}");
            assert_eq!(
                names.insert(name.to_owned()),
                plain.insert(name.to_owned()),
                "{name}"
            );
            assert!(names.contains(name));
        }
        names.extend(["main".to_owned(), "late".to_owned()]);
        assert!(names.contains("late"));
        assert!(!names.insert("late".to_owned()));
    }

    #[test]
    fn only_the_source_names_a_variable_as_a_structure() {
        let mut names = Names::default();
        names.add_type("const struct stream *");
        names.add_type("size_t");
        assert_eq!(vacant_name("stream", &mut names.clone()), "stream_2");
        assert_eq!(source_name("stream", &mut names), "stream");
        assert_eq!(source_name("stream", &mut names), "stream_2");
        assert_eq!(source_name("size_t", &mut names), "size_t_2");
        assert_eq!(source_name("auto", &mut names), "auto_2");
    }
}
