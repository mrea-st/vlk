//! The names a function may not give a variable: its own, over the sets
//! every function of the binary shares.

use rustc_hash::FxHashSet;

pub(crate) trait Taken {
    fn take(&mut self, name: String) -> bool;
}

impl Taken for FxHashSet<String> {
    fn take(&mut self, name: String) -> bool {
        self.insert(name)
    }
}

/// A binary has as many function and data names as symbols, so copying them into a set
/// for each function costs more than the function.
#[derive(Clone, Default)]
pub(crate) struct Names<'shared> {
    shared: Vec<&'shared FxHashSet<String>>,
    own: FxHashSet<String>,
}

impl<'shared> Names<'shared> {
    pub(crate) fn over(
        shared: impl IntoIterator<Item = &'shared FxHashSet<String>>,
        own: impl IntoIterator<Item = String>,
    ) -> Self {
        Self {
            shared: shared.into_iter().collect(),
            own: own.into_iter().collect(),
        }
    }

    /// Those of the function itself, without the shared ones.
    pub(crate) fn own(&self) -> impl Iterator<Item = &String> {
        self.own.iter()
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
        self.insert(name)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_behave_as_one_set_of_their_own_and_shared_names() {
        let first = FxHashSet::from_iter(["main".to_owned(), "puts".to_owned()]);
        let second = FxHashSet::from_iter(["table".to_owned()]);
        let mut names = Names::over([&first, &second], ["v1".to_owned()]);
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
}
