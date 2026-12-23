//! The functions the output defines itself, noted where a call of one is printed.

use std::cell::RefCell;
use std::collections::BTreeMap;

use rustc_hash::FxHashSet;

use super::unit::Definition;

#[derive(Default)]
pub(in crate::render) struct Helpers(RefCell<BTreeMap<String, Definition>>);

impl Helpers {
    /// Notes a printed call of the function `name`, which `define` gives the text of.
    pub(in crate::render) fn called(&self, name: &str, define: impl FnOnce() -> String) {
        let mut noted = self.0.borrow_mut();
        if !noted.contains_key(name) {
            noted.insert(name.to_owned(), Definition::helper(define().trim_end()));
        }
    }

    /// The definitions of those that `kept`, the names in the finished code, still has:
    /// the printer drops some of what it prints.
    pub(in crate::render) fn definitions(&self, kept: &FxHashSet<&str>) -> Vec<Definition> {
        self.0
            .borrow()
            .iter()
            .filter(|(name, _)| kept.contains(name.as_str()))
            .map(|(_, definition)| definition.clone())
            .collect()
    }
}
