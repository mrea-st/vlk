use std::collections::BTreeSet;

use super::super::unit::{Definition, Definitions};

/// A function's text in the parts it is written in, and what they need defined.
#[derive(Default)]
pub(super) struct Output {
    pub(super) definitions: Definitions,
    /// The recovered structures, each by its name.
    pub(super) structures: Vec<(String, Definition)>,
    pub(super) comments: String,
    pub(super) attribute: String,
    pub(super) heading: String,
    pub(super) declarations: String,
    pub(super) body: String,
}

impl Output {
    /// Defines the recovered structures the code names and those `held` by data, and those
    /// they name in turn: folding values into their readers can leave one without its
    /// variable.
    pub(super) fn define_structures(&mut self, held: &BTreeSet<String>) {
        let mut code = self.code();
        let mut left = std::mem::take(&mut self.structures);
        loop {
            let (used, unused): (Vec<_>, Vec<_>) = left.into_iter().partition(|(record, _)| {
                held.contains(record) || code.contains(&format!("{record} "))
            });
            if used.is_empty() {
                break;
            }
            for (_, definition) in used {
                code.push_str(definition.text());
                self.definitions.add(definition);
            }
            left = unused;
        }
    }

    /// The function after its definitions, in no order.
    pub(super) fn code(&self) -> String {
        format!("{}{}", self.definitions.texts(), self.text())
    }

    /// The function without what stands before it.
    pub(super) fn text(&self) -> String {
        [
            &self.attribute,
            &self.heading,
            &self.declarations,
            &self.body,
            "}\n",
        ]
        .concat()
    }
}
