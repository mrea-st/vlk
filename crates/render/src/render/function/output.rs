use super::super::prelude::section;

/// A function's text in the parts it is written in, joined once they are all made.
#[derive(Default)]
pub(super) struct Output {
    /// What the machine instructions of the body are printed as.
    pub(super) machine: String,
    pub(super) conversions: String,
    pub(super) groups: String,
    pub(super) type_check: String,
    pub(super) lanes: String,
    pub(super) comments: String,
    pub(super) debug_types: String,
    pub(super) globals: String,
    /// The recovered structures, each by its name and definition.
    pub(super) structures: Vec<(String, String)>,
    pub(super) intrinsics: String,
    pub(super) results: String,
    pub(super) tables: String,
    pub(super) prototypes: String,
    pub(super) attribute: String,
    pub(super) heading: String,
    pub(super) declarations: String,
    pub(super) body: String,
}

impl Output {
    pub(super) fn text(&self) -> String {
        let mut text = String::new();
        for part in [&self.conversions, &self.machine] {
            text.push_str(part);
        }
        for definitions in [&self.groups, &self.type_check, &self.lanes] {
            text.push_str(&section(definitions));
        }
        text.push_str(&self.comments);
        text.push_str(&self.debug_types);
        text.push_str(&section(&self.globals));
        for (_, definition) in &self.structures {
            text.push_str(&section(definition));
        }
        text.push_str(&section(&self.intrinsics));
        text.push_str(&section(&self.results));
        text.push_str(&self.tables);
        text.push_str(&section(&self.prototypes));
        for part in [
            &self.attribute,
            &self.heading,
            &self.declarations,
            &self.body,
        ] {
            text.push_str(part);
        }
        text.push_str("}\n");
        text
    }

    /// Removes each recovered structure that is named only where it is defined: folding
    /// values into their readers can leave one without its variable.
    pub(super) fn drop_unused_structures(&mut self) {
        let mut text = self.text();
        self.structures.retain(|(name, definition)| {
            let used = text.matches(&format!("struct {name} ")).count() != 1;
            if !used {
                text = text.replacen(definition, "", 1);
            }
            used
        });
    }
}
