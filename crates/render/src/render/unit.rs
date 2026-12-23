//! A printed function in parts, and the program such functions are joined into.

use rustc_hash::FxHashMap;
use vlk_prototypes::prototypes::headers::Platform;
use vlk_types::types::CType;

use super::globals::{Shared, Uses};
use super::{InlineFunction, Rendered, SegmentBaseRead};

mod definition;

pub(super) use definition::{Definition, Definitions};

/// A printed function with what its code needs declared. The data it names is declared
/// only once every function of the program is known.
#[derive(Clone)]
pub struct Unit {
    pub(super) platform: Platform,
    pub(super) definitions: Definitions,
    pub(super) globals: Uses,
    /// Its name and what declares it to the functions that call it.
    pub(super) prototype: Option<(String, Definition)>,
    pub(super) before: String,
    pub(super) code: String,
    pub(super) after: String,
    /// The instruction each line of the body is read from, where they are printed.
    pub(super) origins: Option<Vec<Option<u64>>>,
    pub segment_bases: Vec<SegmentBaseRead>,
    /// Memory and string effects replaced by standard function calls.
    pub inline_functions: Vec<InlineFunction>,
    /// The calls, by address, whose comments are in `code`.
    pub(super) commented: Vec<u64>,
}

impl Unit {
    pub(super) fn new(mut definitions: Definitions, code: String, platform: Platform) -> Self {
        let whole = format!("{}{code}", definitions.texts());
        let support = super::support::definitions(&whole, &definitions, platform);
        definitions.extend(support);
        Self {
            platform,
            definitions,
            globals: Uses::default(),
            prototype: None,
            before: String::new(),
            code,
            after: String::new(),
            origins: None,
            segment_bases: Vec::new(),
            inline_functions: Vec::new(),
            commented: Vec::new(),
        }
    }

    /// Notes what declares the function `name`, which `heading` opens.
    pub(super) fn declared_by<'a>(
        &mut self,
        name: String,
        heading: &str,
        ret: &CType,
        params: impl IntoIterator<Item = &'a CType>,
    ) {
        let signature = heading.trim_end().trim_end_matches(" {");
        let prototype = Definition::helper(format!("{signature};"))
            .holding([ret])
            .taking(params);
        self.prototype = Some((name, prototype));
    }

    /// Puts `comments` before the function.
    pub fn comment(&mut self, comments: &str) {
        self.before.insert_str(0, comments);
    }

    /// Adds the declarations of the project the function is printed for.
    pub fn declare(&mut self, declarations: &str) {
        self.definitions.add(Definition::project(declarations));
    }

    /// Whether what the function needs defines `struct tag` or `union tag`.
    #[must_use]
    pub fn defines(&self, tag: &str) -> bool {
        self.definitions.defines(tag)
    }

    /// The function as it compiles on its own.
    #[must_use]
    pub fn code(&self) -> String {
        join([self])
    }

    #[must_use]
    pub fn rendered(self) -> Rendered {
        Rendered {
            code: self.code(),
            segment_bases: self.segment_bases,
            inline_functions: self.inline_functions,
        }
    }
}

/// The program `units` make up, each thing they need declared once before them.
#[must_use]
pub fn join<'u>(units: impl IntoIterator<Item = &'u Unit>) -> String {
    let units: Vec<&Unit> = units.into_iter().collect();
    let Some(first) = units.first() else {
        return String::new();
    };
    let globals = Shared::of(units.iter().map(|unit| (&unit.globals, unit.code.as_str())));
    let mut definitions = Definitions::default();
    let mut prototypes = FxHashMap::default();
    let mut code = String::with_capacity(units.iter().map(|unit| unit.code.len()).sum());
    for unit in &units {
        code.push_str(&unit.before);
        let written = globals.written(&unit.globals, &unit.code);
        match &unit.origins {
            Some(origins) => code.push_str(&super::lines::with_addresses(&written, origins)),
            None => code.push_str(&written),
        }
        code.push_str(&unit.after);
        definitions.join(&unit.definitions);
        if let Some((name, prototype)) = &unit.prototype {
            prototypes.insert(name.as_str(), prototype);
        }
    }
    definitions.extend(globals.into_declarations());
    definitions.declare_as(&prototypes);
    let support = super::prelude::section(&format!(
        "{}{}",
        super::prelude::platform_mark(first.platform),
        definitions.print(first.platform)
    ));
    super::prelude::conform(&support, &code)
}
