//! The parts a printed function is joined from.

use vlk_prototypes::prototypes::headers::Platform;

mod definition;

pub(super) use definition::{Definition, Definitions};

/// `code` after `definitions` and what else it needs to compile on its own.
pub(super) fn standalone(mut definitions: Definitions, code: &str, platform: Platform) -> String {
    let whole = format!("{}{code}", definitions.texts());
    let support = super::support::definitions(&whole, &definitions, platform);
    definitions.extend(support);
    let support = super::prelude::section(&format!(
        "{}{}",
        super::prelude::platform_mark(platform),
        definitions.print(platform)
    ));
    super::prelude::conform(&support, code)
}
