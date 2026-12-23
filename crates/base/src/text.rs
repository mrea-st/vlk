//! Names and other text of a file, as it is shown.

use std::borrow::Cow;

/// `text` with its control characters written out: the text of a file must not give the
/// terminal commands or break the line it stands in.
#[must_use]
pub fn visible(text: &str) -> Cow<'_, str> {
    if !text.contains(char::is_control) {
        return text.into();
    }
    let mut shown = String::with_capacity(text.len());
    for character in text.chars() {
        match character {
            '\n' => shown.push_str("\\n"),
            '\r' => shown.push_str("\\r"),
            '\t' => shown.push_str("\\t"),
            character if character.is_control() => {
                shown.push_str(&format!("\\u{{{:x}}}", u32::from(character)));
            }
            character => shown.push(character),
        }
    }
    shown.into()
}

/// `text` as a C comment can hold it.
#[must_use]
pub fn in_comment(text: &str) -> String {
    visible(text).replace("*/", "* /")
}

#[cfg(test)]
mod tests;
