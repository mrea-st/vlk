//! Names and other text of a file, as it is shown.

use std::borrow::Cow;
use std::collections::BTreeSet;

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

/// Whether the characters past ASCII are of one script, as those of other data read as text
/// seldom are. Punctuation and symbols go with any.
pub fn one_script(text: &str) -> bool {
    let scripts = text.chars().filter_map(|c| match c {
        '\0'..='\u{7f}' | '\u{2000}'..='\u{2bff}' | '\u{1f000}'.. => None,
        '\u{80}'..='\u{36f}' | '\u{1e00}'..='\u{1eff}' => Some(0),
        '\u{370}'..='\u{3ff}' | '\u{1f00}'..='\u{1fff}' => Some(1),
        '\u{2e80}'..='\u{ffff}' => Some(2),
        _ => Some(3 + (u32::from(c) >> 8)),
    });
    scripts.collect::<BTreeSet<u32>>().len() <= 1
}

/// Whether text that was read as UTF-16 is text and not other data: it is of one script, and has no
/// characters for private use and none of the ideographs that small numbers read as.
pub fn reads_as_wide(text: &str) -> bool {
    one_script(text)
        && !text.chars().any(|c| {
            matches!(c, '\u{3400}'..='\u{4dbf}' | '\u{d7a4}'..='\u{f8ff}' | '\u{fff0}'..='\u{ffff}')
        })
}

#[cfg(test)]
mod tests;
