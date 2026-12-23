//! Stack pointer adjustments left in the printed body.

use super::lines::Body;

pub(super) fn drop_unused_adjustments(body: &mut Body, name: &str) {
    let search = super::variables::WordSearch::new(name);
    let adjustment = |line: &str| {
        let words: Vec<_> = line.split_whitespace().collect();
        let ([dest, "=", source, "+" | "-", delta] | [dest @ source, "+=" | "-=", delta]) =
            words.as_slice()
        else {
            return false;
        };
        let constant =
            delta
                .strip_suffix(';')
                .is_some_and(|delta| match delta.strip_prefix("0x") {
                    Some(hex) => u64::from_str_radix(hex, 16).is_ok(),
                    None => delta.parse::<u64>().is_ok(),
                });
        *dest == name && *source == name && constant
    };
    if body
        .lines
        .iter()
        .all(|line| !search.contains(&line.text) || adjustment(&line.text))
    {
        body.lines.retain(|line| !adjustment(&line.text));
    }
}
