use std::collections::BTreeMap;

/// Maps one-based lines of pseudo-C to the hexadecimal addresses in their comments.
/// Strings, character literals and comments with other contents or without code before them
/// are excluded.
#[must_use]
pub fn instruction_addresses(code: &str) -> BTreeMap<usize, Vec<String>> {
    let bytes = code.as_bytes();
    let mut result: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut position = 0;
    let mut line = 1;
    while position < bytes.len() {
        match bytes[position] {
            b'\n' => line += 1,
            quote @ (b'"' | b'\'') => {
                position += 1;
                while position < bytes.len() {
                    match bytes[position] {
                        b'\\' => {
                            if bytes.get(position + 1) == Some(&b'\n') {
                                line += 1;
                            }
                            position = position.saturating_add(1);
                        }
                        byte if byte == quote => break,
                        b'\n' => line += 1,
                        _ => {}
                    }
                    position = position.saturating_add(1);
                }
            }
            b'/' if bytes.get(position + 1) == Some(&b'/') => {
                while position < bytes.len() && bytes[position] != b'\n' {
                    position += 1;
                }
                continue;
            }
            b'/' if bytes.get(position + 1) == Some(&b'*') => {
                let start = position + 2;
                let comment_line = line;
                let before = code[..position].rsplit('\n').next();
                let follows = before.is_some_and(|before| !before.trim().is_empty());
                position = start;
                while position < bytes.len()
                    && !(bytes[position] == b'*' && bytes.get(position + 1) == Some(&b'/'))
                {
                    if bytes[position] == b'\n' {
                        line += 1;
                    }
                    position += 1;
                }
                if follows
                    && let Some(digits) = code[start..position]
                        .strip_prefix(" 0x")
                        .and_then(|text| text.strip_suffix(' '))
                    && !digits.is_empty()
                    && digits.bytes().all(|byte| byte.is_ascii_hexdigit())
                    && let Ok(address) = u64::from_str_radix(digits, 16)
                {
                    let addresses = result.entry(comment_line).or_default();
                    let address = format!("0x{address:x}");
                    if !addresses.contains(&address) {
                        addresses.push(address);
                    }
                }
                position = position.saturating_add(1);
            }
            _ => {}
        }
        position = position.saturating_add(1);
    }
    result
}

#[cfg(test)]
mod tests;
