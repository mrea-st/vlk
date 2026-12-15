use std::collections::BTreeMap;

pub(super) fn summary_returns(body: &str, ir: &vlk_ir::ir::FunctionIr) -> String {
    let mut at = None;
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if !matches!(stmt, vlk_ir::ir::Stmt::Ret { .. }) {
            continue;
        }
        let Some(origin) = stmt.origin() else {
            return body.to_owned();
        };
        if at.is_some_and(|at| at != origin) {
            return body.to_owned();
        }
        at = Some(origin);
    }
    let mut out = String::with_capacity(body.len());
    for line in body.lines() {
        out.push_str(line);
        out.push('\n');
        if line.trim_start().starts_with("return ") {
            append(&mut out, at, true);
        }
    }
    out
}

/// Maps one-based lines of pseudo-C to the hexadecimal addresses in their comments.
/// Strings, character literals and comments with other contents are excluded.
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
                position = start;
                while position < bytes.len()
                    && !(bytes[position] == b'*' && bytes.get(position + 1) == Some(&b'/'))
                {
                    if bytes[position] == b'\n' {
                        line += 1;
                    }
                    position += 1;
                }
                if let Some(digits) = code[start..position]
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

// Text rewrites must see ordinary C. A line keeps an origin when the annotated
// render has it unchanged: the k-th of the lines with its text takes the k-th
// origin when both renders have as many of them, and otherwise the origin they
// all share, if they share one.
pub(super) fn reconcile(plain: &str, annotated: &str) -> String {
    let mut lines = plain.lines();
    let unchanged = annotated
        .lines()
        .all(|line| lines.next() == Some(line_origin(line).0))
        && lines.next().is_none();
    if unchanged {
        return annotated.to_owned();
    }
    let mut origins: BTreeMap<&str, Vec<Option<u64>>> = BTreeMap::new();
    for line in annotated.lines() {
        let (text, at) = line_origin(line);
        origins.entry(text.trim()).or_default().push(at);
    }
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for line in plain.lines() {
        *counts.entry(line.trim()).or_default() += 1;
    }
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    let mut out = String::with_capacity(plain.len());
    for line in plain.lines() {
        out.push_str(line);
        out.push('\n');
        let text = line.trim();
        let index = seen.entry(text).or_default();
        let at = origins.get(text).and_then(|all| {
            if all.len() == counts[text] {
                all[*index]
            } else {
                all.iter()
                    .all(|at| *at == all[0])
                    .then_some(all[0])
                    .flatten()
            }
        });
        *index += 1;
        append(&mut out, at, true);
    }
    out
}

#[inline]
pub(super) fn append(out: &mut String, address: Option<u64>, enabled: bool) {
    let Some(address) = address.filter(|_| enabled) else {
        return;
    };
    if out.ends_with('\n') {
        out.pop();
        out.push_str(&format!(" /* 0x{address:x} */\n"));
    }
}

fn split(line: &str) -> Option<(&str, &str)> {
    let Some((code, address)) = line.rsplit_once(" /* 0x") else {
        return None;
    };
    let Some(digits) = address.strip_suffix(" */") else {
        return None;
    };
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return None;
    }
    Some((code, address))
}

pub(super) fn line_origin(line: &str) -> (&str, Option<u64>) {
    let line = line.trim_end_matches('\n');
    match split(line) {
        Some((code, address)) => {
            let digits = address
                .strip_suffix(" */")
                .expect("split checks the suffix");
            (code, u64::from_str_radix(digits, 16).ok())
        }
        None => (line, None),
    }
}

pub(super) fn align(code: &str) -> String {
    let mut column = 0;
    for line in code.lines() {
        if let Some((text, address)) = split(line)
            && text.len().saturating_add(address.len()).saturating_add(6) <= 100
        {
            column = column.max(text.len());
        }
    }
    let mut out = String::with_capacity(code.len());
    for line in code.lines() {
        match split(line) {
            Some((text, address)) => {
                out.push_str(text);
                let padding = if column.saturating_add(address.len()).saturating_add(6) <= 100 {
                    column.saturating_sub(text.len())
                } else {
                    0
                };
                for _ in 0..padding {
                    out.push(' ');
                }
                out.push_str(" /* 0x");
                out.push_str(address);
            }
            None => out.push_str(line),
        }
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests;
