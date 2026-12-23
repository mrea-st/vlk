use super::lines::{Body, Line};
use rustc_hash::FxHashMap;

pub(super) enum Placement {
    Assignments,
    Scoped,
}

/// Declare locals at their first assignment when all uses remain in its scope.
pub(super) fn fold(
    declarations: &mut String,
    body: &mut Body,
    candidates: impl Iterator<Item = (String, String)>,
    placement: Placement,
) {
    let candidates: FxHashMap<_, _> = candidates.collect();
    let lines = &body.lines;
    let mut scopes = Vec::with_capacity(lines.len());
    let mut stack = Vec::new();
    let mut labels = FxHashMap::default();
    let mut jumps = Vec::new();
    let mut cases = Vec::new();
    // The lines each word is on.
    let mut words: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
    for (position, line) in lines.iter().enumerate() {
        let text = line.text.as_str();
        for word in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            let at = words.entry(word).or_default();
            if at.last() != Some(&position) {
                at.push(position);
            }
        }
        if text.starts_with("case ") || text == "default:" {
            cases.push(position);
        }
        if text.starts_with('}') {
            stack.pop();
        }
        scopes.push(stack.clone());
        if let Some(label) = text.strip_suffix(':') {
            labels.insert(label, position);
        }
        for (at, _) in text.match_indices("goto ") {
            let name = text[at + 5..].split(';').next().unwrap_or("");
            jumps.push((position, name));
        }
        if text.ends_with('{') {
            stack.push(position);
        }
    }
    let mut replacements = Vec::new();
    for (name, declaration) in candidates {
        let search = super::variables::WordSearch::new(&name);
        let Some((&position, later)) = words
            .get(name.as_str())
            .and_then(|mentioned| mentioned.split_first())
        else {
            continue;
        };
        let line = lines[position].text.as_str();
        let for_initializer = if matches!(placement, Placement::Scoped)
            && line.ends_with('{')
            && line.matches(';').count() == 2
        {
            line.strip_prefix("for (")
                .and_then(|header| header.split_once(';'))
        } else {
            None
        };
        let assignment = for_initializer.map_or(line, |(init, _)| init);
        let Some(value) = assignment.strip_prefix(&format!("{name} = ")) else {
            continue;
        };
        let terminated = for_initializer.is_some()
            || line.ends_with(';')
            || (matches!(placement, Placement::Scoped)
                && line
                    .split_once("; /*")
                    .is_some_and(|(_, comment)| comment.ends_with("*/")));
        if !terminated || search.contains(value) {
            continue;
        }
        if matches!(placement, Placement::Assignments) {
            // Score exit merging with the existing assignment placement rules.
            let depth = lines[position].depth;
            let after_label = lines[..position]
                .iter()
                .rev()
                .find(|line| !line.text.is_empty() && !line.text.starts_with("/*"))
                .is_some_and(|line| line.text.ends_with(':'));
            if depth == 0
                || after_label
                || (depth != 1 && !scoped_uses(&lines[position + 1..], depth, &search))
            {
                continue;
            }
        } else {
            let mut scope = scopes[position].clone();
            if for_initializer.is_some() {
                scope.push(position);
            }
            let scope = &scope;
            // An escaped pointer can keep the object live beyond a nested block.
            let address = format!("&{name}");
            if !scope.is_empty()
                && later.iter().chain([&position]).any(|&mentioned| {
                    let line = lines[mentioned].text.as_str();
                    line.match_indices(&address).any(|(at, value)| {
                        let tail = &line[at + value.len()..];
                        !tail.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
                            && !tail.starts_with("->")
                            && !tail.starts_with('[')
                    })
                })
            {
                continue;
            }
            if later.iter().any(|&at| !scopes[at].starts_with(scope)) {
                continue;
            }
            let last_use = later.last().copied().unwrap_or(position);
            // A switch dispatch or a goto must not bypass the initializer.
            if cases
                .iter()
                .any(|&at| position < at && at <= last_use && scopes[at] == *scope)
                || jumps.iter().any(|(source, target)| {
                    labels.get(target).is_some_and(|target| {
                        *target >= position
                            && scopes[*target].starts_with(scope)
                            && (*source < position || !scopes[*source].starts_with(scope))
                    })
                })
            {
                continue;
            }
        }
        let old = format!("    {declaration};\n");
        let Some(at) = declarations.find(&old) else {
            continue;
        };
        if search.contains(&declarations[..at]) || search.contains(&declarations[at + old.len()..])
        {
            continue;
        }
        declarations.replace_range(at..at + old.len(), "");
        if for_initializer.is_none() && position > 0 && lines[position - 1].text.ends_with(':') {
            replacements.push((position - 1, format!("{};", lines[position - 1].text)));
        }
        let initialized = match for_initializer {
            Some((_, rest)) => format!("for ({declaration} = {value};{rest}"),
            None => format!("{declaration} = {value}"),
        };
        replacements.push((position, initialized));
    }
    for (position, text) in replacements {
        body.lines[position].text = text;
    }
}

// A less-indented line bounds the scope conservatively, including case labels.
fn scoped_uses(lines: &[Line], depth: usize, search: &super::variables::WordSearch<'_>) -> bool {
    for (at, line) in lines.iter().enumerate() {
        let text = line.text.as_str();
        if !text.is_empty() && !text.starts_with("/*") && line.depth < depth {
            return !lines[at..].iter().any(|line| search.contains(&line.text));
        }
        if text.ends_with(':') || (text.contains('&') && search.contains(text)) {
            return false;
        }
    }
    true
}

/// Removes constant assignments to scalar locals whose values and addresses are unused.
pub(super) fn drop_unused_constants(body: &mut Body, names: impl Iterator<Item = String>) {
    for name in names {
        let search = super::variables::WordSearch::new(&name);
        let prefix = format!("{name} = ");
        let unused = body
            .lines
            .iter()
            .map(|line| line.text.as_str())
            .filter(|line| search.contains(line))
            .all(|line| {
                let Some(value) = line
                    .strip_prefix(&prefix)
                    .and_then(|value| value.strip_suffix(';'))
                else {
                    return false;
                };
                let value = value.trim_end_matches(['U', 'L']).trim_start_matches('-');
                match value.strip_prefix("0x") {
                    Some(hex) => {
                        !hex.is_empty() && hex.bytes().all(|byte| byte.is_ascii_hexdigit())
                    }
                    None => !value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit()),
                }
            });
        if unused {
            body.lines
                .retain(|line| !super::function::code_mentions(&line.text, &name));
        }
    }
}

#[cfg(test)]
mod tests;
