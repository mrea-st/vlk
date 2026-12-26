use super::function::declarations::Declaration;
use super::function::mentioned_names;
use super::lines::{Body, Code, Line};
use super::variables::{Mentions, mentions};
use rustc_hash::{FxHashMap, FxHashSet};

/// The blocks around each line, by the lines that open them.
struct Scopes(Vec<Vec<usize>>);

impl Scopes {
    fn of<'t>(lines: impl ExactSizeIterator<Item = &'t str>) -> Self {
        let mut open = Vec::new();
        let mut scopes = Vec::with_capacity(lines.len());
        for (position, text) in lines.enumerate() {
            if text.starts_with('}') {
                open.pop();
            }
            scopes.push(open.clone());
            if text.ends_with('{') {
                open.push(position);
            }
        }
        Self(scopes)
    }

    fn within(&self, position: usize, scope: &[usize]) -> bool {
        self.0[position].starts_with(scope)
    }
}

/// Declares variables at their first assignment when all uses remain in its scope.
pub(super) fn fold(declarations: &mut Vec<Declaration>, body: &mut Body) {
    let lines = &body.lines;
    let texts: Vec<_> = lines.iter().map(|line| line.code.text()).collect();
    let scopes = Scopes::of(texts.iter().map(AsRef::as_ref));
    // The lines each variable is on.
    let variables = declarations
        .iter()
        .filter_map(|declaration| match declaration {
            Declaration::Variable { name, .. } => Some((name.as_str(), Vec::new())),
            _ => None,
        });
    let mut names: FxHashMap<&str, Vec<usize>> = variables.collect();
    let mut labels = FxHashMap::default();
    let mut jumps = Vec::new();
    let mut cases = Vec::new();
    for (position, (line, text)) in lines.iter().zip(&texts).enumerate() {
        for name in mentioned_names(text) {
            if let Some(at) = names.get_mut(name)
                && at.last() != Some(&position)
            {
                at.push(position);
            }
        }
        match line.code {
            Code::Case(_) => cases.push(position),
            Code::Label(address) => {
                labels.insert(address, position);
            }
            _ => {}
        }
        jumps.extend(line.jumps.iter().map(|target| (position, *target)));
    }
    // The declarations each name is in.
    let mut declared_in: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
    for (at, declaration) in declarations.iter().enumerate() {
        for name in mentioned_names(declaration.text()) {
            declared_in.entry(name).or_default().push(at);
        }
    }
    let mut placed = FxHashMap::default();
    for (declared, declaration) in declarations.iter().enumerate() {
        let Declaration::Variable { name, .. } = declaration else {
            continue;
        };
        let Some((&position, later)) = names
            .get(name.as_str())
            .and_then(|mentioned| mentioned.split_first())
        else {
            continue;
        };
        let (assignment, looped) = match &lines[position].code {
            Code::Assignment(assignment, _) => (assignment, false),
            Code::For { init, .. } => (init, true),
            _ => continue,
        };
        if assignment.target != *name
            || assignment.operator.is_some()
            || mentions(&assignment.value.text, name)
        {
            continue;
        }
        let mut scope = scopes.0[position].clone();
        if looped {
            scope.push(position);
        }
        // An escaped pointer can keep the object live beyond a nested block.
        let address = format!("&{name}");
        let escapes = |text: &str| {
            text.match_indices(&address).any(|(at, _)| {
                let tail = &text[at + address.len()..];
                !tail.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
                    && !tail.starts_with("->")
                    && !tail.starts_with('[')
            })
        };
        if !scope.is_empty()
            && later
                .iter()
                .chain([&position])
                .any(|&mentioned| escapes(&texts[mentioned]))
        {
            continue;
        }
        if later.iter().any(|&at| !scopes.within(at, &scope)) {
            continue;
        }
        let last_use = later.last().copied().unwrap_or(position);
        // A switch dispatch or a goto must not bypass the initializer.
        if cases
            .iter()
            .any(|&at| position < at && at <= last_use && scopes.0[at] == scope)
            || jumps.iter().any(|(source, target)| {
                labels.get(target).is_some_and(|&target| {
                    target >= position
                        && scopes.within(target, &scope)
                        && (*source < position || !scopes.within(*source, &scope))
                })
            })
        {
            continue;
        }
        if declared_in
            .get(name.as_str())
            .is_some_and(|at| at.iter().any(|other| *other != declared))
        {
            continue;
        }
        placed.insert(position, declared);
    }
    drop(texts);
    for (position, declared) in &placed {
        let declaration = declarations[*declared].text();
        let (before, line) = body.lines.split_at_mut(*position);
        let code = &mut line[0].code;
        let looped = matches!(code, Code::For { .. });
        if let Code::Assignment(assignment, _)
        | Code::For {
            init: assignment, ..
        } = code
        {
            assignment.target = declaration.to_owned();
            if let Some(value) = assignment
                .value
                .text
                .strip_prefix(super::vector_values::WHOLE)
            {
                assignment.value.text = value.to_owned();
            }
        }
        // C before C23 has no label before a declaration.
        if !looped
            && let Some(Line {
                code: code @ (Code::Label(_) | Code::Case(_)),
                ..
            }) = before.last_mut()
        {
            *code = format!("{};", code.text()).into();
        }
    }
    let placed: FxHashSet<usize> = placed.into_values().collect();
    let mut position = 0;
    declarations.retain(|_| {
        position += 1;
        !placed.contains(&(position - 1))
    });
}

/// Removes constant assignments to scalar locals whose values and addresses are unused.
pub(super) fn drop_unused_constants(body: &mut Body, names: impl Iterator<Item = String>) {
    let names: FxHashSet<String> = names.collect();
    let assigned = |line: &Line| match &line.code {
        Code::Assignment(assignment, comment)
            if assignment.operator.is_none()
                && assignment.value.is_constant()
                && comment.is_empty()
                && names.contains(&assignment.target) =>
        {
            Some(assignment.target.clone())
        }
        _ => None,
    };
    let mut unused = FxHashSet::default();
    let mut rest = String::new();
    for line in &body.lines {
        match assigned(line) {
            Some(name) => {
                unused.insert(name);
            }
            None => {
                rest.push_str(&line.code.text());
                rest.push('\n');
            }
        }
    }
    let mentions = Mentions::new(&rest);
    unused.retain(|name| !mentions.contains(name));
    if !unused.is_empty() {
        body.lines
            .retain(|line| assigned(line).is_none_or(|name| !unused.contains(&name)));
    }
}

#[cfg(test)]
mod tests;
