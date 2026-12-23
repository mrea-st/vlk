//! Whether relations between the blocks satisfy Horn clauses, asked of z3 without its Horn
//! engine. The engine's relations are taken only where a cycle of the blocks needs them. Any
//! other is what its own clauses say of the relations before it, so that these hold as it is
//! defined; the engine writes such a relation with quantifiers z3 then cannot decide.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Skolemizes and drops the equations first: with quantifiers left, z3 works on arrays by
/// slower rules.
const CHECK: &str = "(check-sat-using (then nnf der simplify propagate-values solve-eqs \
    (or-else (then split-clause simplify propagate-values solve-eqs smt) smt)))";

struct Clause<'a> {
    text: &'a str,
    /// The variables, what the clause asks for, and what then holds; none for a clause of
    /// another form.
    parts: Option<(&'a str, Vec<&'a str>, &'a str)>,
    /// The relations it names.
    names: BTreeSet<&'a str>,
}

impl<'a> Clause<'a> {
    fn of(text: &'a str, relations: &BTreeMap<&str, Vec<&str>>) -> Self {
        let parts = || {
            let ["forall", variables, mut head] = elements(text)?[..] else {
                return None;
            };
            let mut body = Vec::new();
            while head.starts_with("(=> ") {
                let [_, asked, then] = elements(head)?[..] else {
                    return None;
                };
                body.push(asked);
                head = then;
            }
            (head == "false" || relations.contains_key(name(head)))
                .then_some((variables, body, head))
        };
        Self {
            text,
            parts: parts(),
            names: words(text)
                .filter(|word| relations.contains_key(word))
                .collect(),
        }
    }

    /// The relation the clause says something of.
    fn head(&self) -> Option<&'a str> {
        let (_, _, head) = self.parts.as_ref()?;
        (*head != "false").then(|| name(head))
    }

    /// The relations it asks for.
    fn asked(&self) -> BTreeSet<&'a str> {
        let (_, body, _) = self.parts.as_ref().expect("a clause of the known form");
        let asked: BTreeSet<&str> = body.iter().flat_map(|asked| words(asked)).collect();
        self.names.intersection(&asked).copied().collect()
    }
}

/// For each of `clauses` that does not hold as the relations are defined, a query for values
/// that break it; none where the clauses or the relations of `model` have another form than
/// expected.
pub(in crate::product) fn broken(clauses: &str, model: &str, rlimit: u64) -> Option<String> {
    let mut given = BTreeMap::new();
    for relation in commands(model.trim().strip_prefix('(')?.strip_suffix(')')?)? {
        let name = relation.strip_prefix("(define-fun ")?.split(' ').next()?;
        given.insert(name, relation);
    }
    let mut defined = String::new();
    let mut relations = BTreeMap::new();
    let mut asserted = Vec::new();
    for command in commands(clauses)? {
        if let Some(clause) = command.strip_prefix("(assert ") {
            asserted.push(clause.strip_suffix(')')?);
        } else if command.starts_with("(define-fun ") {
            writeln!(defined, "{command}").expect("writing to a String");
        } else if command.starts_with("(declare-fun ") {
            let [_, name, sorts, _] = elements(command)?[..] else {
                return None;
            };
            relations.insert(name, elements(sorts)?);
        } else if !["(set-logic ", "(check-sat)"]
            .iter()
            .any(|known| command.starts_with(known))
        {
            return None;
        }
    }
    if asserted.is_empty() {
        return None;
    }
    let asserted: Vec<Clause> = asserted
        .into_iter()
        .map(|clause| Clause::of(clause, &relations))
        .collect();
    let (taken, order) = split(&asserted, &relations, &given)?;
    for relation in &taken {
        writeln!(defined, "{}", given[relation]).expect("writing to a String");
    }
    for relation in order {
        let parameters: String = relations[relation]
            .iter()
            .enumerate()
            .map(|(at, sort)| format!("(p!{at} {sort})"))
            .collect();
        let mut ways = String::new();
        for clause in &asserted {
            if clause.head() != Some(relation) {
                continue;
            }
            let (variables, body, head) = clause.parts.as_ref()?;
            let values = if head.starts_with('(') {
                elements(head)?.split_off(1)
            } else {
                Vec::new()
            };
            let equal: String = values
                .iter()
                .enumerate()
                .map(|(at, value)| format!(" (= p!{at} {value})"))
                .collect();
            write!(
                ways,
                " (exists {variables} (and true {}{equal}))",
                body.join(" ")
            )
            .expect("writing to a String");
        }
        writeln!(
            defined,
            "(define-fun {relation} ({parameters}) Bool (or false{ways}))"
        )
        .expect("writing to a String");
    }
    let mut query = String::new();
    for clause in &asserted {
        if clause.head().is_some_and(|head| !taken.contains(head)) {
            continue;
        }
        writeln!(
            query,
            "(reset)\n(set-option :rlimit {rlimit})\n{defined}(assert (not {}))\n{CHECK}",
            clause.text
        )
        .expect("writing to a String");
    }
    Some(query)
}

/// The relations to take as `given`, those that cut every cycle and those a clause of an
/// unknown form names, and the others in an order in which each comes after what it is
/// defined by. The shortest without a quantifier cut first.
fn split<'a>(
    clauses: &[Clause<'a>],
    relations: &BTreeMap<&'a str, Vec<&'a str>>,
    given: &BTreeMap<&'a str, &'a str>,
) -> Option<(BTreeSet<&'a str>, Vec<&'a str>)> {
    let mut taken: BTreeSet<&str> = clauses
        .iter()
        .filter(|clause| clause.parts.is_none())
        .flat_map(|clause| clause.names.iter().copied())
        .collect();
    let mut asked: BTreeMap<&str, BTreeSet<&str>> = relations
        .keys()
        .map(|name| (*name, BTreeSet::new()))
        .collect();
    for clause in clauses {
        if let Some(head) = clause.head() {
            asked.get_mut(head)?.extend(clause.asked());
        }
    }
    let mut order = Vec::new();
    loop {
        let known = order.len();
        for (&relation, asked) in &asked {
            let ready = |name: &&str| taken.contains(name) || order.contains(name);
            if !taken.contains(relation) && !order.contains(&relation) && asked.iter().all(ready) {
                order.push(relation);
            }
        }
        if order.len() + taken.len() == relations.len() {
            break;
        }
        if order.len() > known {
            continue;
        }
        let left: BTreeMap<&str, BTreeSet<&str>> = asked
            .iter()
            .filter(|(name, _)| !taken.contains(*name) && !order.contains(name))
            .map(|(name, asked)| (*name, asked.clone()))
            .collect();
        let cut = left
            .keys()
            .copied()
            .filter(|name| cyclic(name, &left))
            .min_by_key(|name| {
                let text = given.get(name).copied().unwrap_or_default();
                let quantified = ["(exists ", "(forall "].iter().any(|it| text.contains(it));
                (text.is_empty(), quantified, text.len())
            })?;
        taken.insert(cut);
    }
    taken
        .iter()
        .all(|name| given.contains_key(name))
        .then_some((taken, order))
}

/// Whether `relation` is asked for, through others too, by what says something of it.
fn cyclic(relation: &str, asked: &BTreeMap<&str, BTreeSet<&str>>) -> bool {
    let mut seen = BTreeSet::new();
    let mut pending = vec![relation];
    while let Some(name) = pending.pop() {
        for &next in asked.get(name).into_iter().flatten() {
            if next == relation {
                return true;
            }
            if seen.insert(next) {
                pending.push(next);
            }
        }
    }
    false
}

/// The words of `text`, which parentheses and spaces divide.
fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| c.is_ascii_whitespace() || c == '(' || c == ')')
        .filter(|word| !word.is_empty())
}

/// What the relation of `head`, applied to values or alone, is called.
fn name(head: &str) -> &str {
    words(head).next().unwrap_or_default()
}

/// The elements of the list `text`.
fn elements(text: &str) -> Option<Vec<&str>> {
    let mut rest = text.strip_prefix('(')?.strip_suffix(')')?.trim_start();
    let mut elements = Vec::new();
    while !rest.is_empty() {
        let end = if rest.starts_with('(') {
            let mut depth = 0_usize;
            rest.bytes().position(|byte| {
                match byte {
                    b'(' => depth += 1,
                    b')' => depth -= 1,
                    _ => {}
                }
                depth == 0
            })? + 1
        } else {
            rest.find(|c: char| c.is_ascii_whitespace() || c == '(')
                .unwrap_or(rest.len())
        };
        elements.push(&rest[..end]);
        rest = rest[end..].trim_start();
    }
    Some(elements)
}

/// The commands of `text`, by their parentheses.
fn commands(text: &str) -> Option<Vec<&str>> {
    let mut commands = Vec::new();
    let (mut depth, mut start) = (0_usize, 0);
    for (at, byte) in text.bytes().enumerate() {
        match byte {
            b'(' => {
                if depth == 0 {
                    start = at;
                }
                depth += 1;
            }
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    commands.push(&text[start..=at]);
                }
            }
            _ if depth == 0 && !byte.is_ascii_whitespace() => return None,
            _ => {}
        }
    }
    (depth == 0).then_some(commands)
}
