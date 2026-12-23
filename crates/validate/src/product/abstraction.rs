//! Floating-point arithmetic yielding a bit-vector or truth value, and products or
//! quotients of non-constants, become unknown functions: a proof of the abstracted query
//! is one of the query, and its models serve only to drop invariant candidates.

use rustc_hash::FxHashMap;
use std::cell::RefCell;

use crate::integer::{Sexp, parse, print};

/// Operations that take floating-point values to a bit-vector or a truth
/// value; `fp.to_sbv` and `fp.to_ubv` are indexed ones.
const CROSSING: [&str; 13] = [
    "fp.to_ieee_bv",
    "fp.isNaN",
    "fp.lt",
    "fp.leq",
    "fp.gt",
    "fp.geq",
    "fp.eq",
    "fp.isZero",
    "fp.isInfinite",
    "fp.isNegative",
    "fp.isPositive",
    "fp.isNormal",
    "fp.isSubnormal",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sort {
    Bool,
    Bits(u32),
    /// Memory, or anything else the abstraction passes by.
    Other,
}

#[derive(Default)]
struct Abstraction {
    symbols: FxHashMap<String, Sort>,
    scopes: RefCell<Vec<FxHashMap<String, Sort>>>,
    functions: FxHashMap<(String, Vec<u32>), (String, Sort)>,
    order: Vec<(String, Vec<u32>, Sort)>,
    /// Whether products and quotients by a constant are abstracted too.
    every: bool,
    /// Whether one was.
    by_constant: bool,
    /// The terms the query holds equal to a constant, as printed, with that constant.
    stated: FxHashMap<String, Sexp>,
}

/// `query` with its slow computations abstracted, or none when it has none
/// or a form the abstraction does not know.
pub(super) fn abstracted(query: &str) -> Option<String> {
    abstract_query(query, false)
}

/// `query` with every product and quotient abstracted, those by a constant
/// too, the constant an argument of the unknown function: enough when two
/// sides compute the same product and differ in how they come by an operand.
/// Without the products left to compute, the proof is one of equal operands alone.
/// None when the query has no product or quotient by a constant.
pub(super) fn abstracted_wholly(query: &str) -> Option<String> {
    abstract_query(query, true)
}

/// `query` with each product by a power of two written as the left shift it is, which the
/// solver simplifies to the low bits of what is shifted, and those to the low bits of the
/// terms of a sum.
pub(super) fn shifting(query: &str) -> String {
    let mut out = String::with_capacity(query.len());
    let mut open = Vec::new();
    for c in query.chars() {
        if c == '(' {
            open.push(out.len());
        }
        out.push(c);
        if c == ')'
            && let Some(start) = open.pop()
            && let Some(product) = out[start..].strip_prefix("(bvmul ")
            && let Some((operand, factor)) = product.rsplit_once(" (_ bv")
            && let Some((value, width)) = factor
                .strip_suffix("))")
                .and_then(|factor| factor.split_once(' '))
            && let Ok(value) = value.parse::<u64>()
            && value.is_power_of_two()
            && width.bytes().all(|digit| digit.is_ascii_digit())
        {
            let shift = format!("(bvshl {operand} (_ bv{} {width}))", value.trailing_zeros());
            out.replace_range(start.., &shift);
        }
    }
    out
}

fn abstract_query(query: &str, every: bool) -> Option<String> {
    if !["(fp.", "(bvmul", "div ", "rem ", "(bvsmod"]
        .iter()
        .any(|operation| query.contains(operation))
    {
        return None;
    }
    let commands = parse(query)?;
    let mut abstraction = Abstraction {
        every,
        stated: stated(&commands),
        ..Abstraction::default()
    };
    let mut options = Vec::new();
    let mut rest = Vec::new();
    for command in &commands {
        let Sexp::List(items) = command else {
            return None;
        };
        let [Sexp::Atom(keyword), ..] = items.as_slice() else {
            return None;
        };
        match (keyword.as_str(), &items[1..]) {
            ("set-option", _) => options.push(print(command)),
            ("declare-const", [Sexp::Atom(name), sort])
            | ("declare-fun", [Sexp::Atom(name), Sexp::List(_), sort]) => {
                abstraction.symbols.insert(name.clone(), declared(sort));
                rest.push(print(command));
            }
            ("define-fun", [Sexp::Atom(name), Sexp::List(parameters), sort, body])
                if parameters.is_empty() =>
            {
                let body = abstraction.term(body)?;
                abstraction.symbols.insert(name.clone(), declared(sort));
                rest.push(format!(
                    "(define-fun {name} () {} {})",
                    print(sort),
                    print(&body)
                ));
            }
            ("assert", [term]) => {
                rest.push(format!("(assert {})", print(&abstraction.term(term)?)));
            }
            _ => return None,
        }
    }
    if abstraction.order.is_empty() || (every && !abstraction.by_constant) {
        return None;
    }
    let mut text = options.join("\n");
    for (name, widths, result) in &abstraction.order {
        let arguments: Vec<String> = widths
            .iter()
            .map(|width| format!("(_ BitVec {width})"))
            .collect();
        let result = match result {
            Sort::Bool => "Bool".to_owned(),
            Sort::Bits(width) => format!("(_ BitVec {width})"),
            Sort::Other => return None,
        };
        text.push_str(&format!(
            "\n(declare-fun {name} ({}) {result})",
            arguments.join(" ")
        ));
    }
    for command in rest {
        text.push('\n');
        text.push_str(&command);
    }
    text.push('\n');
    Some(text)
}

/// The terms `commands` assert equal to a constant, by their text and by the names defined
/// as them, with that constant.
fn stated(commands: &[Sexp]) -> FxHashMap<String, Sexp> {
    let mut defined: FxHashMap<&str, &Sexp> = FxHashMap::default();
    let mut pending = Vec::new();
    for command in commands {
        let Sexp::List(items) = command else {
            continue;
        };
        match items.as_slice() {
            [Sexp::Atom(define), Sexp::Atom(name), _, _, body] if define == "define-fun" => {
                defined.insert(name, body);
            }
            [Sexp::Atom(assert), term] if assert == "assert" => pending.push(term),
            _ => {}
        }
    }
    let mut stated = FxHashMap::default();
    while let Some(term) = pending.pop() {
        match term {
            Sexp::Atom(name) => pending.extend(defined.get(name.as_str())),
            Sexp::List(items) => match items.as_slice() {
                [Sexp::Atom(and), terms @ ..] if and == "and" => pending.extend(terms),
                [Sexp::Atom(equal), a, b] if equal == "=" => {
                    for (term, value) in [(a, b), (b, a)] {
                        if literal(value) && !literal(term) {
                            stated.insert(print(term), value.clone());
                        }
                    }
                }
                _ => {}
            },
        }
    }
    if !stated.is_empty() {
        for (name, body) in defined {
            if let Some(value) = stated.get(&print(body)).cloned() {
                stated.insert(name.to_owned(), value);
            }
        }
    }
    stated
}

fn declared(sort: &Sexp) -> Sort {
    match sort {
        Sexp::Atom(atom) if atom == "Bool" => Sort::Bool,
        Sexp::List(items) => match items.as_slice() {
            [
                Sexp::Atom(underscore),
                Sexp::Atom(bitvec),
                Sexp::Atom(width),
            ] if underscore == "_" && bitvec == "BitVec" => {
                width.parse().map_or(Sort::Other, Sort::Bits)
            }
            _ => Sort::Other,
        },
        Sexp::Atom(_) => Sort::Other,
    }
}

fn operator(term: &Sexp) -> Option<&str> {
    let Sexp::List(items) = term else {
        return None;
    };
    match items.first()? {
        Sexp::Atom(atom) => Some(atom),
        Sexp::List(indexed) => match indexed.as_slice() {
            [Sexp::Atom(underscore), Sexp::Atom(name), ..] if underscore == "_" => Some(name),
            _ => None,
        },
    }
}

fn index(term: &Sexp, at: usize) -> Option<u32> {
    let Sexp::List(items) = term else {
        return None;
    };
    let Sexp::List(indexed) = items.first()? else {
        return None;
    };
    match indexed.get(at + 2)? {
        Sexp::Atom(number) => number.parse().ok(),
        Sexp::List(_) => None,
    }
}

fn crossing(term: &Sexp) -> bool {
    nonlinear(term)
        || operator(term).is_some_and(|name| {
            CROSSING.contains(&name) || matches!(name, "fp.to_sbv" | "fp.to_ubv")
        })
}

fn nonlinear(term: &Sexp) -> bool {
    let Sexp::List(items) = term else {
        return false;
    };
    match operator(term) {
        Some("bvmul") => items[1..].iter().filter(|item| !literal(item)).count() > 1,
        Some("bvudiv" | "bvsdiv" | "bvurem" | "bvsrem" | "bvsmod") => {
            items.get(2).is_some_and(|divisor| !literal(divisor))
        }
        _ => false,
    }
}

fn literal(item: &Sexp) -> bool {
    match item {
        Sexp::Atom(atom) => atom.starts_with('#'),
        Sexp::List(parts) => matches!(
            parts.as_slice(),
            [Sexp::Atom(underscore), Sexp::Atom(value), _]
                if underscore == "_" && value.starts_with("bv")
        ),
    }
}

/// A product or quotient of a non-constant by a constant.
fn by_constant(term: &Sexp) -> bool {
    let Sexp::List(items) = term else {
        return false;
    };
    !nonlinear(term)
        && match operator(term) {
            Some("bvmul") => items[1..].iter().any(|item| !literal(item)),
            Some("bvudiv" | "bvsdiv" | "bvurem" | "bvsrem" | "bvsmod") => {
                items.get(1).is_some_and(|dividend| !literal(dividend))
            }
            _ => false,
        }
}

fn floating(term: &Sexp) -> bool {
    operator(term).is_some_and(|name| {
        matches!(
            name,
            "to_fp" | "to_fp_unsigned" | "fp" | "+zero" | "-zero" | "+oo" | "-oo" | "NaN"
        ) || (name.starts_with("fp.") && !crossing(term))
    })
}

fn float_bits(term: &Sexp) -> Option<u32> {
    match operator(term)? {
        "to_fp" | "to_fp_unsigned" | "+zero" | "-zero" | "+oo" | "-oo" | "NaN" => {
            Some(index(term, 0)? + index(term, 1)?)
        }
        _ => {
            let Sexp::List(items) = term else {
                return None;
            };
            items[1..]
                .iter()
                .filter(|item| floating(item))
                .find_map(float_bits)
        }
    }
}

impl Abstraction {
    fn sort(&self, term: &Sexp) -> Option<Sort> {
        match term {
            Sexp::Atom(atom) => {
                let scoped = self
                    .scopes
                    .borrow()
                    .iter()
                    .rev()
                    .find_map(|scope| scope.get(atom).copied());
                if let Some(sort) = scoped.or_else(|| self.symbols.get(atom).copied()) {
                    return Some(sort);
                }
                match atom.as_str() {
                    "true" | "false" => Some(Sort::Bool),
                    _ if atom.starts_with("#x") => Some(Sort::Bits(4 * (atom.len() as u32 - 2))),
                    _ if atom.starts_with("#b") => Some(Sort::Bits(atom.len() as u32 - 2)),
                    _ => None,
                }
            }
            Sexp::List(items) => {
                let name = operator(term)?;
                let operand = |at: usize| self.sort(items.get(at)?);
                let bits = |sort: Option<Sort>| match sort {
                    Some(Sort::Bits(width)) => Some(width),
                    _ => None,
                };
                Some(match name {
                    _ if matches!(items.first(), Some(Sexp::List(_))) => match name {
                        "extract" => Sort::Bits(index(term, 0)? - index(term, 1)? + 1),
                        "zero_extend" | "sign_extend" => {
                            Sort::Bits(index(term, 0)? + bits(operand(1))?)
                        }
                        "repeat" => Sort::Bits(index(term, 0)? * bits(operand(1))?),
                        "rotate_left" | "rotate_right" => operand(1)?,
                        "fp.to_sbv" | "fp.to_ubv" => Sort::Bits(index(term, 0)?),
                        _ => return None,
                    },
                    "_" => match items.get(2)? {
                        Sexp::Atom(width) => Sort::Bits(width.parse().ok()?),
                        Sexp::List(_) => return None,
                    },
                    "fp.to_ieee_bv" => Sort::Bits(float_bits(items.get(1)?)?),
                    "concat" => Sort::Bits(
                        items[1..]
                            .iter()
                            .map(|item| bits(self.sort(item)))
                            .sum::<Option<u32>>()?,
                    ),
                    "ite" => operand(2)?,
                    "select" => Sort::Bits(8),
                    "store" => Sort::Other,
                    "let" => {
                        let Sexp::List(bindings) = items.get(1)? else {
                            return None;
                        };
                        let mut scope = FxHashMap::default();
                        for binding in bindings {
                            let Sexp::List(pair) = binding else {
                                return None;
                            };
                            let [Sexp::Atom(bound), value] = pair.as_slice() else {
                                return None;
                            };
                            scope.insert(bound.clone(), self.sort(value)?);
                        }
                        self.scopes.borrow_mut().push(scope);
                        let sort = self.sort(items.get(2)?);
                        self.scopes.borrow_mut().pop();
                        sort?
                    }
                    "=" | "distinct" | "and" | "or" | "not" | "=>" | "xor" | "bvult" | "bvule"
                    | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge" => Sort::Bool,
                    _ if CROSSING.contains(&name) => Sort::Bool,
                    _ if name.starts_with("bv") => operand(1)?,
                    _ => self
                        .order
                        .iter()
                        .find(|(function, ..)| function == name)
                        .map(|(.., result)| *result)?,
                })
            }
        }
    }

    /// The product or quotient `term` with the constants its operands are stated to be.
    fn with_constants(&self, term: &Sexp) -> Option<Sexp> {
        let Sexp::List(items) = term else {
            return None;
        };
        if self.stated.is_empty() || !self.scopes.borrow().is_empty() || !nonlinear(term) {
            return None;
        }
        let operand = |item: &Sexp| self.stated.get(&print(item)).unwrap_or(item).clone();
        Some(Sexp::List(items.iter().map(operand).collect()))
    }

    fn term(&mut self, term: &Sexp) -> Option<Sexp> {
        let constant = self.with_constants(term);
        let term = constant.as_ref().unwrap_or(term);
        let Sexp::List(items) = term else {
            return Some(term.clone());
        };
        let wholly = self.every && by_constant(term);
        if wholly || crossing(term) {
            let mut leaves = Vec::new();
            let form = self.form(term, &mut leaves)?;
            let widths = leaves
                .iter()
                .map(|(original, _)| match self.sort(original)? {
                    Sort::Bits(width) => Some(width),
                    _ => None,
                })
                .collect::<Option<Vec<u32>>>()?;
            let result = self.sort(term)?;
            let key = (print(&form), widths.clone());
            let name = if let Some((name, _)) = self.functions.get(&key) {
                name.clone()
            } else {
                let name = format!("vlk.opaque{}", self.order.len());
                self.functions.insert(key, (name.clone(), result));
                self.order.push((name.clone(), widths, result));
                name
            };
            self.by_constant |= wholly;
            return Some(if leaves.is_empty() {
                Sexp::Atom(name)
            } else {
                let mut applied = vec![Sexp::Atom(name)];
                applied.extend(leaves.into_iter().map(|(_, leaf)| leaf));
                Sexp::List(applied)
            });
        }
        if operator(term) == Some("let") {
            let Sexp::List(bindings) = items.get(1)? else {
                return None;
            };
            let mut scope = FxHashMap::default();
            let mut abstracted = Vec::new();
            for binding in bindings {
                let Sexp::List(pair) = binding else {
                    return None;
                };
                let [Sexp::Atom(bound), value] = pair.as_slice() else {
                    return None;
                };
                scope.insert(bound.clone(), self.sort(value)?);
                abstracted.push(Sexp::List(vec![
                    Sexp::Atom(bound.clone()),
                    self.term(value)?,
                ]));
            }
            self.scopes.borrow_mut().push(scope);
            let body = self.term(items.get(2)?);
            self.scopes.borrow_mut().pop();
            return Some(Sexp::List(vec![
                items[0].clone(),
                Sexp::List(abstracted),
                body?,
            ]));
        }
        Some(Sexp::List(
            items
                .iter()
                .map(|item| self.term(item))
                .collect::<Option<Vec<Sexp>>>()?,
        ))
    }

    /// The form of the floating-point computation `term`, each bit-vector
    /// it reads a numbered placeholder, with those bit-vectors, as given and
    /// abstracted, in `leaves`.
    fn form(&mut self, term: &Sexp, leaves: &mut Vec<(Sexp, Sexp)>) -> Option<Sexp> {
        let Sexp::List(items) = term else {
            return Some(term.clone());
        };
        let converts = nonlinear(term)
            || (self.every && by_constant(term))
            || matches!(operator(term), Some("to_fp" | "to_fp_unsigned"));
        let mut form = vec![items[0].clone()];
        for item in &items[1..] {
            let kept = match item {
                Sexp::Atom(atom)
                    if converts
                        && (matches!(atom.as_str(), "RNE" | "RNA" | "RTP" | "RTN" | "RTZ")
                            || atom.chars().all(|c| c.is_ascii_digit() || c == '.')) =>
                {
                    item.clone()
                }
                _ if converts && !floating(item) => {
                    let abstracted = self.term(item)?;
                    leaves.push((item.clone(), abstracted));
                    Sexp::Atom(format!("#{}", leaves.len() - 1))
                }
                _ => self.form(item, leaves)?,
            };
            form.push(kept);
        }
        Some(Sexp::List(form))
    }
}

/// The Horn clause `clause`, `(assert (forall (...) body))`, with its slow computations
/// values of their own, equal where their arguments are: the clause implies the given
/// one, so a solution of such clauses solves the given ones. None when it has none or a
/// form the abstraction does not know.
pub(super) fn opaque_clause(clause: &str) -> Option<String> {
    if !["(fp.", "(bvmul", "div ", "rem ", "(bvsmod"]
        .iter()
        .any(|operation| clause.contains(operation))
    {
        return None;
    }
    let commands = parse(clause)?;
    let [Sexp::List(command)] = commands.as_slice() else {
        return None;
    };
    let [Sexp::Atom(assert), Sexp::List(quantified)] = command.as_slice() else {
        return None;
    };
    let [Sexp::Atom(forall), Sexp::List(variables), body] = quantified.as_slice() else {
        return None;
    };
    if assert != "assert" || forall != "forall" {
        return None;
    }
    let mut abstraction = Abstraction::default();
    for variable in variables {
        let Sexp::List(pair) = variable else {
            return None;
        };
        let [Sexp::Atom(name), sort] = pair.as_slice() else {
            return None;
        };
        abstraction.symbols.insert(name.clone(), declared(sort));
    }
    let body = abstraction.term(body)?;
    if abstraction.order.is_empty() {
        return None;
    }
    let mut values: FxHashMap<String, String> = FxHashMap::default();
    let mut applications: Vec<(String, Vec<Sexp>, String)> = Vec::new();
    let body = abstraction.valued(&body, &[], &mut values, &mut applications)?;
    let mut declared_values = String::new();
    let mut premises = String::new();
    for (at, (function, arguments, value)) in applications.iter().enumerate() {
        let (_, _, result) = abstraction
            .order
            .iter()
            .find(|(name, ..)| name == function)?;
        let sort = match result {
            Sort::Bool => "Bool".to_owned(),
            Sort::Bits(width) => format!("(_ BitVec {width})"),
            Sort::Other => return None,
        };
        declared_values.push_str(&format!("({value} {sort})"));
        for (other, other_arguments, other_value) in &applications[..at] {
            if other == function {
                let same: Vec<String> = arguments
                    .iter()
                    .zip(other_arguments)
                    .map(|(a, b)| format!("(= {} {})", print(a), print(b)))
                    .collect();
                premises.push_str(&format!(
                    "(=> (and true {}) (= {value} {other_value})) ",
                    same.join(" ")
                ));
            }
        }
    }
    let variables: String = variables.iter().map(print).collect();
    Some(format!(
        "(assert (forall ({variables}{declared_values}) (=> (and true {premises}) {})))\n",
        print(&body)
    ))
}

impl Abstraction {
    /// `term` with each application of an unknown function a value of its own, the same
    /// for the same application, listed in `applications` with its arguments. The
    /// arguments are stated outside any `let`, so the names `bound` by those around
    /// `term` are replaced in them by what they stand for.
    fn valued(
        &self,
        term: &Sexp,
        bound: &[(String, Sexp)],
        values: &mut FxHashMap<String, String>,
        applications: &mut Vec<(String, Vec<Sexp>, String)>,
    ) -> Option<Sexp> {
        let opaque = |name: &str| self.order.iter().any(|(function, ..)| function == name);
        let items = match term {
            Sexp::Atom(atom) if opaque(atom) => {
                return Some(Sexp::Atom(self.value(
                    atom,
                    Vec::new(),
                    values,
                    applications,
                )));
            }
            Sexp::Atom(_) => return Some(term.clone()),
            Sexp::List(items) => items,
        };
        if let [Sexp::Atom(keyword), Sexp::List(bindings), body] = items.as_slice()
            && keyword == "let"
        {
            let mut inner = bound.to_vec();
            let mut valued = Vec::new();
            for binding in bindings {
                let Sexp::List(pair) = binding else {
                    return None;
                };
                let [Sexp::Atom(name), value] = pair.as_slice() else {
                    return None;
                };
                let value = self.valued(value, bound, values, applications)?;
                inner.push((name.clone(), substituted(&value, bound)));
                valued.push(Sexp::List(vec![Sexp::Atom(name.clone()), value]));
            }
            let body = self.valued(body, &inner, values, applications)?;
            return Some(Sexp::List(vec![
                Sexp::Atom(keyword.clone()),
                Sexp::List(valued),
                body,
            ]));
        }
        if let Some(Sexp::Atom(name)) = items.first()
            && opaque(name)
        {
            let arguments = items[1..]
                .iter()
                .map(|item| {
                    self.valued(item, bound, values, applications)
                        .map(|item| substituted(&item, bound))
                })
                .collect::<Option<Vec<Sexp>>>()?;
            return Some(Sexp::Atom(self.value(
                name,
                arguments,
                values,
                applications,
            )));
        }
        let items = items
            .iter()
            .map(|item| self.valued(item, bound, values, applications))
            .collect::<Option<Vec<Sexp>>>()?;
        Some(Sexp::List(items))
    }

    fn value(
        &self,
        function: &str,
        arguments: Vec<Sexp>,
        values: &mut FxHashMap<String, String>,
        applications: &mut Vec<(String, Vec<Sexp>, String)>,
    ) -> String {
        let mut applied = vec![Sexp::Atom(function.to_owned())];
        applied.extend(arguments.iter().cloned());
        let key = print(&Sexp::List(applied));
        if let Some(value) = values.get(&key) {
            return value.clone();
        }
        let value = format!("vlk.value{}", applications.len());
        values.insert(key, value.clone());
        applications.push((function.to_owned(), arguments, value.clone()));
        value
    }
}

/// `term` with each name in `bound` replaced by what it stands for, the latest binding of
/// a name first; a `let` in `term` that binds a name again hides it in its body.
fn substituted(term: &Sexp, bound: &[(String, Sexp)]) -> Sexp {
    let items = match term {
        Sexp::Atom(atom) => {
            return bound
                .iter()
                .rev()
                .find(|(name, _)| name == atom)
                .map_or_else(|| term.clone(), |(_, value)| value.clone());
        }
        Sexp::List(items) => items,
    };
    if let [Sexp::Atom(keyword), Sexp::List(bindings), body] = items.as_slice()
        && keyword == "let"
    {
        let mut inner = bound.to_vec();
        let bindings = bindings
            .iter()
            .map(|binding| match binding {
                Sexp::List(pair) if pair.len() == 2 => {
                    if let Sexp::Atom(name) = &pair[0] {
                        inner.retain(|(other, _)| other != name);
                    }
                    Sexp::List(vec![pair[0].clone(), substituted(&pair[1], bound)])
                }
                other => other.clone(),
            })
            .collect();
        return Sexp::List(vec![
            Sexp::Atom(keyword.clone()),
            Sexp::List(bindings),
            substituted(body, &inner),
        ]);
    }
    Sexp::List(items.iter().map(|item| substituted(item, bound)).collect())
}
