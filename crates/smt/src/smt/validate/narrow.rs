//! Terms the two sides may compute in different shapes, written in one form.
//!
//! The low `k` bits of a sum, difference, product, conjunction, disjunction or exclusive
//! or depend only on the low `k` bits of its operands, as do those of a left shift on the
//! value shifted. Under `low(.., k)` a mask whose low `k` bits are all set, and an inner
//! `low(.., k')` with `k' >= k`, change nothing, and are dropped; so are they in the
//! operand of a product by a multiple of `2^s`, which reads its low `64 - s` bits. Two
//! sides that compute the same low bits, one with such a mask and one without, give the
//! solver one term rather than two it must show equal. A product of two variables keeps
//! its operands, which the word-level strategy reads it as a function of; one with a
//! conditional operand that has a constant value is written as the conditional of the
//! two products.

use super::{BITS, Script};
use crate::smt::Value;

#[derive(Clone, PartialEq)]
enum Term {
    Atom(String),
    List(Vec<Term>),
}

fn parse(text: &str) -> Term {
    let mut stack: Vec<Vec<Term>> = vec![Vec::new()];
    let mut atom = String::new();
    let end = |atom: &mut String, stack: &mut Vec<Vec<Term>>| {
        if !atom.is_empty() {
            stack
                .last_mut()
                .expect("an open list")
                .push(Term::Atom(std::mem::take(atom)));
        }
    };
    for c in text.chars() {
        match c {
            '(' => {
                end(&mut atom, &mut stack);
                stack.push(Vec::new());
            }
            ')' => {
                end(&mut atom, &mut stack);
                let list = stack.pop().expect("an open list");
                stack
                    .last_mut()
                    .expect("an enclosing list")
                    .push(Term::List(list));
            }
            c if c.is_whitespace() => end(&mut atom, &mut stack),
            c => atom.push(c),
        }
    }
    end(&mut atom, &mut stack);
    let mut top = stack.pop().expect("the top level");
    match top.len() {
        1 => top.pop().expect("one term"),
        _ => Term::List(top),
    }
}

fn print(term: &Term, out: &mut String) {
    match term {
        Term::Atom(atom) => out.push_str(atom),
        Term::List(items) => {
            out.push('(');
            for (at, item) in items.iter().enumerate() {
                if at > 0 {
                    out.push(' ');
                }
                print(item, out);
            }
            out.push(')');
        }
    }
}

fn text(term: &Term) -> String {
    let mut out = String::new();
    print(term, &mut out);
    out
}

fn atom(term: &Term) -> Option<&str> {
    match term {
        Term::Atom(atom) => Some(atom),
        Term::List(_) => None,
    }
}

/// The width `k` and operand of `low(operand, k)` for `k < 64`.
fn low(term: &Term) -> Option<(u32, &Term)> {
    let Term::List(outer) = term else {
        return None;
    };
    let [Term::List(extend), Term::List(inner)] = outer.as_slice() else {
        return None;
    };
    let [Term::List(extract), operand] = inner.as_slice() else {
        return None;
    };
    let [under, zero_extend, extension] = extend.as_slice() else {
        return None;
    };
    let [under2, name, high, zero] = extract.as_slice() else {
        return None;
    };
    if atom(under)? != "_"
        || atom(under2)? != "_"
        || atom(zero_extend)? != "zero_extend"
        || atom(name)? != "extract"
        || atom(zero)? != "0"
    {
        return None;
    }
    let extension: u32 = atom(extension)?.parse().ok()?;
    let high: u32 = atom(high)?.parse().ok()?;
    (extension + high + 1 == 64).then_some((high + 1, operand))
}

/// The value of the 64-bit constant `(_ bvN 64)`.
fn constant(term: &Term) -> Option<u64> {
    let Term::List(items) = term else {
        return None;
    };
    let [under, value, width] = items.as_slice() else {
        return None;
    };
    if atom(under)? != "_" || atom(width)? != "64" {
        return None;
    }
    atom(value)?.strip_prefix("bv")?.parse().ok()
}

impl Script {
    /// `value` with its term and the condition it is defined under normalized.
    pub(super) fn normal_value(&mut self, value: Value) -> Value {
        Value {
            term: self.normalized(value.term),
            defined: self.normalized(value.defined),
        }
    }

    /// `body` with each operand of a `low(.., k)` in it written by its low `k` bits alone.
    pub(super) fn normalized(&mut self, body: String) -> String {
        if !body.contains("zero_extend") && !body.contains("bvmul") {
            return body;
        }
        let term = parse(&body);
        let normal = self.normal(&term);
        if normal == term { body } else { text(&normal) }
    }

    fn normal(&mut self, term: &Term) -> Term {
        let Term::List(items) = term else {
            return term.clone();
        };
        let mut term = Term::List(items.iter().map(|item| self.normal(item)).collect());
        if let Some((bits, operand)) = low(&term) {
            let narrowed = self.narrow(operand, bits);
            if let Term::List(outer) = &mut term
                && let Term::List(inner) = &mut outer[1]
            {
                inner[1] = narrowed;
            }
            return term;
        }
        let Term::List(items) = &mut term else {
            unreachable!("built as a list")
        };
        // A product with a conditional operand that has a constant value is the
        // conditional of the two products, so that the solver multiplies by the constant
        // alone, and the other product is the one a side computes without the condition.
        if let [op, _, _] = items.as_slice()
            && atom(op) == Some("bvmul")
        {
            for at in [1, 2] {
                let Some([test, then, otherwise]) = self.conditional(&items[at]) else {
                    continue;
                };
                if constant(&then).is_none() && constant(&otherwise).is_none() {
                    continue;
                }
                let product = |value: Term| {
                    let mut product = items.clone();
                    product[at] = value;
                    Term::List(product)
                };
                let then = self.normal(&product(then));
                let otherwise = self.normal(&product(otherwise));
                return Term::List(vec![Term::Atom("ite".to_owned()), test, then, otherwise]);
            }
        }
        // A product by a multiple of 2^s reads its other operand in the low 64 - s bits.
        if let [op, first, second] = items.as_mut_slice()
            && atom(op) == Some("bvmul")
        {
            let (factor, operand) = match constant(first) {
                Some(factor) => (factor, second),
                None => (constant(second).unwrap_or(1), first),
            };
            if let 1..64 = factor.trailing_zeros() {
                *operand = self.narrow(operand, 64 - factor.trailing_zeros());
            }
        }
        term
    }

    /// The test and values of `term` if it is a conditional, written out or defined.
    fn conditional(&self, term: &Term) -> Option<[Term; 3]> {
        let parsed;
        let term = match atom(term) {
            Some(name) => {
                let &index = self.named.get(name)?;
                let (_, sort, body) = &self.definitions[index];
                if *sort != BITS || !body.starts_with("(ite ") {
                    return None;
                }
                parsed = parse(body);
                &parsed
            }
            None => term,
        };
        let Term::List(items) = term else {
            return None;
        };
        match items.as_slice() {
            [ite, test, then, otherwise] if atom(ite) == Some("ite") => {
                Some([test.clone(), then.clone(), otherwise.clone()])
            }
            _ => None,
        }
    }

    /// `term` written by what its low `bits` bits depend on, equal to it in those bits.
    fn narrow(&mut self, term: &Term, bits: u32) -> Term {
        let Term::List(items) = term else {
            let Some(name) = atom(term) else {
                return term.clone();
            };
            return self
                .narrow_definition(name, bits)
                .unwrap_or_else(|| term.clone());
        };
        if let Some((inner, operand)) = low(term)
            && inner >= bits
        {
            return self.narrow(operand, bits);
        }
        let Some(op) = items.first().and_then(atom) else {
            return term.clone();
        };
        let mask = (1u64 << bits) - 1;
        match op {
            // A product of two variables stays as it is: the word-level strategy reads it
            // as a function of its operands, which then must be the same in every context.
            "bvmul" if items[1..].iter().all(|item| constant(item).is_none()) => term.clone(),
            "bvadd" | "bvsub" | "bvmul" | "bvor" | "bvxor" => {
                let mut narrowed = vec![items[0].clone()];
                narrowed.extend(items[1..].iter().map(|item| self.narrow(item, bits)));
                Term::List(narrowed)
            }
            "bvand" => {
                let kept: Vec<&Term> = items[1..]
                    .iter()
                    .filter(|item| constant(item).is_none_or(|value| value & mask != mask))
                    .collect();
                match kept.as_slice() {
                    [] => term.clone(),
                    [only] => self.narrow(only, bits),
                    _ => {
                        let mut narrowed = vec![items[0].clone()];
                        narrowed.extend(kept.iter().map(|item| self.narrow(item, bits)));
                        Term::List(narrowed)
                    }
                }
            }
            "bvshl" if items.len() == 3 => Term::List(vec![
                items[0].clone(),
                self.narrow(&items[1], bits),
                items[2].clone(),
            ]),
            _ => term.clone(),
        }
    }

    /// The name for the definition `name` written by its low `bits` bits, if that
    /// differs from it.
    fn narrow_definition(&mut self, name: &str, bits: u32) -> Option<Term> {
        let key = (name.to_owned(), bits);
        if let Some(found) = self.narrowed.get(&key) {
            return found.clone().map(Term::Atom);
        }
        let &index = self.named.get(name)?;
        let (_, sort, body) = &self.definitions[index];
        if *sort != BITS || self.applied.contains_key(&index) {
            return None;
        }
        let body = parse(body);
        let narrowed = self.narrow(&body, bits);
        let found = (narrowed != body).then(|| match narrowed {
            Term::Atom(atom) => atom,
            Term::List(_) => self.define(BITS, text(&narrowed)),
        });
        self.narrowed.insert(key, found.clone());
        found.map(Term::Atom)
    }
}

#[cfg(test)]
mod tests;
