//! Terms the two sides may compute in different shapes, written in one form.
//!
//! The low `k` bits of a sum, difference, product, conjunction, disjunction or exclusive
//! or depend only on the low `k` bits of its operands, as do those of a left shift on the
//! value shifted. Under `low(.., k)` a mask whose low `k` bits are all set, and an inner
//! `low(.., k')` with `k' >= k`, change nothing, and are dropped; so are they in the
//! operand of a product by a multiple of `2^s`, which reads its low `64 - s` bits. Two
//! sides that compute the same low bits, one with such a mask and one without, give the
//! solver one term rather than two it must show equal. A product of two variables keeps
//! its operands, which the word-level strategy reads it as a function of.
//!
//! A mask of the low `k` bits is written as `low(.., k)`. A remainder computed from its
//! quotient, and one guarded against a divisor of zero, are written as the remainder, by
//! its definition for every divisor. A quotient by a constant computed as a product and a
//! right shift is written as the quotient.

use super::{BITS, Script};
use vlk_smt::smt::Value;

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
    (extension > 0 && extension + high + 1 == 64).then_some((high + 1, operand))
}

/// `(bvand x 2^k-1)` as `low(x, k)`, the one form of the low bits.
fn masked(term: &Term) -> Option<Term> {
    let Term::List(items) = term else {
        return None;
    };
    let [op, first, second] = items.as_slice() else {
        return None;
    };
    if atom(op)? != "bvand" {
        return None;
    }
    let (mask, operand) = match constant(second) {
        Some(mask) => (mask, first),
        None => (constant(first)?, second),
    };
    let bits = mask.trailing_ones();
    (mask != u64::MAX && mask >> bits == 0).then(|| low_term(operand.clone(), bits))
}

/// The 64-bit operands of the product whose high half `term` is.
fn high_product(term: &Term) -> Option<(Term, Term)> {
    let list = |term: &Term| match term {
        Term::List(items) => <[Term; 2]>::try_from(items.clone()).ok(),
        Term::Atom(_) => None,
    };
    let [half, Term::List(product)] = list(term)? else {
        return None;
    };
    let [times, a, b] = product.as_slice() else {
        return None;
    };
    let extended = |term: &Term| {
        let [extension, operand] = list(term)?;
        (text(&extension) == "(_ zero_extend 64)").then_some(operand)
    };
    (text(&half) == "(_ extract 127 64)" && atom(times) == Some("bvmul"))
        .then_some((extended(a)?, extended(b)?))
}

fn low_term(operand: Term, bits: u32) -> Term {
    if bits == 0 {
        return constant_term(0);
    }
    let a = |text: &str| Term::Atom(text.to_owned());
    Term::List(vec![
        Term::List(vec![a("_"), a("zero_extend"), a(&(64 - bits).to_string())]),
        Term::List(vec![
            Term::List(vec![
                a("_"),
                a("extract"),
                a(&(bits - 1).to_string()),
                a("0"),
            ]),
            operand,
        ]),
    ])
}

fn constant_term(value: u64) -> Term {
    parse(&vlk_smt::smt::constant(value))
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
        if !["zero_extend", "bvmul", "bvand", "bvlshr", "rem "]
            .iter()
            .any(|op| body.contains(op))
        {
            return body;
        }
        if let Some(normal) = self.normal_forms.get(&body) {
            return normal.clone().unwrap_or(body);
        }
        let term = parse(&body);
        let normal = self.normal(&term);
        let normal = (normal != term).then(|| text(&normal));
        self.normal_forms.insert(body.clone(), normal.clone());
        normal.unwrap_or(body)
    }

    fn normal(&mut self, term: &Term) -> Term {
        let Term::List(items) = term else {
            return term.clone();
        };
        let mut term = Term::List(items.iter().map(|item| self.normal(item)).collect());
        if let Some(low) = masked(&term) {
            term = low;
        }
        if let Some((bits, operand)) = low(&term) {
            if let Some(value) = constant(operand) {
                return constant_term(value & ((1 << bits) - 1));
            }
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
        if let Some(remainder) = self
            .remainder(items)
            .or_else(|| self.guarded_remainder(items))
        {
            return self.normal(&remainder);
        }
        if let Some(quotient) = self.constant_quotient(items) {
            return quotient;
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

    /// `term`, or the body it names if it names a value.
    fn expanded(&self, term: &Term) -> Term {
        atom(term)
            .and_then(|name| self.named.get(name))
            .map(|&index| &self.definitions[index])
            .filter(|(_, sort, _)| *sort == BITS)
            .map_or_else(|| term.clone(), |(_, _, body)| parse(body))
    }

    fn same(&self, a: &Term, b: &Term) -> bool {
        a == b || self.expanded(a) == self.expanded(b)
    }

    /// The operand `x` of the test `(= x 0)`.
    fn zero_test(&self, test: &Term) -> Option<Term> {
        let Term::List(items) = test else {
            return None;
        };
        match items.as_slice() {
            [eq, a, b] if atom(eq) == Some("=") && constant(b) == Some(0) => Some(a.clone()),
            [eq, a, b] if atom(eq) == Some("=") && constant(a) == Some(0) => Some(b.clone()),
            _ => None,
        }
    }

    /// The operator and operands of `term`, written out or named, of two operands.
    fn binary(&self, term: &Term) -> Option<(String, Term, Term)> {
        let Term::List(items) = self.expanded(term) else {
            return None;
        };
        let [op, a, b] = items.as_slice() else {
            return None;
        };
        Some((atom(op)?.to_owned(), a.clone(), b.clone()))
    }

    /// `items` written as the remainder they are, or a product by `b` with what it
    /// multiplies where `b` is zero left out, by the remainders' definitions, which
    /// SMT-LIB gives for every divisor: `a` less `b` times the quotient, and `a` for a
    /// divisor of zero. A target that divides with a quotient of zero for a divisor of
    /// zero and takes the remainder by multiplying back and subtracting, and a pass that
    /// writes that as the remainder, give the solver one term.
    fn remainder(&self, items: &[Term]) -> Option<Term> {
        let [op, first, second] = items else {
            return None;
        };
        let list = |op: &str, a: &Term, b: &Term| {
            Term::List(vec![Term::Atom(op.to_owned()), a.clone(), b.clone()])
        };
        match atom(op)? {
            "bvmul" => {
                for (conditional, factor) in [(first, second), (second, first)] {
                    // Also under the low bits of the conditional, which are zero for zero.
                    let expanded = self.expanded(conditional);
                    let (bits, chosen) = match low(&expanded) {
                        Some((bits, operand)) => (Some(bits), self.expanded(operand)),
                        None => (None, expanded),
                    };
                    let Term::List(ite) = chosen else {
                        continue;
                    };
                    if let [name, test, _, value] = ite.as_slice()
                        && atom(name) == Some("ite")
                        && self
                            .zero_test(test)
                            .is_some_and(|tested| self.same(&tested, factor))
                    {
                        let value = match bits {
                            Some(bits) => low_term(value.clone(), bits),
                            None => value.clone(),
                        };
                        return Some(if conditional == first {
                            list("bvmul", &value, factor)
                        } else {
                            list("bvmul", factor, &value)
                        });
                    }
                }
                None
            }
            "bvsub" => {
                let (times, x, y) = self.binary(second)?;
                if times != "bvmul" {
                    return None;
                }
                [(x.clone(), y.clone()), (y, x)]
                    .into_iter()
                    .find_map(|(quotient, divisor)| {
                        let (division, dividend, by) = self.quotient(&quotient)?;
                        let remainder = match division.as_str() {
                            "bvudiv" => "bvurem",
                            "bvsdiv" => "bvsrem",
                            _ => return None,
                        };
                        (self.same(&dividend, first) && self.same(&by, &divisor))
                            .then(|| list(remainder, first, &divisor))
                    })
            }
            _ => None,
        }
    }

    /// The division and operands of `term`, a quotient, or the low bits of an unsigned
    /// quotient whose dividend has no more bits, which are all of the quotient but for a
    /// divisor of zero, where the product by the divisor this is taken for is zero alike.
    fn quotient(&self, term: &Term) -> Option<(String, Term, Term)> {
        let expanded = self.expanded(term);
        if let Some((bits, operand)) = low(&expanded) {
            let (division, dividend, divisor) = self.binary(operand)?;
            let narrow = low(&self.expanded(&dividend)).is_some_and(|(width, _)| width <= bits);
            return (division == "bvudiv" && narrow).then_some((division, dividend, divisor));
        }
        self.binary(term)
    }

    /// `x * k >> n` as the quotient of `x` by a constant `d` it is, for an `x` below `2^w`:
    /// where `k * d` is `2^n + e` with `e <= 2^(n - w)`, `x * k / 2^n` exceeds `x / d` by
    /// `x * e / (d * 2^n)`, which is less than `1 / d` and so reaches no next integer.
    fn constant_quotient(&self, items: &[Term]) -> Option<Term> {
        let [op, product, shift] = items else {
            return None;
        };
        let shift = constant(shift).filter(|shift| *shift < 64)?;
        if atom(op)? != "bvlshr" {
            return None;
        }
        let product = self.expanded(product);
        let (bits, a, b) = if let Some((a, b)) = high_product(&product) {
            (128, a, b)
        } else {
            let (bits, product) = match low(&product) {
                Some((bits, operand)) => (bits, self.expanded(operand)),
                None => (64, product),
            };
            let (times, a, b) = self.binary(&product)?;
            if times != "bvmul" {
                return None;
            }
            (bits, a, b)
        };
        let (dividend, factor) = match (constant(&a), constant(&b)) {
            (None, Some(factor)) => (a, u128::from(factor)),
            (Some(factor), None) => (b, u128::from(factor)),
            _ => return None,
        };
        let shift = if bits == 128 { 64 + shift } else { shift };
        let width = u64::from(self.width(&dividend));
        let whole = bits == 128 || factor * ((1 << width) - 1) < 1 << bits;
        if !whole || factor < 2 || width > shift {
            return None;
        }
        let power = 1_u128 << shift;
        let divisor = u64::try_from(power.div_ceil(factor)).ok()?;
        let excess = factor * u128::from(divisor) - power;
        (divisor > 1 && excess <= 1 << (shift - width)).then(|| {
            Term::List(vec![
                Term::Atom("bvudiv".to_owned()),
                dividend,
                constant_term(divisor),
            ])
        })
    }

    /// The bits `term` has at most, as its form shows.
    fn width(&self, term: &Term) -> u32 {
        let term = self.expanded(term);
        if let Some((bits, operand)) = low(&term) {
            return bits.min(self.width(operand));
        }
        match self.binary(&term) {
            Some((op, a, by)) if op == "bvlshr" => match constant(&by) {
                Some(by) => self
                    .width(&a)
                    .saturating_sub(u32::try_from(by).unwrap_or(64)),
                None => 64,
            },
            _ => 64,
        }
    }

    /// `(ite (= b 0) a (rem a b))` as the remainder it is.
    fn guarded_remainder(&self, items: &[Term]) -> Option<Term> {
        let [ite, test, then, otherwise] = items else {
            return None;
        };
        if atom(ite)? != "ite" {
            return None;
        }
        let tested = self.zero_test(test)?;
        let (remainder, dividend, divisor) = self.binary(otherwise)?;
        (matches!(remainder.as_str(), "bvurem" | "bvsrem")
            && self.same(&dividend, then)
            && self.same(&divisor, &tested))
        .then(|| otherwise.clone())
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
