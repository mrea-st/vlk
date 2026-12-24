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

use super::Script;
use vlk_ir::ir::semantics::mask;
use vlk_smt::smt::Meaning;
use vlk_smt::smt::term::{Op, Sort, Term, Terms};

/// `(bvand x 2^k-1)` as `low(x, k)`, the one form of the low bits.
fn masked(terms: &Terms, term: Term) -> Option<Term> {
    let node = terms.node(term);
    let (Some("bvand"), &[first, second]) = (node.plain(), &*node.args) else {
        return None;
    };
    let (kept, operand) = match terms.word(second) {
        Some(kept) => (kept, first),
        None => (terms.word(first)?, second),
    };
    let bits = kept.trailing_ones();
    (bits < 64 && kept >> bits == 0).then(|| terms.low(operand, bits))
}

/// The 64-bit operands of the product whose high half `term` is.
fn high_product(terms: &Terms, term: Term) -> Option<(Term, Term)> {
    let half = |term, op, of: &[u32]| {
        let (indices, operand) = terms.indexed(op, term)?;
        (*indices == *of).then_some(operand)
    };
    let product = terms.node(half(term, "extract", &[127, 64])?);
    let (Some("bvmul"), &[a, b]) = (product.plain(), &*product.args) else {
        return None;
    };
    Some((
        half(a, "zero_extend", &[64])?,
        half(b, "zero_extend", &[64])?,
    ))
}

impl Script {
    /// `meaning` with its term and the condition it is defined under normalized.
    pub(super) fn normal_meaning(&mut self, meaning: Meaning) -> Meaning {
        Meaning {
            term: self.normalized(meaning.term),
            defined: self.normalized(meaning.defined),
        }
    }

    /// `term` with each operand of a `low(.., k)` in it written by its low `k` bits alone.
    pub(super) fn normalized(&mut self, term: Term) -> Term {
        if let Some(&normal) = self.normal_forms.get(&term) {
            return normal;
        }
        let args = self.terms.node(term).args.clone();
        let args: Vec<Term> = args.into_iter().map(|arg| self.normalized(arg)).collect();
        let whole = self.terms.with_args(term, &args);
        let normal = self.normal(whole);
        self.normal_forms.insert(term, normal);
        normal
    }

    /// `term`, whose arguments are normalized, normalized.
    fn normal(&mut self, mut term: Term) -> Term {
        if let Some(low) = masked(&self.terms, term) {
            term = low;
        }
        if let Some((bits, operand)) = self.terms.low_of(term) {
            if let Some(value) = self.terms.word(operand) {
                return self.terms.constant(value & mask(bits));
            }
            let narrowed = self.narrow(operand, bits);
            return self.terms.low(narrowed, bits);
        }
        if let Some(remainder) = self
            .remainder(term)
            .or_else(|| self.guarded_remainder(term))
        {
            return self.normalized(remainder);
        }
        if let Some(quotient) = self.constant_quotient(term) {
            return quotient;
        }
        // A product by a multiple of 2^s reads its other operand in the low 64 - s bits.
        if let Some(("bvmul", first, second)) = self.operands(term) {
            let (factor, operand) = match self.terms.word(first) {
                Some(factor) => (factor, second),
                None => (self.terms.word(second).unwrap_or(1), first),
            };
            if let shift @ 1..64 = factor.trailing_zeros() {
                let narrowed = self.narrow(operand, 64 - shift);
                let args = if operand == second {
                    [first, narrowed]
                } else {
                    [narrowed, second]
                };
                return self.terms.with_args(term, &args);
            }
        }
        term
    }

    /// The operator and operands of `term` where it is of two operands.
    fn operands(&self, term: Term) -> Option<(&'static str, Term, Term)> {
        let node = self.terms.node(term);
        match *node.args {
            [a, b] => Some((node.plain()?, a, b)),
            _ => None,
        }
    }

    /// `term`, or the body it names if it names a value.
    fn expanded(&self, term: Term) -> Term {
        match self.named.get(&term) {
            Some(&index) if matches!(self.terms.sort(term), Sort::Bits(_)) => {
                self.definitions[index].body
            }
            _ => term,
        }
    }

    fn same(&self, a: Term, b: Term) -> bool {
        self.expanded(a) == self.expanded(b)
    }

    /// The operand `x` of the test `(= x 0)`.
    fn zero_test(&self, test: Term) -> Option<Term> {
        let ("=", a, b) = self.operands(test)? else {
            return None;
        };
        match [a, b].map(|operand| self.terms.word(operand)) {
            [_, Some(0)] => Some(a),
            [Some(0), _] => Some(b),
            _ => None,
        }
    }

    /// The operator and operands of `term`, written out or named, of two operands.
    fn binary(&self, term: Term) -> Option<(&'static str, Term, Term)> {
        self.operands(self.expanded(term))
    }

    /// `term` written as the remainder it is, or a product by `b` with what it
    /// multiplies where `b` is zero left out, by the remainders' definitions, which
    /// SMT-LIB gives for every divisor: `a` less `b` times the quotient, and `a` for a
    /// divisor of zero. A target that divides with a quotient of zero for a divisor of
    /// zero and takes the remainder by multiplying back and subtracting, and a pass that
    /// writes that as the remainder, give the solver one term.
    fn remainder(&self, term: Term) -> Option<Term> {
        let (op, first, second) = self.operands(term)?;
        match op {
            "bvmul" => {
                for (conditional, factor) in [(first, second), (second, first)] {
                    // Also under the low bits of the conditional, which are zero for zero.
                    let expanded = self.expanded(conditional);
                    let (bits, chosen) = match self.terms.low_of(expanded) {
                        Some((bits, operand)) => (bits, self.expanded(operand)),
                        None => (64, expanded),
                    };
                    let node = self.terms.node(chosen);
                    let (Some("ite"), &[test, _, value]) = (node.plain(), &*node.args) else {
                        continue;
                    };
                    if self
                        .zero_test(test)
                        .is_some_and(|tested| self.same(tested, factor))
                    {
                        let value = self.terms.low(value, bits);
                        let args = if conditional == first {
                            [value, factor]
                        } else {
                            [factor, value]
                        };
                        return Some(self.terms.apply("bvmul", &args));
                    }
                }
                None
            }
            "bvsub" => {
                let ("bvmul", x, y) = self.binary(second)? else {
                    return None;
                };
                [(x, y), (y, x)]
                    .into_iter()
                    .find_map(|(quotient, divisor)| {
                        let (division, dividend, by) = self.quotient(quotient)?;
                        let remainder = match division {
                            "bvudiv" => "bvurem",
                            "bvsdiv" => "bvsrem",
                            _ => return None,
                        };
                        (self.same(dividend, first) && self.same(by, divisor))
                            .then(|| self.terms.apply(remainder, &[first, divisor]))
                    })
            }
            _ => None,
        }
    }

    /// The division and operands of `term`, a quotient, or the low bits of an unsigned
    /// quotient whose dividend has no more bits, which are all of the quotient but for a
    /// divisor of zero, where the product by the divisor this is taken for is zero alike.
    fn quotient(&self, term: Term) -> Option<(&'static str, Term, Term)> {
        if let Some((bits, operand)) = self.terms.low_of(self.expanded(term)) {
            let (division, dividend, divisor) = self.binary(operand)?;
            let dividend_bits = self.terms.low_of(self.expanded(dividend));
            let narrow = dividend_bits.is_some_and(|(width, _)| width <= bits);
            return (division == "bvudiv" && narrow).then_some((division, dividend, divisor));
        }
        self.binary(term)
    }

    /// `x * k >> n` as the quotient of `x` by a constant `d` it is, for an `x` below `2^w`:
    /// where `k * d` is `2^n + e` with `e <= 2^(n - w)`, `x * k / 2^n` exceeds `x / d` by
    /// `x * e / (d * 2^n)`, which is less than `1 / d` and so reaches no next integer.
    fn constant_quotient(&self, term: Term) -> Option<Term> {
        let ("bvlshr", product, shift) = self.operands(term)? else {
            return None;
        };
        let shift = self.terms.word(shift).filter(|shift| *shift < 64)?;
        let product = self.expanded(product);
        let (bits, a, b) = if let Some((a, b)) = high_product(&self.terms, product) {
            (128, a, b)
        } else {
            let (bits, product) = self.terms.low_of(product).unwrap_or((64, product));
            let ("bvmul", a, b) = self.binary(product)? else {
                return None;
            };
            (bits, a, b)
        };
        let (dividend, factor) = match (self.terms.word(a), self.terms.word(b)) {
            (None, Some(factor)) => (a, u128::from(factor)),
            (Some(factor), None) => (b, u128::from(factor)),
            _ => return None,
        };
        let shift = if bits == 128 { 64 + shift } else { shift };
        let width = u64::from(self.width(dividend));
        let whole = bits == 128 || factor * ((1 << width) - 1) < 1 << bits;
        if !whole || factor < 2 || width > shift {
            return None;
        }
        let power = 1_u128 << shift;
        let divisor = u64::try_from(power.div_ceil(factor)).ok()?;
        let excess = factor * u128::from(divisor) - power;
        (divisor > 1 && excess <= 1 << (shift - width)).then(|| {
            self.terms
                .apply("bvudiv", &[dividend, self.terms.constant(divisor)])
        })
    }

    /// The bits `term` has at most, as its form shows.
    fn width(&self, term: Term) -> u32 {
        if let Some((bits, operand)) = self.terms.low_of(self.expanded(term)) {
            return bits.min(self.width(operand));
        }
        match self.binary(term) {
            Some(("bvlshr", a, by)) => match self.terms.word(by) {
                Some(by) => self
                    .width(a)
                    .saturating_sub(u32::try_from(by).unwrap_or(64)),
                None => 64,
            },
            _ => 64,
        }
    }

    /// `(ite (= b 0) a (rem a b))` as the remainder it is.
    fn guarded_remainder(&self, term: Term) -> Option<Term> {
        let node = self.terms.node(term);
        let (Some("ite"), &[test, then, otherwise]) = (node.plain(), &*node.args) else {
            return None;
        };
        let tested = self.zero_test(test)?;
        let (remainder, dividend, divisor) = self.binary(otherwise)?;
        (matches!(remainder, "bvurem" | "bvsrem")
            && self.same(dividend, then)
            && self.same(divisor, tested))
        .then_some(otherwise)
    }

    /// `term` written by what its low `bits` bits depend on, equal to it in those bits.
    fn narrow(&mut self, term: Term, bits: u32) -> Term {
        let node = self.terms.node(term);
        if let Op::Symbol(_) = node.op {
            return self.narrow_definition(term, bits).unwrap_or(term);
        }
        if let Some((inner, operand)) = self.terms.low_of(term)
            && inner >= bits
        {
            return self.narrow(operand, bits);
        }
        let mut args = node.args.to_vec();
        match node.plain() {
            // A product of two variables stays as it is: the word-level strategy reads it
            // as a function of its operands, which then must be the same in every context.
            Some("bvmul") if args.iter().all(|&arg| self.terms.word(arg).is_none()) => return term,
            Some("bvadd" | "bvsub" | "bvmul" | "bvor" | "bvxor") => {}
            Some("bvand") => {
                args.retain(|&arg| {
                    let value = self.terms.word(arg);
                    value.is_none_or(|value| value & mask(bits) != mask(bits))
                });
                match *args {
                    [] => return term,
                    [only] => return self.narrow(only, bits),
                    _ => {}
                }
            }
            Some("bvshl") => {
                args[0] = self.narrow(args[0], bits);
                return self.terms.with_args(term, &args);
            }
            _ => return term,
        }
        for arg in &mut args {
            *arg = self.narrow(*arg, bits);
        }
        self.terms.with_args(term, &args)
    }

    /// The name for the definition `name` written by its low `bits` bits, if that
    /// differs from it.
    fn narrow_definition(&mut self, name: Term, bits: u32) -> Option<Term> {
        if let Some(&found) = self.narrowed.get(&(name, bits)) {
            return found;
        }
        let &index = self.named.get(&name)?;
        if self.applied.contains_key(&index) {
            return None;
        }
        let body = self.definitions[index].body;
        let narrowed = self.narrow(body, bits);
        let found = (narrowed != body).then(|| match self.terms.node(narrowed).op {
            Op::Symbol(_) => narrowed,
            _ => self.define(narrowed),
        });
        self.narrowed.insert((name, bits), found);
        found
    }
}

#[cfg(test)]
mod tests;
