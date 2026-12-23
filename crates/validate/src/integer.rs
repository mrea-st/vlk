//! Each bit-vector of width w is an integer modulo 2^w. Linear integer arithmetic
//! decides products and quotients of constants, such as a division recovered from its
//! reciprocal, that the bit-vector strategies give up on.

use rustc_hash::FxHashMap;
use std::fmt::Write as _;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

pub(super) fn parse(text: &str) -> Option<Vec<Sexp>> {
    let mut stack: Vec<Vec<Sexp>> = vec![Vec::new()];
    let mut chars = text.char_indices().peekable();
    while let Some((start, c)) = chars.next() {
        match c {
            '(' => stack.push(Vec::new()),
            ')' => {
                let list = stack.pop()?;
                stack.last_mut()?.push(Sexp::List(list));
            }
            ';' => while chars.next_if(|&(_, c)| c != '\n').is_some() {},
            c if c.is_whitespace() => {}
            '|' => return None,
            _ => {
                let mut end = start + c.len_utf8();
                while let Some(&(at, c)) = chars.peek() {
                    if c.is_whitespace() || c == '(' || c == ')' {
                        break;
                    }
                    end = at + c.len_utf8();
                    chars.next();
                }
                stack
                    .last_mut()?
                    .push(Sexp::Atom(text[start..end].to_owned()));
            }
        }
    }
    let top = stack.pop()?;
    stack.is_empty().then_some(top)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sort {
    Bool,
    Bits(u32),
    /// An array of `element`-bit values indexed by `index`-bit ones, as
    /// memory is.
    Memory {
        index: u32,
        element: u32,
    },
}

impl Sort {
    fn integer(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Bits(_) => "Int",
            Self::Memory { .. } => "(Array Int Int)",
        }
    }
}

#[derive(Debug, Clone)]
enum Symbol {
    /// A value of the sort, known when it is a constant, with the bits that
    /// may be one, and what it is rounded from.
    Value(Sort, Option<u128>, u128, Option<Rounded>),
    Function(Vec<Sort>, Sort),
    /// Something with no translation, such as an unmodeled operation.
    Untranslated,
}

struct Term {
    text: String,
    sort: Sort,
    constant: Option<u128>,
    /// The bits of a bit-vector that may be one; all of them past `WIDEST`.
    ones: u128,
    rounded: Option<Rounded>,
}

/// A value that is `times * of / 2^shift` rounded down, where `of` is at most `most`.
#[derive(Debug, Clone)]
struct Rounded {
    of: String,
    most: u128,
    times: u128,
    shift: u32,
}

impl Rounded {
    fn times(self, factor: u128, width: u32) -> Option<Self> {
        let times = self.times.checked_mul(factor)?;
        (self.shift == 0 && self.most.checked_mul(times)? <= mask(width))
            .then_some(Self { times, ..self })
    }

    fn shifted(self, amount: u32) -> Self {
        Self {
            shift: self.shift + amount,
            ..self
        }
    }

    fn fits(&self, width: u32) -> bool {
        let most = self.most.checked_mul(self.times);
        most.is_some_and(|most| most.checked_shr(self.shift).unwrap_or(0) <= mask(width))
    }

    /// The value as a quotient by a whole number `d`. With `times * d = 2^shift + e` and
    /// `of = q * d + r`, the value is `q` where `r * 2^shift + of * e < d * 2^shift`,
    /// which holds for every `r < d` where `of * e < 2^shift`.
    fn quotient(&self) -> Option<String> {
        let power = 1u128.checked_shl(self.shift)?;
        let nearest = power.checked_div(self.times)?;
        [nearest, nearest + 1].into_iter().find_map(|divisor| {
            let more = self.times.checked_mul(divisor)?.checked_sub(power)?;
            (divisor > 1 && self.most.checked_mul(more)? < power)
                .then(|| format!("(div {} {divisor})", self.of))
        })
    }
}

impl Term {
    fn rounded(&self) -> Option<Rounded> {
        if self.rounded.is_some() {
            return self.rounded.clone();
        }
        // The bits that may be one are not known past `WIDEST`.
        matches!(self.sort, Sort::Bits(width) if width <= WIDEST).then(|| Rounded {
            of: self.text.clone(),
            most: self.ones,
            times: 1,
            shift: 0,
        })
    }

    /// The value shifted right.
    fn shifted(&self, amount: u32) -> String {
        if amount == 0 {
            return self.text.clone();
        }
        let quotient = self
            .rounded()
            .and_then(|rounded| rounded.shifted(amount).quotient());
        quotient.unwrap_or_else(|| format!("(div {} {})", self.text, power(amount)))
    }

    /// The `kept` bits from `low` up.
    fn field(&self, low: u32, kept: u32) -> String {
        let shifted = self.shifted(low);
        let rounded = self.rounded().map(|rounded| rounded.shifted(low));
        if rounded.is_some_and(|rounded| rounded.fits(kept)) {
            shifted
        } else {
            modulo(&shifted, kept)
        }
    }
}

const WIDEST: u32 = 128;

fn power(k: u32) -> String {
    // Base 10^9 digits, least significant first.
    let mut digits: Vec<u64> = vec![1];
    for _ in 0..k {
        let mut carry = 0;
        for digit in &mut digits {
            let doubled = *digit * 2 + carry;
            *digit = doubled % 1_000_000_000;
            carry = doubled / 1_000_000_000;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    let mut text = digits.last().expect("a digit").to_string();
    for digit in digits.iter().rev().skip(1) {
        write!(text, "{digit:09}").expect("writing to a String");
    }
    text
}

fn modulo(text: &str, width: u32) -> String {
    format!("(mod {text} {})", power(width))
}

fn signed(text: &str, width: u32) -> String {
    format!(
        "(ite (>= {text} {}) (- {text} {}) {text})",
        power(width - 1),
        power(width)
    )
}

fn mask(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}

/// The bits of `term` that `constant` keeps, as a sum of its runs of ones.
fn and_constant(term: &Term, constant: u128, width: u32) -> String {
    if constant == 0 {
        return "0".to_owned();
    }
    if constant == mask(width) {
        return term.text.clone();
    }
    let mut runs = Vec::new();
    let mut bit = 0;
    while bit < width {
        if constant >> bit & 1 == 0 {
            bit += 1;
            continue;
        }
        let low = bit;
        while bit < width && constant >> bit & 1 == 1 {
            bit += 1;
        }
        let kept = term.field(low, bit - low);
        runs.push(format!("(* {kept} {})", power(low)));
    }
    match runs.as_slice() {
        [one] => one.clone(),
        _ => format!("(+ {})", runs.join(" ")),
    }
}

struct Translation {
    symbols: FxHashMap<String, Symbol>,
    /// Functions of integers standing for operations that are not linear,
    /// with the number of operands each takes.
    unknown: std::cell::RefCell<std::collections::BTreeMap<String, usize>>,
}

impl Translation {
    fn sort(sexp: &Sexp) -> Option<Sort> {
        match sexp {
            Sexp::Atom(name) if name == "Bool" => Some(Sort::Bool),
            Sexp::List(items) => match items.as_slice() {
                [Sexp::Atom(underscore), Sexp::Atom(kind), Sexp::Atom(width)]
                    if underscore == "_" && kind == "BitVec" =>
                {
                    let width: u32 = width.parse().ok()?;
                    (width > 0).then_some(Sort::Bits(width))
                }
                [Sexp::Atom(array), index, element] if array == "Array" => {
                    let (Sort::Bits(index), Sort::Bits(element)) =
                        (Self::sort(index)?, Self::sort(element)?)
                    else {
                        return None;
                    };
                    Some(Sort::Memory { index, element })
                }
                _ => None,
            },
            Sexp::Atom(_) => None,
        }
    }

    fn literal(atom: &str) -> Option<(u128, u32)> {
        if let Some(hex) = atom.strip_prefix("#x") {
            let width = u32::try_from(hex.len()).ok()? * 4;
            (width <= WIDEST)
                .then(|| {
                    u128::from_str_radix(hex, 16)
                        .ok()
                        .map(|value| (value, width))
                })
                .flatten()
        } else if let Some(binary) = atom.strip_prefix("#b") {
            let width = u32::try_from(binary.len()).ok()?;
            (width <= WIDEST)
                .then(|| {
                    u128::from_str_radix(binary, 2)
                        .ok()
                        .map(|value| (value, width))
                })
                .flatten()
        } else {
            None
        }
    }

    fn constant(value: u128, width: u32) -> Term {
        Term {
            text: value.to_string(),
            sort: Sort::Bits(width),
            constant: Some(value),
            ones: value,
            rounded: None,
        }
    }

    fn bits(text: String, width: u32) -> Term {
        Self::bits_with(text, width, mask(width))
    }

    fn bits_with(text: String, width: u32, ones: u128) -> Term {
        Term {
            text,
            sort: Sort::Bits(width),
            constant: None,
            ones: ones & mask(width),
            rounded: None,
        }
    }

    fn boolean(text: String) -> Term {
        Term {
            text,
            sort: Sort::Bool,
            constant: None,
            ones: 0,
            rounded: None,
        }
    }

    fn other(text: String, sort: Sort) -> Term {
        Term {
            text,
            sort,
            constant: None,
            ones: match sort {
                Sort::Bits(width) => mask(width),
                _ => 0,
            },
            rounded: None,
        }
    }

    /// The operands' common width, when all are bit-vectors of one width.
    fn width(terms: &[Term]) -> Option<u32> {
        let Sort::Bits(width) = terms.first()?.sort else {
            return None;
        };
        terms
            .iter()
            .all(|term| term.sort == Sort::Bits(width))
            .then_some(width)
    }

    fn term(&self, sexp: &Sexp, scope: &FxHashMap<String, Sort>) -> Option<Term> {
        let items = match sexp {
            Sexp::Atom(atom) => return self.atom(atom, scope),
            Sexp::List(items) => items,
        };
        let (head, arguments) = items.split_first()?;
        match head {
            Sexp::Atom(underscore) if underscore == "_" => {
                // (_ bvN w)
                let [Sexp::Atom(value), Sexp::Atom(width)] = arguments else {
                    return None;
                };
                let value: u128 = value.strip_prefix("bv")?.parse().ok()?;
                let width: u32 = width.parse().ok()?;
                (width > 0 && width <= WIDEST && value <= mask(width))
                    .then(|| Self::constant(value, width))
            }
            Sexp::List(indexed) => {
                let [Sexp::Atom(underscore), Sexp::Atom(op), indices @ ..] = indexed.as_slice()
                else {
                    return None;
                };
                if underscore != "_" {
                    return None;
                }
                let indices: Vec<u32> = indices
                    .iter()
                    .map(|index| match index {
                        Sexp::Atom(number) => number.parse().ok(),
                        Sexp::List(_) => None,
                    })
                    .collect::<Option<_>>()?;
                let [operand] = arguments else {
                    return None;
                };
                let operand = self.term(operand, scope)?;
                let Sort::Bits(width) = operand.sort else {
                    return None;
                };
                let mut term = Self::indexed(op, &indices, &operand, width)?;
                if let Sort::Bits(wider) = term.sort {
                    term.constant = operand
                        .constant
                        .and_then(|value| Self::folded(op, &indices, value, width, wider));
                    term.ones = Self::folded(op, &indices, operand.ones, width, wider)
                        .unwrap_or(mask(wider));
                }
                Some(term)
            }
            Sexp::Atom(op) => {
                let terms: Vec<Term> = arguments
                    .iter()
                    .map(|argument| self.term(argument, scope))
                    .collect::<Option<_>>()?;
                self.apply(op, &terms)
            }
        }
    }

    fn atom(&self, atom: &str, scope: &FxHashMap<String, Sort>) -> Option<Term> {
        if let Some((value, width)) = Self::literal(atom) {
            return Some(Self::constant(value, width));
        }
        if atom == "true" || atom == "false" {
            return Some(Self::boolean(atom.to_owned()));
        }
        if let Some(sort) = scope.get(atom) {
            return Some(Self::other(atom.to_owned(), *sort));
        }
        match self.symbols.get(atom)? {
            Symbol::Value(sort, constant, ones, rounded) => Some(Term {
                text: atom.to_owned(),
                sort: *sort,
                constant: *constant,
                ones: *ones,
                rounded: rounded.clone(),
            }),
            Symbol::Function(..) | Symbol::Untranslated => None,
        }
    }

    /// An extraction or extension of the constant `value`, so a product
    /// with it stays linear; the same for the bits that may be one.
    fn folded(op: &str, indices: &[u32], value: u128, width: u32, result: u32) -> Option<u128> {
        if width.max(result) > WIDEST {
            return None;
        }
        match (op, indices) {
            ("extract", &[_, low]) => Some(value >> low & mask(result)),
            ("zero_extend", _) => Some(value),
            ("sign_extend", _) if value >> (width - 1) & 1 == 1 => {
                Some(value | (mask(result) ^ mask(width)))
            }
            ("sign_extend", _) => Some(value),
            _ => None,
        }
    }

    fn indexed(op: &str, indices: &[u32], operand: &Term, width: u32) -> Option<Term> {
        let text = &operand.text;
        match (op, indices) {
            ("extract", &[high, low]) if low <= high && high < width => {
                let kept = high - low + 1;
                if low == 0 && kept == width {
                    return Some(Self::bits(text.clone(), width));
                }
                let rounded = operand.rounded().map(|rounded| rounded.shifted(low));
                let mut term = Self::bits(operand.field(low, kept), kept);
                term.rounded = rounded.filter(|rounded| rounded.fits(kept));
                Some(term)
            }
            ("zero_extend", &[added]) => {
                let mut term = Self::bits(text.clone(), width + added);
                term.rounded = operand.rounded();
                Some(term)
            }
            ("sign_extend", &[added]) => {
                let wider = width + added;
                if added == 0 {
                    return Some(Self::bits(text.clone(), width));
                }
                Some(Self::bits(
                    format!(
                        "(ite (>= {text} {}) (+ {text} (- {} {})) {text})",
                        power(width - 1),
                        power(wider),
                        power(width)
                    ),
                    wider,
                ))
            }
            ("rotate_left" | "rotate_right", &[amount]) => {
                let amount = amount % width;
                let left = if op == "rotate_left" {
                    amount
                } else {
                    (width - amount) % width
                };
                if left == 0 {
                    return Some(Self::bits(text.clone(), width));
                }
                Some(Self::bits(
                    format!(
                        "(+ {} (div {text} {}))",
                        modulo(&format!("(* {text} {})", power(left)), width),
                        power(width - left)
                    ),
                    width,
                ))
            }
            _ => None,
        }
    }

    fn apply(&self, op: &str, terms: &[Term]) -> Option<Term> {
        let texts: Vec<&str> = terms.iter().map(|term| term.text.as_str()).collect();
        match op {
            "not" | "and" | "or" | "xor" | "=>" if terms.iter().all(|t| t.sort == Sort::Bool) => {
                if op == "not" && terms.len() != 1 {
                    return None;
                }
                Some(Self::boolean(format!("({op} {})", texts.join(" "))))
            }
            // Arrays over integers may differ where their values agree
            // modulo 2^w, so their equality has no translation.
            "=" | "distinct" => {
                let sort = terms.first()?.sort;
                (terms.len() >= 2
                    && !matches!(sort, Sort::Memory { .. })
                    && terms.iter().all(|t| t.sort == sort))
                .then(|| Self::boolean(format!("({op} {})", texts.join(" "))))
            }
            "select" => {
                let [memory, at] = terms else {
                    return None;
                };
                let Sort::Memory { index, element } = memory.sort else {
                    return None;
                };
                // Any integer an array holds stands for its value modulo 2^w.
                (at.sort == Sort::Bits(index)).then(|| {
                    Self::bits(
                        modulo(&format!("(select {} {})", memory.text, at.text), element),
                        element,
                    )
                })
            }
            "store" => {
                let [memory, at, value] = terms else {
                    return None;
                };
                let Sort::Memory { index, element } = memory.sort else {
                    return None;
                };
                (at.sort == Sort::Bits(index) && value.sort == Sort::Bits(element)).then(|| {
                    Self::other(
                        format!("(store {} {} {})", memory.text, at.text, value.text),
                        memory.sort,
                    )
                })
            }
            "ite" => {
                let [condition, then, otherwise] = terms else {
                    return None;
                };
                (condition.sort == Sort::Bool && then.sort == otherwise.sort).then(|| {
                    let mut term = Self::other(
                        format!("(ite {} {} {})", condition.text, then.text, otherwise.text),
                        then.sort,
                    );
                    term.ones = then.ones | otherwise.ones;
                    term
                })
            }
            "concat" => {
                let [upper, lower] = terms else {
                    return None;
                };
                let (Sort::Bits(high), Sort::Bits(low)) = (upper.sort, lower.sort) else {
                    return None;
                };
                let ones = if high + low <= WIDEST {
                    upper.ones << low | lower.ones
                } else {
                    u128::MAX
                };
                Some(Self::bits_with(
                    format!("(+ (* {} {}) {})", upper.text, power(low), lower.text),
                    high + low,
                    ones,
                ))
            }
            _ => {
                if let Some(Symbol::Function(parameters, result)) = self.symbols.get(op) {
                    let sorts: Vec<Sort> = terms.iter().map(|t| t.sort).collect();
                    return (sorts == *parameters)
                        .then(|| Self::other(format!("({op} {})", texts.join(" ")), *result));
                }
                let width = Self::width(terms)?;
                Self::bit_vector(op, terms, &texts, width)
                    .or_else(|| self.unknown(op, &texts, width))
            }
        }
    }

    /// A non-linear bit-vector operation as an unknown function of its operands: a proof
    /// that holds for every such function holds for the operation, and only proofs are taken.
    fn unknown(&self, op: &str, texts: &[&str], width: u32) -> Option<Term> {
        const NOT_LINEAR: [&str; 11] = [
            "bvmul", "bvshl", "bvlshr", "bvashr", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod",
            "bvand", "bvor",
        ];
        if !NOT_LINEAR.contains(&op) && op != "bvxor" {
            return None;
        }
        let name = format!("{op}{width}_{}", texts.len());
        self.unknown.borrow_mut().insert(name.clone(), texts.len());
        Some(Self::bits(
            modulo(&format!("({name} {})", texts.join(" ")), width),
            width,
        ))
    }

    fn bit_vector(op: &str, terms: &[Term], texts: &[&str], width: u32) -> Option<Term> {
        let comparison = |relation: &str, signed_operands: bool| {
            let [lhs, rhs] = texts else {
                return None;
            };
            let (lhs, rhs) = if signed_operands {
                (signed(lhs, width), signed(rhs, width))
            } else {
                ((*lhs).to_owned(), (*rhs).to_owned())
            };
            Some(Self::boolean(format!("({relation} {lhs} {rhs})")))
        };
        let by_constant = || -> Option<(&str, u128)> {
            let [lhs, rhs] = terms else {
                return None;
            };
            Some((lhs.text.as_str(), rhs.constant?))
        };
        match op {
            "bvult" => comparison("<", false),
            "bvule" => comparison("<=", false),
            "bvugt" => comparison(">", false),
            "bvuge" => comparison(">=", false),
            "bvslt" => comparison("<", true),
            "bvsle" => comparison("<=", true),
            "bvsgt" => comparison(">", true),
            "bvsge" => comparison(">=", true),
            "bvadd" if terms.len() >= 2 => Some(Self::bits(
                modulo(&format!("(+ {})", texts.join(" ")), width),
                width,
            )),
            "bvsub" if terms.len() == 2 => Some(Self::bits(
                modulo(&format!("(- {})", texts.join(" ")), width),
                width,
            )),
            "bvneg" if terms.len() == 1 => Some(Self::bits(
                modulo(&format!("(- {})", texts[0]), width),
                width,
            )),
            "bvnot" if terms.len() == 1 => Some(Self::bits(
                format!("(- {} 1 {})", power(width), texts[0]),
                width,
            )),
            "bvmul" if terms.len() >= 2 => {
                let variables: Vec<&Term> = terms.iter().filter(|t| t.constant.is_none()).collect();
                if variables.len() > 1 {
                    return None;
                }
                // The zeros at the low ends of the factors add up.
                let zeros: u32 = terms.iter().map(|term| term.ones.trailing_zeros()).sum();
                let ones = if width <= WIDEST {
                    !mask(zeros)
                } else {
                    mask(width)
                };
                let product = modulo(&format!("(* {})", texts.join(" ")), width);
                let mut term = Self::bits_with(product, width, ones);
                let factor = terms
                    .iter()
                    .filter_map(|term| term.constant)
                    .try_fold(1u128, u128::checked_mul);
                term.rounded = match (variables.as_slice(), factor) {
                    ([variable], Some(factor)) => variable
                        .rounded()
                        .and_then(|rounded| rounded.times(factor, width)),
                    _ => None,
                };
                Some(term)
            }
            // Operands no bit of which can both be one add up, as they do
            // when bytes are put together into a word.
            "bvor" | "bvxor"
                if width <= WIDEST && terms.iter().filter(|t| t.constant.is_none()).count() > 1 =>
            {
                let mut seen = 0u128;
                for term in terms {
                    if seen & term.ones != 0 {
                        return None;
                    }
                    seen |= term.ones;
                }
                Some(Self::bits_with(
                    format!("(+ {})", texts.join(" ")),
                    width,
                    seen,
                ))
            }
            "bvand" | "bvor" | "bvxor" if terms.len() >= 2 => {
                let mut constant = match op {
                    "bvand" => mask(width),
                    _ => 0,
                };
                let mut variable = None;
                for term in terms {
                    match term.constant {
                        Some(value) => {
                            constant = match op {
                                "bvand" => constant & value,
                                "bvor" => constant | value,
                                _ => constant ^ value,
                            }
                        }
                        None if variable.is_none() => variable = Some(term),
                        None => return None,
                    }
                }
                let Some(variable) = variable else {
                    return Some(Self::constant(constant, width));
                };
                let kept = and_constant(variable, constant, width);
                let variable = &variable.text;
                let ones =
                    terms
                        .iter()
                        .fold(if op == "bvand" { mask(width) } else { 0 }, |ones, term| {
                            if op == "bvand" {
                                ones & term.ones
                            } else {
                                ones | term.ones
                            }
                        });
                Some(Self::bits_with(
                    match op {
                        "bvand" => kept,
                        "bvor" => format!("(- (+ {variable} {constant}) {kept})"),
                        _ => format!("(- (+ {variable} {constant}) (* 2 {kept}))"),
                    },
                    width,
                    ones,
                ))
            }
            "bvshl" | "bvlshr" | "bvashr" => {
                let (value, amount) = by_constant()?;
                if amount >= u128::from(width) {
                    return Some(match op {
                        "bvashr" => Self::bits(
                            format!("(ite (>= {value} {}) {} 0)", power(width - 1), mask(width)),
                            width,
                        ),
                        _ => Self::constant(0, width),
                    });
                }
                let amount = amount as u32;
                let scale = power(amount);
                let ones = terms[0].ones;
                let ones = match op {
                    _ if width > WIDEST => mask(width),
                    "bvshl" => ones << amount,
                    "bvlshr" => ones >> amount,
                    _ => mask(width),
                };
                let mut term = Self::bits_with(
                    match op {
                        "bvshl" => modulo(&format!("(* {value} {scale})"), width),
                        "bvlshr" => terms[0].shifted(amount),
                        _ => modulo(&format!("(div {} {scale})", signed(value, width)), width),
                    },
                    width,
                    ones,
                );
                if op == "bvlshr" {
                    term.rounded = terms[0].rounded().map(|rounded| rounded.shifted(amount));
                }
                Some(term)
            }
            "bvudiv" | "bvurem" => {
                let (value, divisor) = by_constant()?;
                Some(match (op, divisor) {
                    ("bvudiv", 0) => Self::constant(mask(width), width),
                    ("bvurem", 0) => Self::bits(value.to_owned(), width),
                    ("bvudiv", _) => Self::bits(format!("(div {value} {divisor})"), width),
                    _ => Self::bits(format!("(mod {value} {divisor})"), width),
                })
            }
            "bvsdiv" | "bvsrem" => {
                let (value, divisor) = by_constant()?;
                let negative = divisor >> (width - 1) & 1 == 1;
                if divisor == 0 || (width == WIDEST && negative) {
                    return None;
                }
                // The divisor's absolute value, from its two's complement.
                let magnitude = if negative {
                    mask(width) - divisor + 1
                } else {
                    divisor
                };
                let dividend = signed(value, width);
                // Truncated toward zero, as the signed division is.
                let quotient = format!(
                    "(ite (>= {dividend} 0) (div {dividend} {magnitude}) (- (div (- {dividend}) {magnitude})))"
                );
                let quotient = if negative {
                    format!("(- {quotient})")
                } else {
                    quotient
                };
                let result = if op == "bvsdiv" {
                    quotient
                } else {
                    let signed_divisor = if negative {
                        format!("(- {magnitude})")
                    } else {
                        magnitude.to_string()
                    };
                    format!("(- {dividend} (* {signed_divisor} {quotient}))")
                };
                Some(Self::bits(modulo(&result, width), width))
            }
            _ => None,
        }
    }
}

pub(super) fn translate(query: &str) -> Option<String> {
    let commands = parse(query)?;
    let mut translation = Translation {
        symbols: FxHashMap::default(),
        unknown: std::cell::RefCell::default(),
    };
    let mut script = String::new();
    for command in &commands {
        let Sexp::List(items) = command else {
            return None;
        };
        let [Sexp::Atom(keyword), rest @ ..] = items.as_slice() else {
            return None;
        };
        match (keyword.as_str(), rest) {
            ("set-option", _) => {
                writeln!(script, "{}", print(command)).expect("writing to a String");
            }
            ("declare-const", [Sexp::Atom(name), sort])
            | ("declare-fun", [Sexp::Atom(name), Sexp::List(_), sort])
                if !matches!(rest, [_, Sexp::List(parameters), _] if !parameters.is_empty()) =>
            {
                match Translation::sort(sort) {
                    Some(Sort::Bool) => {
                        writeln!(script, "(declare-const {name} Bool)")
                            .expect("writing to a String");
                        translation
                            .symbols
                            .insert(name.clone(), Symbol::Value(Sort::Bool, None, 0, None));
                    }
                    Some(Sort::Bits(width)) => {
                        writeln!(
                            script,
                            "(declare-const {name} Int)\n(assert (and (<= 0 {name}) (< {name} {})))",
                            power(width)
                        )
                        .expect("writing to a String");
                        translation.symbols.insert(
                            name.clone(),
                            Symbol::Value(Sort::Bits(width), None, mask(width), None),
                        );
                    }
                    Some(memory @ Sort::Memory { .. }) => {
                        writeln!(script, "(declare-const {name} {})", memory.integer())
                            .expect("writing to a String");
                        translation
                            .symbols
                            .insert(name.clone(), Symbol::Value(memory, None, 0, None));
                    }
                    None => {
                        translation
                            .symbols
                            .insert(name.clone(), Symbol::Untranslated);
                    }
                }
            }
            ("declare-fun", [Sexp::Atom(name), ..]) => {
                translation
                    .symbols
                    .insert(name.clone(), Symbol::Untranslated);
            }
            ("define-fun", [Sexp::Atom(name), Sexp::List(parameters), sort, body]) => {
                let defined = (|| {
                    let result = Translation::sort(sort)?;
                    let mut scope = FxHashMap::default();
                    let mut declared = Vec::new();
                    let mut sorts = Vec::new();
                    for parameter in parameters {
                        let Sexp::List(pair) = parameter else {
                            return None;
                        };
                        let [Sexp::Atom(parameter), sort] = pair.as_slice() else {
                            return None;
                        };
                        let sort = Translation::sort(sort)?;
                        scope.insert(parameter.clone(), sort);
                        sorts.push(sort);
                        declared.push(format!("({parameter} {})", sort.integer()));
                    }
                    let term = translation.term(body, &scope)?;
                    (term.sort == result).then_some((term, result, declared, sorts))
                })();
                match defined {
                    Some((term, result, declared, sorts)) => {
                        writeln!(
                            script,
                            "(define-fun {name} ({}) {} {})",
                            declared.join(" "),
                            result.integer(),
                            term.text
                        )
                        .expect("writing to a String");
                        let symbol = if parameters.is_empty() {
                            Symbol::Value(result, term.constant, term.ones, term.rounded)
                        } else {
                            Symbol::Function(sorts, result)
                        };
                        translation.symbols.insert(name.clone(), symbol);
                    }
                    None => {
                        translation
                            .symbols
                            .insert(name.clone(), Symbol::Untranslated);
                    }
                }
            }
            ("assert", [assertion]) => {
                let term = translation.term(assertion, &FxHashMap::default())?;
                if term.sort != Sort::Bool {
                    return None;
                }
                writeln!(script, "(assert {})", term.text).expect("writing to a String");
            }
            _ => return None,
        }
    }
    // Options come before the declarations of the unknown functions.
    let options: String = script
        .lines()
        .take_while(|line| line.starts_with("(set-option"))
        .map(|line| format!("{line}\n"))
        .collect();
    let mut translated = options.clone();
    for (name, arity) in translation.unknown.borrow().iter() {
        writeln!(
            translated,
            "(declare-fun {name} ({}) Int)",
            vec!["Int"; *arity].join(" ")
        )
        .expect("writing to a String");
    }
    translated.push_str(&script[options.len()..]);
    Some(translated)
}

pub(super) fn print(sexp: &Sexp) -> String {
    match sexp {
        Sexp::Atom(atom) => atom.clone(),
        Sexp::List(items) => format!(
            "({})",
            items.iter().map(print).collect::<Vec<_>>().join(" ")
        ),
    }
}

#[cfg(test)]
mod tests;
