//! Terms of the solver's language as a graph. Equal terms are one node, so that two are
//! compared as numbers, and one read many times is kept once.

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use rustc_hash::FxHashMap;

/// A node of the [`Terms`] it was made in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Term(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sort {
    Bool,
    Bits(u32),
    /// From 64-bit addresses to bytes.
    Memory,
    Float(Format),
    Real,
    /// How an operation rounds.
    Rounding,
}

impl fmt::Display for Sort {
    fn fmt(&self, out: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Bool => out.write_str("Bool"),
            Self::Bits(width) => write!(out, "(_ BitVec {width})"),
            Self::Memory => out.write_str("(Array (_ BitVec 64) (_ BitVec 8))"),
            Self::Float(Format {
                exponent,
                significand,
            }) => write!(out, "(_ FloatingPoint {exponent} {significand})"),
            Self::Real => out.write_str("Real"),
            Self::Rounding => out.write_str("RoundingMode"),
        }
    }
}

/// The bits of the exponent and of the significand of a floating-point number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Format {
    pub exponent: u32,
    pub significand: u32,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    /// A constant of the node's width.
    Number(u128),
    /// A name, or the function it names where it has arguments.
    Symbol(Rc<str>),
    /// An operator written as its name.
    Plain(&'static str),
    /// An operator and the numbers it is indexed by.
    Indexed(&'static str, Box<[u32]>),
    /// The last argument, in which each symbol of the first half of the others stands for the
    /// term in its place in the second half.
    Let,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Node {
    pub op: Op,
    pub args: Box<[Term]>,
    pub sort: Sort,
}

impl Node {
    /// The name of the operator, where it has no indices.
    pub fn plain(&self) -> Option<&'static str> {
        match self.op {
            Op::Plain(op) => Some(op),
            _ => None,
        }
    }

    /// The value of a constant.
    pub fn number(&self) -> Option<u128> {
        match self.op {
            Op::Number(value) => Some(value),
            _ => None,
        }
    }
}

#[derive(Default)]
struct Graph {
    nodes: Vec<Rc<Node>>,
    known: FxHashMap<Rc<Node>, Term>,
    /// Where the bits of a number are to have a name, those names and the numbers.
    encodings: Option<Vec<(Term, Term)>>,
}

/// A name for the bits of a number.
pub struct Encoding {
    pub name: String,
    pub number: String,
    pub format: Format,
}

#[derive(Default)]
pub struct Terms(RefCell<Graph>);

impl Terms {
    fn make(&self, op: Op, args: &[Term], sort: Sort) -> Term {
        let node = Node {
            op,
            args: args.into(),
            sort,
        };
        let mut graph = self.0.borrow_mut();
        if let Some(&term) = graph.known.get(&node) {
            return term;
        }
        let term = Term(u32::try_from(graph.nodes.len()).expect("fewer than 2^32 terms"));
        let node = Rc::new(node);
        graph.nodes.push(Rc::clone(&node));
        graph.known.insert(node, term);
        term
    }

    pub fn node(&self, term: Term) -> Rc<Node> {
        Rc::clone(&self.0.borrow().nodes[term.0 as usize])
    }

    /// `term` with other arguments of the same sorts.
    pub fn with_args(&self, term: Term, args: &[Term]) -> Term {
        let node = self.node(term);
        if *node.args == *args {
            return term;
        }
        self.make(node.op.clone(), args, node.sort)
    }

    pub fn sort(&self, term: Term) -> Sort {
        self.0.borrow().nodes[term.0 as usize].sort
    }

    pub fn width(&self, term: Term) -> u32 {
        match self.sort(term) {
            Sort::Bits(width) => width,
            sort => panic!("a term of sort {sort:?} has no width"),
        }
    }

    pub fn number(&self, value: u128, width: u32) -> Term {
        self.make(Op::Number(value), &[], Sort::Bits(width))
    }

    pub fn constant(&self, value: u64) -> Term {
        self.number(value.into(), 64)
    }

    pub fn zeros(&self, width: u32) -> Term {
        self.number(0, width)
    }

    pub fn ones(&self, width: u32) -> Term {
        self.number(u128::MAX >> (128 - width), width)
    }

    pub fn symbol(&self, name: &str, sort: Sort) -> Term {
        self.make(Op::Symbol(name.into()), &[], sort)
    }

    pub fn boolean(&self, value: bool) -> Term {
        self.symbol(if value { "true" } else { "false" }, Sort::Bool)
    }

    /// The function `name`, declared or defined elsewhere, of terms.
    pub fn function(&self, name: &str, args: &[Term], sort: Sort) -> Term {
        self.make(Op::Symbol(name.into()), args, sort)
    }

    /// The byte of `memory` at an address.
    pub fn select(&self, memory: Term, address: Term) -> Term {
        self.make(Op::Plain("select"), &[memory, address], Sort::Bits(8))
    }

    /// `op` of terms, giving one of the sort of the first.
    pub fn apply(&self, op: &'static str, args: &[Term]) -> Term {
        self.make(Op::Plain(op), args, self.sort(args[0]))
    }

    /// Whether `op` holds of terms.
    pub fn test(&self, op: &'static str, args: &[Term]) -> Term {
        self.make(Op::Plain(op), args, Sort::Bool)
    }

    pub fn equal(&self, a: Term, b: Term) -> Term {
        self.test("=", &[a, b])
    }

    pub fn not(&self, test: Term) -> Term {
        self.test("not", &[test])
    }

    /// Whether all of `tests` hold.
    pub fn every(&self, tests: &[Term]) -> Term {
        if tests.is_empty() {
            return self.symbol("(and true )", Sort::Bool);
        }
        self.test("and", &[&[self.boolean(true)], tests].concat())
    }

    pub fn choose(&self, test: Term, then: Term, otherwise: Term) -> Term {
        self.make(Op::Plain("ite"), &[test, then, otherwise], self.sort(then))
    }

    pub fn concat(&self, parts: &[Term]) -> Term {
        let width = parts.iter().map(|&part| self.width(part)).sum();
        self.make(Op::Plain("concat"), parts, Sort::Bits(width))
    }

    pub fn extract(&self, term: Term, high: u32, low: u32) -> Term {
        self.make(
            Op::Indexed("extract", [high, low].into()),
            &[term],
            Sort::Bits(high - low + 1),
        )
    }

    /// Whether bit `index` of `term` is set.
    pub fn set(&self, term: Term, index: u32) -> Term {
        self.equal(self.extract(term, index, index), self.number(1, 1))
    }

    pub fn zero_extend(&self, term: Term, by: u32) -> Term {
        self.extend("zero_extend", term, by)
    }

    /// `term` with `by` more bits above, as `op` fills them.
    pub fn extend(&self, op: &'static str, term: Term, by: u32) -> Term {
        self.make(
            Op::Indexed(op, [by].into()),
            &[term],
            Sort::Bits(self.width(term) + by),
        )
    }

    /// The low `bits` bits of a word, with zeros above.
    pub fn low(&self, term: Term, bits: u32) -> Term {
        match bits {
            0 => self.constant(0),
            64.. => term,
            _ => self.field(term, 0, bits),
        }
    }

    /// The value of a constant word.
    pub fn word(&self, term: Term) -> Option<u64> {
        let node = self.node(term);
        let value = node.number()?;
        (node.sort == Sort::Bits(64)).then(|| u64::try_from(value).expect("64 bits"))
    }

    /// The number of bits and the word that `term` is the low bits of, with zeros above.
    pub fn low_of(&self, term: Term) -> Option<(u32, Term)> {
        let (extension, part) = self.indexed("zero_extend", term)?;
        let (extract, whole) = self.indexed("extract", part)?;
        match (&*extension, &*extract) {
            (&[above], &[high, 0])
                if above > 0 && above + high + 1 == 64 && self.sort(whole) == Sort::Bits(64) =>
            {
                Some((high + 1, whole))
            }
            _ => None,
        }
    }

    /// The indices and the argument of `term` where its operator is the indexed `op`.
    pub fn indexed(&self, op: &str, term: Term) -> Option<(Box<[u32]>, Term)> {
        let node = self.node(term);
        match (&node.op, &*node.args) {
            (Op::Indexed(name, indices), &[arg]) if *name == op => Some((indices.clone(), arg)),
            _ => None,
        }
    }

    /// The low `bits` bits of a word, with copies of the highest of them above.
    pub fn signed(&self, term: Term, bits: u32) -> Term {
        if bits >= 64 {
            return term;
        }
        self.extend("sign_extend", self.extract(term, bits - 1, 0), 64 - bits)
    }

    /// The `bits` bits of a word from `offset`, as a word.
    pub fn field(&self, term: Term, offset: u32, bits: u32) -> Term {
        self.zero_extend(self.extract(term, offset + bits - 1, offset), 64 - bits)
    }

    /// `op` of terms, rounded by `mode`.
    pub fn rounded(&self, op: &'static str, mode: &str, args: &[Term]) -> Term {
        let mode = self.symbol(mode, Sort::Rounding);
        self.make(Op::Plain(op), &[&[mode], args].concat(), self.sort(args[0]))
    }

    /// The number of these bits.
    pub fn float(&self, bits: Term, format: Format) -> Term {
        self.to_format("to_fp", &[bits], format)
    }

    /// The number of this format nearest to `value` by `mode`.
    pub fn converted(&self, op: &'static str, mode: &str, value: Term, format: Format) -> Term {
        self.to_format(op, &[self.symbol(mode, Sort::Rounding), value], format)
    }

    fn to_format(&self, op: &'static str, args: &[Term], format: Format) -> Term {
        let indices = [format.exponent, format.significand];
        self.make(Op::Indexed(op, indices.into()), args, Sort::Float(format))
    }

    /// The number of this sign, exponent and fraction.
    pub fn composed(&self, sign: Term, exponent: Term, fraction: Term) -> Term {
        let format = Format {
            exponent: self.width(exponent),
            significand: self.width(fraction) + 1,
        };
        self.make(
            Op::Plain("fp"),
            &[sign, exponent, fraction],
            Sort::Float(format),
        )
    }

    /// The special value `name` of a format.
    pub fn special(&self, name: &str, format: Format) -> Term {
        let Format {
            exponent,
            significand,
        } = format;
        self.symbol(
            &format!("(_ {name} {exponent} {significand})"),
            Sort::Float(format),
        )
    }

    /// The bits of a number.
    pub fn encoding(&self, number: Term) -> Term {
        let Sort::Float(format) = self.sort(number) else {
            panic!("only a number has an encoding");
        };
        let bits = Sort::Bits(format.exponent + format.significand);
        let Some(named) = self.0.borrow_mut().encodings.take() else {
            return self.make(Op::Plain("fp.to_ieee_bv"), &[number], bits);
        };
        let mut named = named;
        let known = named.iter().find(|(_, other)| *other == number);
        let name = match known {
            Some((name, _)) => *name,
            None => {
                let name = self.symbol(&format!("encoding{}_", named.len()), bits);
                named.push((name, number));
                name
            }
        };
        self.0.borrow_mut().encodings = Some(named);
        name
    }

    /// Terms that name the bits of numbers instead of computing them: no operation of the
    /// standard does.
    pub fn with_named_encodings() -> Self {
        let terms = Self::default();
        terms.0.borrow_mut().encodings = Some(Vec::new());
        terms
    }

    /// The names given to the bits of numbers, in order: a number reads only earlier ones.
    pub fn encodings(&self) -> Vec<Encoding> {
        let named = self.0.borrow().encodings.clone().unwrap_or_default();
        let encoding = |(name, number): (Term, Term)| {
            let Sort::Float(format) = self.sort(number) else {
                panic!("only a number has an encoding");
            };
            Encoding {
                name: self.text(name),
                number: self.text(number),
                format,
            }
        };
        named.into_iter().map(encoding).collect()
    }

    /// The integer of `width` bits nearest to a number by `mode`.
    pub fn integer(&self, op: &'static str, mode: &str, number: Term, width: u32) -> Term {
        self.make(
            Op::Indexed(op, [width].into()),
            &[self.symbol(mode, Sort::Rounding), number],
            Sort::Bits(width),
        )
    }

    /// `body` with each symbol standing for the term beside it.
    pub fn bound(&self, bindings: &[(Term, Term)], body: Term) -> Term {
        let (names, values): (Vec<Term>, Vec<Term>) = bindings.iter().copied().unzip();
        let args: Vec<Term> = names.into_iter().chain(values).chain([body]).collect();
        self.make(Op::Let, &args, self.sort(body))
    }

    /// `term` as text.
    pub fn text(&self, term: Term) -> String {
        let mut text = String::new();
        self.0
            .borrow()
            .write(term, &mut text)
            .expect("writing to a String");
        text
    }

    /// Whether `term` takes at most `limit` bytes as text.
    pub fn is_short(&self, term: Term, limit: usize) -> bool {
        struct Room(usize);
        impl fmt::Write for Room {
            fn write_str(&mut self, text: &str) -> fmt::Result {
                self.0 = self.0.checked_sub(text.len()).ok_or(fmt::Error)?;
                Ok(())
            }
        }
        self.0.borrow().write(term, &mut Room(limit)).is_ok()
    }
}

impl Graph {
    fn write(&self, term: Term, out: &mut impl fmt::Write) -> fmt::Result {
        let Node { op, args, sort } = &*self.nodes[term.0 as usize];
        match op {
            Op::Number(value) => {
                let Sort::Bits(width) = sort else {
                    panic!("a constant of sort {sort:?}");
                };
                return write!(out, "(_ bv{value} {width})");
            }
            Op::Symbol(name) if args.is_empty() => return out.write_str(name),
            Op::Symbol(name) => write!(out, "({name}")?,
            Op::Let => {
                let (body, bindings) = args.split_last().expect("a body");
                let (names, values) = bindings.split_at(bindings.len() / 2);
                out.write_str("(let (")?;
                for (at, (&name, &value)) in names.iter().zip(values).enumerate() {
                    out.write_str(if at > 0 { " (" } else { "(" })?;
                    self.write(name, out)?;
                    out.write_char(' ')?;
                    self.write(value, out)?;
                    out.write_char(')')?;
                }
                out.write_str(") ")?;
                self.write(*body, out)?;
                out.write_char(')')?;
                return Ok(());
            }
            Op::Plain(op) => write!(out, "({op}")?,
            Op::Indexed(op, indices) => {
                write!(out, "((_ {op}")?;
                for index in indices {
                    write!(out, " {index}")?;
                }
                out.write_char(')')?;
            }
        }
        for &arg in args {
            out.write_char(' ')?;
            self.write(arg, out)?;
        }
        out.write_char(')')?;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
