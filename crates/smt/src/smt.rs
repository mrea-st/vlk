use rustc_hash::FxHashSet;
use std::collections::BTreeMap;
use std::io::BufReader;
use std::process::{Command, Stdio};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::{BinOp, Cond, Expr, LaneOp, Operation, Select, Stmt, StmtKind};

use term::{Encoding, Sort, Term, Terms};

#[cfg(test)]
mod agreement_tests;
#[cfg(test)]
mod c;
#[cfg(test)]
mod coverage;
mod floating;
mod integer;
mod program;
#[cfg(test)]
mod render_tests;
#[cfg(test)]
mod rewrite_tests;
pub mod term;
#[cfg(test)]
mod tests;

pub const CONDITIONS: [Cond; 14] = [
    Cond::Eq,
    Cond::Ne,
    Cond::Cs,
    Cond::Cc,
    Cond::Hi,
    Cond::Ls,
    Cond::Ge,
    Cond::Lt,
    Cond::Gt,
    Cond::Le,
    Cond::Mi,
    Cond::Pl,
    Cond::Vs,
    Cond::Vc,
];

pub fn constant(value: u64) -> String {
    format!("(_ bv{value} 64)")
}

/// The text of what `build` makes of the word `value`.
fn of_word(value: &str, build: impl FnOnce(&Terms, Term) -> Term) -> String {
    let terms = Terms::default();
    terms.text(build(&terms, terms.symbol(value, Sort::Bits(64))))
}

pub fn low(value: &str, bits: u32) -> String {
    of_word(value, |terms, value| terms.low(value, bits))
}

/// Where a target with pointers of `pointer_bits` bits finds the byte at `address`: its
/// address space is circular.
pub fn wrapped(address: &str, pointer_bits: u32) -> String {
    low(address, pointer_bits)
}

pub fn signed(value: &str, bits: u32) -> String {
    of_word(value, |terms, value| terms.signed(value, bits))
}

pub fn condition(cond: Cond, a: &str, b: &str, bits: u32) -> String {
    let terms = Terms::default();
    let [a, b] = [a, b].map(|value| terms.symbol(value, Sort::Bits(64)));
    terms.text(holds(&terms, cond, a, b, bits))
}

/// Whether `cond` holds between the low `bits` bits of two words.
pub fn holds(t: &Terms, cond: Cond, a: Term, b: Term, bits: u32) -> Term {
    let [a, b] = [a, b].map(|value| t.low(value, bits));
    let zero = t.constant(0);
    let difference = || t.low(t.apply("bvsub", &[a, b]), bits);
    let negative = || t.test("bvslt", &[t.signed(difference(), bits), zero]);
    let overflow = || {
        let signs = [
            t.apply("bvxor", &[a, b]),
            t.apply("bvxor", &[a, difference()]),
        ];
        t.test("bvslt", &[t.signed(t.apply("bvand", &signs), bits), zero])
    };
    let signed = |op| t.test(op, &[t.signed(a, bits), t.signed(b, bits)]);
    match cond {
        Cond::Eq => t.equal(a, b),
        Cond::Ne => t.not(t.equal(a, b)),
        Cond::Cs => t.test("bvuge", &[a, b]),
        Cond::Cc => t.test("bvult", &[a, b]),
        Cond::Hi => t.test("bvugt", &[a, b]),
        Cond::Ls => t.test("bvule", &[a, b]),
        Cond::Ge => signed("bvsge"),
        Cond::Lt => signed("bvslt"),
        Cond::Gt => signed("bvsgt"),
        Cond::Le => signed("bvsle"),
        Cond::Mi => negative(),
        Cond::Pl => t.not(negative()),
        Cond::Vs => overflow(),
        Cond::Vc => t.not(overflow()),
    }
}

/// The number of set bits of a byte, which the terms of [`Operation::PopCount`]
/// apply: a solver needs the definition before them.
pub const COUNT8: &str = "(define-fun count8 ((x (_ BitVec 8))) (_ BitVec 4) (bvadd \
    ((_ zero_extend 3) ((_ extract 0 0) x)) ((_ zero_extend 3) ((_ extract 1 1) x)) \
    ((_ zero_extend 3) ((_ extract 2 2) x)) ((_ zero_extend 3) ((_ extract 3 3) x)) \
    ((_ zero_extend 3) ((_ extract 4 4) x)) ((_ zero_extend 3) ((_ extract 5 5) x)) \
    ((_ zero_extend 3) ((_ extract 6 6) x)) ((_ zero_extend 3) ((_ extract 7 7) x))))\n";

pub struct Value {
    pub term: String,
    pub defined: String,
}

/// What an expression gives, and where it is defined.
#[derive(Clone, Copy, PartialEq)]
pub struct Meaning {
    pub term: Term,
    pub defined: Term,
}

/// `op` applied to `args`, with the arguments that are not short bound to
/// names first: an operation's term repeats its argument, for every bit in
/// some, so one nested in another would grow by that factor each time.
fn applied(t: &Terms, op: Operation, args: &[Term]) -> Term {
    let operation = |args: &[Term]| {
        operation(t, op, args).unwrap_or_else(|| panic!("unsupported SMT operation: {op:?}"))
    };
    if args.iter().all(|&arg| t.is_short(arg, 64)) {
        return operation(args);
    }
    let bindings: Vec<(Term, Term)> = args
        .iter()
        .enumerate()
        .map(|(index, &arg)| (t.symbol(&format!("operand{index}"), t.sort(arg)), arg))
        .collect();
    let names: Vec<Term> = bindings.iter().map(|&(name, _)| name).collect();
    t.bound(&bindings, operation(&names))
}

/// The sum of `values`, added to zero one by one.
fn sum(t: &Terms, values: impl IntoIterator<Item = Term>) -> Term {
    values
        .into_iter()
        .fold(t.constant(0), |sum, value| t.apply("bvadd", &[sum, value]))
}

fn set_bits(t: &Terms, a: Term, bits: u32) -> Term {
    let bytes = (0..bits).step_by(8).map(|start| {
        if bits > 8 && start + 8 <= bits {
            return t.zero_extend(byte_count(t, t.extract(a, start + 7, start)), 60);
        }
        let counted = (start..bits.min(start + 8)).fold(t.zeros(8), |counted, bit| {
            let bit = t.zero_extend(t.extract(a, bit, bit), 7);
            t.apply("bvadd", &[counted, bit])
        });
        t.zero_extend(counted, 56)
    });
    sum(t, bytes)
}

/// The number of set bits of a byte, by [`COUNT8`].
fn byte_count(t: &Terms, byte: Term) -> Term {
    t.function("count8", &[byte], Sort::Bits(4))
}

/// What `lane` makes of the lanes of `bits` bits `a` and `b`, each a word, the second of the
/// operation's arguments being `count`. The lane keeps the low bits of the result.
fn combined(t: &Terms, lane: LaneOp, bits: u32, [a, b]: [Term; 2], count: Term) -> Term {
    let truth = |test| {
        t.choose(
            test,
            t.constant(vlk_ir::ir::semantics::mask(bits)),
            t.constant(0),
        )
    };
    let signs = || [t.signed(a, bits), t.signed(b, bits)];
    // A count of either sign, which shifts left where it is positive.
    let either_way = |right: &'static str, value: Term| {
        let count = t.signed(b, 8);
        t.choose(
            t.test("bvslt", &[count, t.constant(0)]),
            t.apply(right, &[value, t.apply("bvneg", &[count])]),
            t.apply("bvshl", &[a, count]),
        )
    };
    match lane {
        LaneOp::Add => t.apply("bvadd", &[a, b]),
        LaneOp::Sub => t.apply("bvsub", &[a, b]),
        // Multiplied at the lane's width, whose product's low
        // bits are all the lane keeps.
        LaneOp::Mul if bits < 64 => {
            let factors = [a, b].map(|value| t.extract(value, bits - 1, 0));
            t.zero_extend(t.apply("bvmul", &factors), 64 - bits)
        }
        LaneOp::Mul => t.apply("bvmul", &[a, b]),
        LaneOp::Equal => truth(t.equal(a, b)),
        LaneOp::GreaterSigned => truth(t.test("bvsgt", &signs())),
        LaneOp::GreaterUnsigned => truth(t.test("bvugt", &[a, b])),
        LaneOp::GreaterEqualSigned => truth(t.test("bvsge", &signs())),
        LaneOp::GreaterEqualUnsigned => truth(t.test("bvuge", &[a, b])),
        LaneOp::MinSigned => t.choose(t.test("bvsle", &signs()), a, b),
        LaneOp::MaxSigned => t.choose(t.test("bvsge", &signs()), a, b),
        LaneOp::MinUnsigned => t.choose(t.test("bvule", &[a, b]), a, b),
        LaneOp::MaxUnsigned => t.choose(t.test("bvuge", &[a, b]), a, b),
        LaneOp::ShiftLeft => t.apply("bvshl", &[a, count]),
        LaneOp::ShiftRight => t.apply("bvlshr", &[a, count]),
        LaneOp::ShiftRightSigned => {
            let within = t.test("bvult", &[count, t.constant(u64::from(bits))]);
            let count = t.choose(within, count, t.constant(u64::from(bits) - 1));
            t.apply("bvashr", &[t.signed(a, bits), count])
        }
        LaneOp::ShiftVariableUnsigned => either_way("bvlshr", a),
        LaneOp::ShiftVariableSigned => either_way("bvashr", t.signed(a, bits)),
        LaneOp::RotateLeft => {
            let count = t.apply("bvand", &[b, t.constant(u64::from(bits) - 1)]);
            let back = t.apply("bvsub", &[t.constant(u64::from(bits)), count]);
            let parts = [t.apply("bvshl", &[a, count]), t.apply("bvlshr", &[a, back])];
            t.apply("bvor", &parts)
        }
        LaneOp::AddSaturatingUnsigned => saturated(t, "bvadd", false, bits, [a, b]),
        LaneOp::AddSaturatingSigned => saturated(t, "bvadd", true, bits, [a, b]),
        LaneOp::SubSaturatingUnsigned => saturated(t, "bvsub", false, bits, [a, b]),
        LaneOp::SubSaturatingSigned => saturated(t, "bvsub", true, bits, [a, b]),
        LaneOp::Average => {
            let [a, b] = [a, b].map(|value| t.zero_extend(value, 1));
            t.extract(t.apply("bvadd", &[a, b, t.number(1, 65)]), 64, 1)
        }
        LaneOp::MulHighSigned => high_product(t, "sign_extend", bits, signs()),
        LaneOp::MulHighUnsigned => high_product(t, "zero_extend", bits, [a, b]),
        LaneOp::MulCarryless | LaneOp::MulHighCarryless => {
            integer::carryless(t, a, b, bits, lane == LaneOp::MulHighCarryless)
        }
        LaneOp::CountLeadingZeros => integer::zero_count(t, a, bits, true),
        LaneOp::PopCount if bits == 8 => t.zero_extend(byte_count(t, t.extract(a, 7, 0)), 60),
        LaneOp::PopCount => set_bits(t, a, bits),
    }
}

/// The product of two words extended by `extension`, moved down by `bits`.
fn high_product(t: &Terms, extension: &'static str, bits: u32, factors: [Term; 2]) -> Term {
    let factors = factors.map(|value| t.extend(extension, value, 64));
    t.extract(t.apply("bvmul", &factors), bits + 63, bits)
}

/// The exact sum or difference, two bits wider than a 64-bit lane so that an unsigned sum
/// stays positive, held at the lane's limits.
fn saturated(t: &Terms, op: &'static str, signed: bool, bits: u32, operands: [Term; 2]) -> Term {
    let wide = operands.map(|value| {
        if signed {
            t.extend("sign_extend", t.signed(value, bits), 2)
        } else {
            t.zero_extend(value, 2)
        }
    });
    let result = t.apply(op, &wide);
    let limits = if signed {
        [-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1]
    } else {
        [0, (1i128 << bits) - 1]
    };
    let [minimum, maximum] = limits.map(|value| t.number(value as u128 & ((1 << 66) - 1), 66));
    let held = t.choose(t.test("bvsgt", &[result, maximum]), maximum, result);
    let held = t.choose(t.test("bvslt", &[result, minimum]), minimum, held);
    t.extract(held, 63, 0)
}

/// Whether `op` on as many operands as it takes has a term.
pub fn supports(op: Operation) -> bool {
    let t = Terms::default();
    let operand = |index| t.symbol(&format!("operand{index}"), Sort::Bits(64));
    op.arity().is_some_and(|count| {
        let args: Vec<Term> = (0..count).map(operand).collect();
        count > 0 && operation(&t, op, &args).is_some()
    })
}

fn operation(t: &Terms, op: Operation, args: &[Term]) -> Option<Term> {
    let a = args[0];
    let known = floating::operation(t, op, args).or_else(|| integer::operation(t, op, args));
    if known.is_some() {
        return known;
    }
    Some(match op {
        Operation::PopCount(bits) => set_bits(t, a, u32::from(bits)),
        Operation::Lanes(lane, bits) => {
            let bits = u32::from(bits);
            let b = args.get(1).copied();
            (0..64)
                .step_by(bits as usize)
                .fold(t.constant(0), |result, offset| {
                    let first = t.field(a, offset, bits);
                    let second = b.map_or_else(|| t.constant(0), |b| t.field(b, offset, bits));
                    let value = combined(t, lane, bits, [first, second], b.unwrap_or(second));
                    integer::placed(t, result, t.low(value, bits), offset)
                })
        }
        Operation::SumLanesLong {
            bits,
            signed: is_signed,
        } => {
            let bits = u32::from(bits);
            let lanes = args.iter().flat_map(|&arg| {
                (0..64).step_by(bits as usize).map(move |offset| {
                    let value = t.field(arg, offset, bits);
                    if is_signed {
                        t.signed(value, bits)
                    } else {
                        value
                    }
                })
            });
            t.low(sum(t, lanes), 2 * bits)
        }
        _ => return None,
    })
}

pub fn value(expr: &Expr, registers: &BTreeMap<RegisterIndex, String>) -> Value {
    memory_value(expr, registers, "memory")
}

pub fn memory_value(
    expr: &Expr,
    registers: &BTreeMap<RegisterIndex, String>,
    memory: &str,
) -> Value {
    memory_value_resolved(expr, registers, memory, (64, false), &|_| None, &[])
}

pub fn resolved_value(expr: &Expr, operands: &[(&Expr, &str)]) -> (Value, Vec<Encoding>) {
    let t = Terms::with_named_encodings();
    let resolved: Vec<(&Expr, Term)> = operands
        .iter()
        .map(|&(part, term)| (part, t.symbol(term, Sort::Bits(64))))
        .collect();
    let mut load = |_: &Expr, _, _| panic!("a load is an operand");
    let meaning = read_meaning(&t, expr, &BTreeMap::new(), &mut load, &resolved);
    let value = Value {
        term: t.text(meaning.term),
        defined: t.text(meaning.defined),
    };
    (value, t.encodings())
}

/// The value of `expr` on a target with pointers of `pointer_bits` bits, with memory
/// holding the most significant byte of a value first when `big_endian`, and `resolved`
/// giving the terms of the operands it lists. `held` gives the bytes no store changes.
pub fn memory_value_resolved(
    expr: &Expr,
    registers: &BTreeMap<RegisterIndex, String>,
    memory: &str,
    (pointer_bits, big_endian): (u32, bool),
    held: &dyn Fn(u64) -> Option<u8>,
    resolved: &[(&Expr, &str)],
) -> Value {
    let t = Terms::default();
    let registers = registers
        .iter()
        .map(|(&register, held)| (register, t.symbol(held, Sort::Bits(64))))
        .collect();
    let resolved: Vec<(&Expr, Term)> = resolved
        .iter()
        .map(|&(part, term)| (part, t.symbol(term, Sort::Bits(64))))
        .collect();
    let memory = t.symbol(memory, Sort::Memory);
    let target = (pointer_bits, big_endian);
    let meaning = memory_meaning(&t, expr, &registers, memory, target, held, &resolved);
    Value {
        term: t.text(meaning.term),
        defined: t.text(meaning.defined),
    }
}

/// The meaning of `expr` as [`memory_value_resolved`] gives it.
pub fn memory_meaning(
    t: &Terms,
    expr: &Expr,
    registers: &BTreeMap<RegisterIndex, Term>,
    memory: Term,
    (pointer_bits, big_endian): (u32, bool),
    held: &dyn Fn(u64) -> Option<u8>,
    resolved: &[(&Expr, Term)],
) -> Meaning {
    let mut load = |addr_expr: &Expr, addr: Term, width: u8| {
        (0..width).fold(t.constant(0), |loaded, byte| {
            let held = match addr_expr {
                Expr::Const(at, _) => held(
                    at.wrapping_add(u64::from(byte)) & vlk_ir::ir::semantics::mask(pointer_bits),
                ),
                _ => None,
            };
            let value = if let Some(value) = held {
                t.constant(u64::from(value))
            } else {
                let address = t.apply("bvadd", &[addr, t.constant(u64::from(byte))]);
                t.zero_extend(t.select(memory, t.low(address, pointer_bits)), 56)
            };
            let place = if big_endian { width - 1 - byte } else { byte };
            integer::placed(t, loaded, value, u32::from(place) * 8)
        })
    };
    read_meaning(t, expr, registers, &mut load, resolved)
}

/// The meaning of `expr`, with `load` giving what a load from an address, as an expression
/// and as a term, of that many bytes reads, zero-extended to 64 bits.
pub fn read_meaning(
    terms: &Terms,
    expr: &Expr,
    registers: &BTreeMap<RegisterIndex, Term>,
    load: &mut dyn FnMut(&Expr, Term, u8) -> Term,
    resolved: &[(&Expr, Term)],
) -> Meaning {
    Reading {
        terms,
        registers,
        load,
        resolved,
    }
    .meaning(expr)
}

/// What the parts of an expression are read as.
struct Reading<'a> {
    terms: &'a Terms,
    registers: &'a BTreeMap<RegisterIndex, Term>,
    /// What a load from an address, as an expression and as a term, of that many bytes reads.
    load: &'a mut dyn FnMut(&Expr, Term, u8) -> Term,
    resolved: &'a [(&'a Expr, Term)],
}

impl Reading<'_> {
    /// The term of `expr`, a part of an expression that is defined where `defined` hold.
    fn part(&mut self, expr: &Expr, defined: &mut Vec<Term>) -> Term {
        let part = self.meaning(expr);
        defined.push(part.defined);
        part.term
    }

    fn meaning(&mut self, expr: &Expr) -> Meaning {
        let t = self.terms;
        let mut resolved = self.resolved.iter();
        if let Some(&(_, term)) = resolved.find(|(part, _)| std::ptr::eq(*part, expr)) {
            return Meaning {
                term,
                defined: t.boolean(true),
            };
        }
        let mut defined = Vec::new();
        let term = match expr {
            Expr::Const(n, _) => t.constant(*n),
            Expr::Reg { index, width } => {
                let held = match self.registers.get(index) {
                    Some(&held) => held,
                    None => t.symbol(&format!("r{index}"), Sort::Bits(64)),
                };
                t.low(held, u32::from(*width))
            }
            Expr::Load {
                addr,
                width,
                signed: is_signed,
            } => {
                let address = self.part(addr, &mut defined);
                let loaded = (self.load)(addr, address, *width);
                if *is_signed {
                    t.signed(loaded, u32::from(*width) * 8)
                } else {
                    loaded
                }
            }
            Expr::SignExtend { value, width } => {
                t.signed(self.part(value, &mut defined), u32::from(*width) * 8)
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => {
                let operands = [lhs, rhs].map(|operand| self.part(operand, &mut defined));
                let (term, divisor) = computed(t, *op, u32::from(*width), operands, rhs);
                if let Some(divisor) = divisor {
                    defined.push(t.not(t.equal(divisor, t.constant(0))));
                }
                term
            }
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                let [a, b] = [lhs, rhs].map(|operand| self.part(operand, &mut defined));
                let test = holds(t, *cond, a, b, u32::from(*width));
                let [then, els] = [then, els].map(|arm| self.meaning(arm));
                defined.push(t.choose(test, then.defined, els.defined));
                t.choose(test, then.term, els.term)
            }
            Expr::Apply { op, args } => {
                let args: Vec<Term> = args
                    .iter()
                    .map(|arg| self.part(arg, &mut defined))
                    .collect();
                applied(t, *op, &args)
            }
        };
        Meaning {
            term,
            defined: t.every(&defined),
        }
    }
}

/// `op` of two words at `bits` bits, where `rhs` is the second as an expression, and the
/// divisor, which must not be zero.
fn computed(
    t: &Terms,
    op: BinOp,
    bits: u32,
    [mut a, mut b]: [Term; 2],
    rhs: &Expr,
) -> (Term, Option<Term>) {
    // An operation without a sign asks for its operands with zeros above their
    // low bits only where those decide its own.
    if matches!(op, BinOp::Shr | BinOp::DivU | BinOp::ModU | BinOp::MulHigh) {
        [a, b] = [t.low(a, bits), t.low(b, bits)];
    }
    if matches!(op, BinOp::DivS | BinOp::ModS | BinOp::MulHighS) {
        [a, b] = [t.signed(a, bits), t.signed(b, bits)];
    }
    let whole = match op {
        BinOp::Add => t.apply("bvadd", &[a, b]),
        BinOp::Sub => t.apply("bvsub", &[a, b]),
        BinOp::Mul => t.apply("bvmul", &[a, b]),
        BinOp::MulHigh => high_product(t, "zero_extend", bits, [a, b]),
        BinOp::MulHighS => high_product(t, "sign_extend", bits, [a, b]),
        BinOp::And => t.apply("bvand", &[a, b]),
        BinOp::Or => t.apply("bvor", &[a, b]),
        BinOp::Xor => t.apply("bvxor", &[a, b]),
        BinOp::Shl => match rhs {
            Expr::Const(count, _) => t.apply("bvmul", &[a, t.constant(1u64 << (count & 63))]),
            _ => t.apply("bvshl", &[a, t.low(b, 6)]),
        },
        BinOp::Shr => t.apply("bvlshr", &[a, t.low(b, 6)]),
        BinOp::Sar => t.apply("bvashr", &[t.signed(a, bits), t.low(b, 6)]),
        BinOp::DivU => t.apply("bvudiv", &[a, b]),
        BinOp::ModU => t.apply("bvurem", &[a, b]),
        BinOp::DivS => t.apply("bvsdiv", &[a, b]),
        BinOp::ModS => t.apply("bvsrem", &[a, b]),
    };
    let divides = matches!(op, BinOp::DivU | BinOp::ModU | BinOp::DivS | BinOp::ModS);
    (t.low(whole, bits), divides.then_some(b))
}

pub fn term(expr: &Expr) -> String {
    value(expr, &BTreeMap::new()).term
}

pub fn returned(statements: &[vlk_ir::ir::Stmt]) -> Value {
    let mut registers = BTreeMap::new();
    let mut defined = Vec::new();
    for statement in statements {
        match &statement.kind {
            vlk_ir::ir::StmtKind::Assign {
                dest, value: expr, ..
            } => {
                let assigned = value(expr, &registers);
                defined.push(assigned.defined);
                registers.insert(dest.index, low(&assigned.term, u32::from(dest.width)));
            }
            vlk_ir::ir::StmtKind::Ret { value: expr, .. } => {
                let result = value(expr, &registers);
                defined.push(result.defined);
                return Value {
                    term: result.term,
                    defined: format!("(and true {})", defined.join(" ")),
                };
            }
            _ => panic!("unsupported SMT statement: {statement:?}"),
        }
    }
    panic!("SMT statement sequence must return a value");
}

/// Whether z3 can be run for `what`. A test without it prints a skip line
/// and passes, unless `VLK_REQUIRE_TOOLS` is set.
pub fn z3_available(what: &str) -> bool {
    use std::process::Command;
    match Command::new("z3").arg("-version").output() {
        Ok(output) if output.status.success() => true,
        result => {
            vlk_base::skip_test(format!("{what}: z3 executable unavailable ({result:?})"));
            false
        }
    }
}

/// How z3 is asked about Horn clauses. Without this option 5.4.1 calls some clauses satisfiable
/// that are not.
pub const HORN_OPTIONS: [&str; 1] = ["fp.spacer.use_iuc=false"];

/// Equivalence obligations, proved by [`Proofs::check`]. A case's name up to its first
/// `/` names the rule it checks. A case whose two sides are the same tree is one the
/// rule left as it was, which proves nothing about the rule: [`Proofs::check`] fails
/// when every case of a rule is such a case, so a rule that stops firing fails its
/// check. A case the rule must rewrite goes through [`Proofs::rewritten`], and one it
/// must leave as it is through [`Proofs::kept`].
#[derive(Default)]
pub struct Proofs {
    /// Whether the solver's own strategy is asked first.
    default_strategy: bool,
    cases: Vec<(String, String)>,
    negative_cases: Vec<(String, String)>,
    unfired: Vec<String>,
}

fn rule(name: &str) -> &str {
    name.split_once('/').map_or(name, |(rule, _)| rule)
}

impl Proofs {
    pub fn counterexample(&mut self, name: impl Into<String>, before: &str, wrong: &str) {
        self.negative_cases
            .push((name.into(), format!("(not (= {before} {wrong}))")));
    }

    pub fn available() -> bool {
        z3_available("SMT proofs")
    }

    /// Proofs the solver's own strategy finds sooner than the one [`Proofs::check`]
    /// starts with.
    #[cfg(test)]
    fn with_default_strategy() -> Proofs {
        Proofs {
            default_strategy: true,
            ..Proofs::default()
        }
    }

    /// Expects every obligation added so far to have a counterexample.
    #[cfg(test)]
    fn refuted(mut self) -> Proofs {
        self.negative_cases.append(&mut self.cases);
        self
    }

    pub fn predicate(&mut self, name: impl Into<String>, before: &str, after: &str) {
        if before == after {
            self.unfired.push(name.into());
            return;
        }
        self.cases
            .push((name.into(), format!("(not (= {before} {after}))")));
    }

    pub fn expression(&mut self, name: impl Into<String>, before: &Expr, after: &Expr, bits: u32) {
        if before == after {
            self.unfired.push(name.into());
            return;
        }
        let before = value(before, &BTreeMap::new());
        let after = value(after, &BTreeMap::new());
        let mismatch = format!(
            "(or (not (= {} {})) (and {} (not (= {} {}))))",
            before.defined,
            after.defined,
            before.defined,
            low(&before.term, bits),
            low(&after.term, bits)
        );
        self.cases.push((name.into(), mismatch));
    }

    /// A case the rule under test must rewrite: [`Proofs::check`] fails when it left
    /// it as it was.
    pub fn rewritten(&mut self, name: impl Into<String>, before: &Expr, after: &Expr, bits: u32) {
        let name = name.into();
        if before == after {
            self.unfired.push(format!("{name} (must be rewritten)"));
        }
        self.expression(name, before, after, bits);
    }

    /// A case the rule under test must leave as it is.
    ///
    /// # Panics
    ///
    /// When the rule rewrote it.
    pub fn kept(name: impl std::fmt::Display, before: &Expr, after: &Expr) {
        assert_eq!(
            before, after,
            "{name}: the rule must leave this case as it is"
        );
    }

    #[cfg(test)]
    fn rendered(&mut self, name: String, before: &Value, after: &str, defined: &str) {
        self.cases.push((
            name,
            format!(
                "(and {} (or (not {defined}) (not (= {} {after}))))",
                before.defined, before.term
            ),
        ));
    }

    pub fn program(&mut self, name: String, before: &[Stmt], after: &[Stmt]) {
        if before.len() == after.len()
            && before.iter().zip(after).all(|(a, b)| match (a, b) {
                (
                    Stmt {
                        kind:
                            StmtKind::Assign {
                                dest: a, value: x, ..
                            },
                        ..
                    },
                    Stmt {
                        kind:
                            StmtKind::Assign {
                                dest: b, value: y, ..
                            },
                        ..
                    },
                ) => a == b && x == y,
                (
                    Stmt {
                        kind: StmtKind::Ret { value: a, .. },
                        ..
                    },
                    Stmt {
                        kind: StmtKind::Ret { value: b, .. },
                        ..
                    },
                ) => a == b,
                _ => false,
            })
        {
            self.unfired.push(name);
            return;
        }
        let before = returned(before);
        let after = returned(after);
        self.cases.push((
            name,
            format!(
                "(or (not (= {} {})) (and {} (not (= {} {}))))",
                before.defined, after.defined, before.defined, before.term, after.term
            ),
        ));
    }

    pub fn check(self) {
        use std::io::{BufRead, Write};

        let fired: FxHashSet<&str> = self.cases.iter().map(|(name, _)| rule(name)).collect();
        let unfired: Vec<&String> = self
            .unfired
            .iter()
            .filter(|name| name.ends_with(" (must be rewritten)") || !fired.contains(rule(name)))
            .collect();
        assert!(
            unfired.is_empty(),
            "rule checks whose rule left every case as it was, or a case it must rewrite, \
             which prove nothing: {unfired:?}"
        );
        if !self.unfired.is_empty() {
            eprintln!(
                "SMT: {} cases the rule left as they were",
                self.unfired.len()
            );
        }
        assert!(
            !self.cases.is_empty() || !self.negative_cases.is_empty(),
            "an SMT test must exercise at least one obligation"
        );

        // Bound solver work rather than elapsed time, which depends on system
        // load. Exact sums and products of 64-bit lanes need a few tens of
        // millions.
        let mut script = String::from("(set-option :rlimit 50000000)\n");
        for index in 0..64 {
            script.push_str(&format!("(declare-const r{index} (_ BitVec 64))\n"));
        }
        script.push_str("(declare-const memory (Array (_ BitVec 64) (_ BitVec 8)))\n");
        // Prove count identities for any per-byte count fitting four bits.
        script.push_str("(declare-fun count8 ((_ BitVec 8)) (_ BitVec 4))\n");
        script.push_str("(declare-const q Int)\n(declare-const r Int)\n");
        let mut child = Command::new("z3")
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("start z3");
        let mut stdin = child.stdin.take().expect("piped z3 stdin");
        let mut stdout = BufReader::new(child.stdout.take().expect("piped z3 stdout"));
        let check = if self.default_strategy {
            "(check-sat)"
        } else {
            "(check-sat-using (then (using-params simplify :som true :sort-sums true :bv-sort-ac true :bv-extract-prop true) reduce-bv-size smt))"
        };
        let mut seen = FxHashSet::default();
        let cases = self.cases.iter().map(|case| (case, "unsat"));
        let negative_cases = self.negative_cases.iter().map(|case| (case, "sat"));
        for ((name, mismatch), expected) in cases.chain(negative_cases) {
            if !seen.insert((mismatch.as_str(), expected)) {
                continue;
            }
            // Keep solver heuristics from depending on earlier obligations.
            writeln!(stdin, "(reset)\n{script}(assert {mismatch})\n{check}")
                .expect("write SMT query");
            stdin.flush().expect("flush SMT query");
            let mut answer = String::new();
            stdout.read_line(&mut answer).expect("read z3 answer");
            // Some obligations the tactic gives up on the default strategy settles.
            if answer.trim() == "unknown" && !self.default_strategy {
                writeln!(stdin, "(check-sat)").expect("write SMT query");
                stdin.flush().expect("flush SMT query");
                answer.clear();
                stdout.read_line(&mut answer).expect("read z3 answer");
            }
            let answer = answer.trim();
            if answer != expected {
                let file_name: String = name
                    .chars()
                    .take(60)
                    .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                    .collect();
                std::fs::write(
                    format!(
                        concat!(
                            env!("CARGO_MANIFEST_DIR"),
                            "/../../target/smt-failure-{}.smt2"
                        ),
                        file_name
                    ),
                    format!("{script}(assert {mismatch})\n{check}\n"),
                )
                .expect("save failed SMT query");
                let query = if answer == "sat" {
                    "(get-value (r0 r1 r2 r3 r6 r7))"
                } else {
                    "(get-info :reason-unknown)"
                };
                writeln!(stdin, "{query}\n(exit)").expect("request SMT diagnostic");
                drop(stdin);
                use std::io::Read;
                let mut diagnostic = String::new();
                stdout
                    .read_to_string(&mut diagnostic)
                    .expect("read SMT diagnostic");
                child.wait().expect("wait for z3");
                panic!("SMT proof {name}: expected {expected}, got {answer}\n{diagnostic}");
            }
        }
        drop(stdin);
        assert!(
            child.wait().expect("wait for z3").success(),
            "z3 must exit successfully"
        );
        eprintln!(
            "SMT: {} equivalence obligations proved, {} negative controls rejected ({} unique queries)",
            self.cases.len(),
            self.negative_cases.len(),
            seen.len()
        );
    }
}
