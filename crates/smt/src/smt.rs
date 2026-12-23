use rustc_hash::FxHashSet;
use std::collections::BTreeMap;
use std::io::BufReader;
use std::process::{Command, Stdio};

use vlk_ir::ir::{BinOp, Cond, Expr, LaneOp, Operation};
use vlk_ir::ir::{Stmt, StmtKind};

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
#[cfg(test)]
mod tests;
#[cfg(feature = "validate")]
pub mod validate;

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

/// Constructs a binary expression without simplifying its operands or operation.
pub fn raw_bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Bin {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

pub fn constant(value: u64) -> String {
    format!("(_ bv{value} 64)")
}

fn binary(op: &str, a: &str, b: &str) -> String {
    format!("({op} {a} {b})")
}

fn field(value: &str, offset: u32, bits: u32) -> String {
    format!(
        "((_ zero_extend {}) ((_ extract {} {offset}) {value}))",
        64 - bits,
        offset + bits - 1
    )
}

pub fn low(value: &str, bits: u32) -> String {
    match bits {
        0 => constant(0),
        64.. => value.to_owned(),
        _ => format!(
            "((_ zero_extend {}) ((_ extract {} 0) {value}))",
            64 - bits,
            bits - 1
        ),
    }
}

/// Where a target with pointers of `pointer_bits` bits finds the byte at `address`: its
/// address space is circular.
pub(crate) fn wrapped(address: &str, pointer_bits: u32) -> String {
    low(address, pointer_bits)
}

pub fn signed(value: &str, bits: u32) -> String {
    if bits >= 64 {
        value.to_owned()
    } else {
        format!(
            "((_ sign_extend {}) ((_ extract {} 0) {value}))",
            64 - bits,
            bits - 1
        )
    }
}

pub fn condition(cond: Cond, a: &str, b: &str, bits: u32) -> String {
    let a = low(a, bits);
    let b = low(b, bits);
    let difference = low(&binary("bvsub", &a, &b), bits);
    let negative = binary("bvslt", &signed(&difference, bits), &constant(0));
    let overflow = binary(
        "bvslt",
        &signed(
            &binary(
                "bvand",
                &binary("bvxor", &a, &b),
                &binary("bvxor", &a, &difference),
            ),
            bits,
        ),
        &constant(0),
    );
    match cond {
        Cond::Eq => binary("=", &a, &b),
        Cond::Ne => format!("(not (= {a} {b}))"),
        Cond::Cs => binary("bvuge", &a, &b),
        Cond::Cc => binary("bvult", &a, &b),
        Cond::Hi => binary("bvugt", &a, &b),
        Cond::Ls => binary("bvule", &a, &b),
        Cond::Ge => binary("bvsge", &signed(&a, bits), &signed(&b, bits)),
        Cond::Lt => binary("bvslt", &signed(&a, bits), &signed(&b, bits)),
        Cond::Gt => binary("bvsgt", &signed(&a, bits), &signed(&b, bits)),
        Cond::Le => binary("bvsle", &signed(&a, bits), &signed(&b, bits)),
        Cond::Mi => negative,
        Cond::Pl => format!("(not {negative})"),
        Cond::Vs => overflow,
        Cond::Vc => format!("(not {overflow})"),
    }
}

pub struct Value {
    pub term: String,
    pub defined: String,
}

/// `op` applied to `args`, with the arguments that are not short bound to
/// names first: an operation's term repeats its argument, for every bit in
/// some, so one nested in another would grow by that factor each time.
fn applied(op: Operation, args: &[Value]) -> String {
    if args.iter().all(|arg| arg.term.len() <= 64) {
        return operation(op, args);
    }
    let named: Vec<Value> = args
        .iter()
        .enumerate()
        .map(|(index, arg)| Value {
            term: format!("operand{index}"),
            defined: arg.defined.clone(),
        })
        .collect();
    let bindings: Vec<String> = args
        .iter()
        .zip(&named)
        .map(|(arg, name)| format!("({} {})", name.term, arg.term))
        .collect();
    format!("(let ({}) {})", bindings.join(" "), operation(op, &named))
}

fn operation(op: Operation, args: &[Value]) -> String {
    let a = &args[0].term;
    if let Some(result) = floating::operation(op, args) {
        return result;
    }
    if let Some(result) = integer::operation(op, args) {
        return result;
    }
    match op {
        Operation::PopCount(bits) => {
            let mut bytes = Vec::new();
            for start in (0..bits).step_by(8) {
                if bits > 8 && start + 8 <= bits {
                    let byte = format!("((_ extract {} {start}) {a})", start + 7);
                    bytes.push(format!("((_ zero_extend 60) (count8 {byte}))"));
                    continue;
                }
                let mut sum = "(_ bv0 8)".to_owned();
                for bit in start..bits.min(start + 8) {
                    let extracted = format!("((_ zero_extend 7) ((_ extract {bit} {bit}) {a}))");
                    sum = binary("bvadd", &sum, &extracted);
                }
                bytes.push(format!("((_ zero_extend 56) {sum})"));
            }
            let mut total = constant(0);
            for byte in bytes {
                total = binary("bvadd", &total, &byte);
            }
            total
        }
        Operation::Lanes(lane, bits) => {
            let bits = u32::from(bits);
            let mut result = constant(0);
            for offset in (0u32..64).step_by(bits as usize) {
                let a = field(a, offset, bits);
                let b = if args.len() > 1 {
                    field(&args[1].term, offset, bits)
                } else {
                    constant(0)
                };
                let truth = |test| {
                    format!(
                        "(ite {test} {} {})",
                        constant(vlk_ir::ir::semantics::mask(bits)),
                        constant(0)
                    )
                };
                let value = match lane {
                    LaneOp::Add => binary("bvadd", &a, &b),
                    LaneOp::Sub => binary("bvsub", &a, &b),
                    // Multiplied at the lane's width, whose product's low
                    // bits are all the lane keeps.
                    LaneOp::Mul if bits < 64 => format!(
                        "((_ zero_extend {}) (bvmul ((_ extract {top} 0) {a}) ((_ extract {top} 0) {b})))",
                        64 - bits,
                        top = bits - 1
                    ),
                    LaneOp::Mul => binary("bvmul", &a, &b),
                    LaneOp::Equal => truth(binary("=", &a, &b)),
                    LaneOp::GreaterSigned => {
                        truth(binary("bvsgt", &signed(&a, bits), &signed(&b, bits)))
                    }
                    LaneOp::GreaterUnsigned => truth(binary("bvugt", &a, &b)),
                    LaneOp::GreaterEqualSigned => {
                        truth(binary("bvsge", &signed(&a, bits), &signed(&b, bits)))
                    }
                    LaneOp::GreaterEqualUnsigned => truth(binary("bvuge", &a, &b)),
                    LaneOp::MinSigned
                    | LaneOp::MaxSigned
                    | LaneOp::MinUnsigned
                    | LaneOp::MaxUnsigned => {
                        let signed_compare = matches!(lane, LaneOp::MinSigned | LaneOp::MaxSigned);
                        let minimum = matches!(lane, LaneOp::MinSigned | LaneOp::MinUnsigned);
                        let test = if signed_compare {
                            binary(
                                if minimum { "bvsle" } else { "bvsge" },
                                &signed(&a, bits),
                                &signed(&b, bits),
                            )
                        } else {
                            binary(if minimum { "bvule" } else { "bvuge" }, &a, &b)
                        };
                        format!("(ite {test} {a} {b})")
                    }
                    LaneOp::ShiftLeft | LaneOp::ShiftRight => binary(
                        if lane == LaneOp::ShiftLeft {
                            "bvshl"
                        } else {
                            "bvlshr"
                        },
                        &a,
                        &args[1].term,
                    ),
                    LaneOp::ShiftRightSigned => {
                        let count = &args[1].term;
                        let count = format!(
                            "(ite (bvult {count} {}) {count} {})",
                            constant(u64::from(bits)),
                            constant(u64::from(bits) - 1)
                        );
                        binary("bvashr", &signed(&a, bits), &count)
                    }
                    LaneOp::ShiftVariableUnsigned => {
                        let count = signed(&b, 8);
                        let negative = binary("bvslt", &count, &constant(0));
                        format!("(ite {negative} (bvlshr {a} (bvneg {count})) (bvshl {a} {count}))")
                    }
                    LaneOp::ShiftVariableSigned => {
                        let count = signed(&b, 8);
                        let negative = binary("bvslt", &count, &constant(0));
                        let value = signed(&a, bits);
                        format!(
                            "(ite {negative} (bvashr {value} (bvneg {count})) (bvshl {a} {count}))"
                        )
                    }
                    // The exact sum or difference, two bits wider than a
                    // 64-bit lane so that an unsigned sum stays positive,
                    // held at the lane's limits.
                    LaneOp::AddSaturatingUnsigned
                    | LaneOp::AddSaturatingSigned
                    | LaneOp::SubSaturatingUnsigned
                    | LaneOp::SubSaturatingSigned => {
                        let is_signed = matches!(
                            lane,
                            LaneOp::AddSaturatingSigned | LaneOp::SubSaturatingSigned
                        );
                        let operator = if matches!(
                            lane,
                            LaneOp::AddSaturatingSigned | LaneOp::AddSaturatingUnsigned
                        ) {
                            "bvadd"
                        } else {
                            "bvsub"
                        };
                        let wide = |value: &str| {
                            if is_signed {
                                format!("((_ sign_extend 2) {})", signed(value, bits))
                            } else {
                                format!("((_ zero_extend 2) {value})")
                            }
                        };
                        let result = binary(operator, &wide(&a), &wide(&b));
                        let (minimum, maximum) = if is_signed {
                            (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
                        } else {
                            (0, (1i128 << bits) - 1)
                        };
                        let limit =
                            |value: i128| format!("(_ bv{} 66)", value as u128 & ((1 << 66) - 1));
                        let (minimum, maximum) = (limit(minimum), limit(maximum));
                        format!(
                            "((_ extract 63 0) (ite (bvslt {result} {minimum}) {minimum} (ite (bvsgt {result} {maximum}) {maximum} {result})))"
                        )
                    }
                    LaneOp::Average => format!(
                        "((_ extract 64 1) (bvadd ((_ zero_extend 1) {a}) ((_ zero_extend 1) {b}) (_ bv1 65)))"
                    ),
                    LaneOp::MulHighSigned | LaneOp::MulHighUnsigned => {
                        let (x, y, extension) = if lane == LaneOp::MulHighSigned {
                            (signed(&a, bits), signed(&b, bits), "sign_extend")
                        } else {
                            (a, b, "zero_extend")
                        };
                        format!(
                            "((_ extract {} {bits}) (bvmul ((_ {extension} 64) {x}) ((_ {extension} 64) {y})))",
                            bits + 63
                        )
                    }
                    LaneOp::CountLeadingZeros => integer::zero_count(&a, bits, true),
                    LaneOp::PopCount if bits == 8 => {
                        format!("((_ zero_extend 60) (count8 ((_ extract 7 0) {a})))")
                    }
                    LaneOp::PopCount => operation(
                        Operation::PopCount(bits as u8),
                        &[Value {
                            term: a,
                            defined: "true".to_owned(),
                        }],
                    ),
                };
                result = binary(
                    "bvor",
                    &result,
                    &binary("bvshl", &low(&value, bits), &constant(u64::from(offset))),
                );
            }
            result
        }
        Operation::SumLanesLong {
            bits,
            signed: is_signed,
        } => {
            let mut sum = constant(0);
            for arg in args {
                for offset in (0..64).step_by(usize::from(bits)) {
                    let value = field(&arg.term, offset, u32::from(bits));
                    let value = if is_signed {
                        signed(&value, u32::from(bits))
                    } else {
                        value
                    };
                    sum = binary("bvadd", &sum, &value);
                }
            }
            low(&sum, 2 * u32::from(bits))
        }
        _ => panic!("unsupported SMT operation: {op:?}"),
    }
}

pub fn value(expr: &Expr, registers: &BTreeMap<u16, String>) -> Value {
    memory_value(expr, registers, "memory")
}

pub fn memory_value(expr: &Expr, registers: &BTreeMap<u16, String>, memory: &str) -> Value {
    memory_value_resolved(expr, registers, memory, (64, false), &[])
}

pub fn resolved_value(expr: &Expr, operands: &[(&Expr, &str)]) -> Value {
    memory_value_resolved(expr, &BTreeMap::new(), "memory", (64, false), operands)
}

#[cfg(feature = "validate")]
thread_local! {
    static CONSTANT_READS: std::cell::RefCell<BTreeMap<u64, u8>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// Runs `f` with memory taken to hold the bytes `reads` wherever its
/// state is unknown: on entry and after a call.
#[cfg(feature = "validate")]
pub(crate) fn with_constant_reads<R>(reads: &BTreeMap<u64, u8>, f: impl FnOnce() -> R) -> R {
    let saved = CONSTANT_READS.replace(reads.clone());
    let result = f();
    CONSTANT_READS.set(saved);
    result
}

/// That the byte at `address` is one of the constant bytes, which a store
/// leaves as it is; none when there are none.
#[cfg(feature = "validate")]
pub(crate) fn within_constant_data(address: &str) -> Option<String> {
    CONSTANT_READS.with_borrow(|reads| {
        let mut runs: Vec<(u64, u64)> = Vec::new();
        for &at in reads.keys() {
            match runs.last_mut() {
                Some((_, last)) if last.checked_add(1) == Some(at) => *last = at,
                _ => runs.push((at, at)),
            }
        }
        (!runs.is_empty()).then(|| {
            let mut within = String::from("(or");
            for (first, last) in runs {
                within.push_str(&format!(
                    " (and (bvuge {address} {}) (bvule {address} {}))",
                    constant(first),
                    constant(last)
                ));
            }
            within.push(')');
            within
        })
    })
}

/// The constant byte at `address`, which memory always holds.
#[cfg(feature = "validate")]
pub(crate) fn constant_byte(address: u64) -> Option<u8> {
    CONSTANT_READS.with_borrow(|reads| reads.get(&address).copied())
}

#[cfg(not(feature = "validate"))]
pub(crate) fn constant_byte(_: u64) -> Option<u8> {
    None
}

/// That the memory `memory` holds the constant bytes, as a conjunction; none
/// when there are none.
#[cfg(feature = "validate")]
pub(crate) fn holds_constant_data(memory: &str) -> Option<String> {
    CONSTANT_READS.with_borrow(|reads| {
        (!reads.is_empty()).then(|| {
            let mut held = String::from("(and");
            for (address, value) in reads {
                held.push_str(&format!(
                    " (= (select {memory} {}) #x{value:02x})",
                    constant(*address)
                ));
            }
            held.push(')');
            held
        })
    })
}

/// The value of `expr` on a target with pointers of `pointer_bits` bits, with memory
/// holding the most significant byte of a value first when `big_endian`, and `resolved`
/// giving the terms of the operands it lists.
pub(crate) fn memory_value_resolved(
    expr: &Expr,
    registers: &BTreeMap<u16, String>,
    memory: &str,
    (pointer_bits, big_endian): (u32, bool),
    resolved: &[(&Expr, &str)],
) -> Value {
    let mut read = |addr_expr: &Expr, addr: &str, width: u8| {
        let mut loaded = constant(0);
        for byte in 0..width {
            let address = binary("bvadd", addr, &constant(u64::from(byte)));
            let address = wrapped(&address, pointer_bits);
            let held = match addr_expr {
                Expr::Const(at) => constant_byte(
                    at.wrapping_add(u64::from(byte)) & vlk_ir::ir::semantics::mask(pointer_bits),
                ),
                _ => None,
            };
            let byte_value = match held {
                Some(value) => constant(u64::from(value)),
                None => format!("((_ zero_extend 56) (select {memory} {address}))"),
            };
            let place = if big_endian { width - 1 - byte } else { byte };
            loaded = binary(
                "bvor",
                &loaded,
                &binary("bvshl", &byte_value, &constant(u64::from(place) * 8)),
            );
        }
        loaded
    };
    memory_value_read(expr, registers, &mut read, resolved)
}

/// The value of `expr` as [`memory_value_resolved`] gives it, with `read`
/// giving the value a load from the address expression, at the address term, of
/// that many bytes reads, zero-extended to 64 bits.
pub(crate) fn memory_value_read(
    expr: &Expr,
    registers: &BTreeMap<u16, String>,
    read: &mut dyn FnMut(&Expr, &str, u8) -> String,
    resolved: &[(&Expr, &str)],
) -> Value {
    for (operand, term) in resolved {
        if std::ptr::eq(*operand, expr) {
            return Value {
                term: (*term).to_owned(),
                defined: "true".to_owned(),
            };
        }
    }
    let mut defined = Vec::new();
    let term = match expr {
        Expr::Const(n) => constant(*n),
        Expr::Reg { index, width } => low(
            &registers
                .get(index)
                .cloned()
                .unwrap_or_else(|| format!("r{index}")),
            u32::from(*width),
        ),
        Expr::Load {
            addr: addr_expr,
            width,
            signed: is_signed,
        } => {
            let addr = memory_value_read(addr_expr, registers, read, resolved);
            defined.push(addr.defined);
            let loaded = read(addr_expr, &addr.term, *width);
            if *is_signed {
                signed(&loaded, u32::from(*width) * 8)
            } else {
                loaded
            }
        }
        Expr::SignExtend {
            value: inner,
            width,
        } => {
            let inner = memory_value_read(inner, registers, read, resolved);
            defined.push(inner.defined);
            signed(&inner.term, u32::from(*width) * 8)
        }
        Expr::Bin { op, lhs, rhs } => {
            let a = memory_value_read(lhs, registers, read, resolved);
            let b = memory_value_read(rhs, registers, read, resolved);
            defined.extend([a.defined, b.defined]);
            let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
            let (a, b) = (a.term, b.term);
            match op {
                BinOp::Add => binary("bvadd", &a, &b),
                BinOp::Sub => binary("bvsub", &a, &b),
                BinOp::Mul => binary("bvmul", &a, &b),
                BinOp::MulHigh | BinOp::MulHighS => {
                    let extension = if *op == BinOp::MulHigh {
                        "zero_extend"
                    } else {
                        "sign_extend"
                    };
                    format!(
                        "((_ extract 127 64) (bvmul ((_ {extension} 64) {a}) ((_ {extension} 64) {b})))"
                    )
                }
                BinOp::And => binary("bvand", &a, &b),
                BinOp::Or => binary("bvor", &a, &b),
                BinOp::Xor => binary("bvxor", &a, &b),
                BinOp::Shl => match rhs.as_ref() {
                    Expr::Const(count) => binary("bvmul", &a, &constant(1u64 << (count & 63))),
                    _ => binary("bvshl", &a, &low(&b, 6)),
                },
                BinOp::Shr => binary("bvlshr", &a, &low(&b, 6)),
                BinOp::Sar => low(&binary("bvashr", &signed(&a, bits), &low(&b, 6)), bits),
                BinOp::DivU | BinOp::ModU => {
                    defined.push(format!("(not (= {b} {}))", constant(0)));
                    binary(
                        if *op == BinOp::DivU {
                            "bvudiv"
                        } else {
                            "bvurem"
                        },
                        &a,
                        &b,
                    )
                }
                BinOp::DivS | BinOp::ModS => {
                    let a = signed(&a, bits);
                    let b = signed(&b, bits);
                    defined.push(format!("(not (= {b} {}))", constant(0)));
                    low(
                        &binary(
                            if *op == BinOp::DivS {
                                "bvsdiv"
                            } else {
                                "bvsrem"
                            },
                            &a,
                            &b,
                        ),
                        bits,
                    )
                }
            }
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => {
            let a = memory_value_read(lhs, registers, read, resolved);
            let b = memory_value_read(rhs, registers, read, resolved);
            let test = condition(
                *cond,
                &a.term,
                &b.term,
                vlk_ir::ir::semantics::operand_width(lhs, rhs),
            );
            let then = memory_value_read(then, registers, read, resolved);
            let els = memory_value_read(els, registers, read, resolved);
            defined.extend([
                a.defined,
                b.defined,
                format!("(ite {test} {} {})", then.defined, els.defined),
            ]);
            format!("(ite {test} {} {})", then.term, els.term)
        }
        Expr::Apply { op, args } => {
            let args: Vec<Value> = args
                .iter()
                .map(|arg| memory_value_read(arg, registers, read, resolved))
                .collect();
            defined.extend(args.iter().map(|arg| arg.defined.clone()));
            applied(*op, &args)
        }
    };
    Value {
        term,
        defined: format!("(and true {})", defined.join(" ")),
    }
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
