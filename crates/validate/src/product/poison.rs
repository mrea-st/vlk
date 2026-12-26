//! The bits of each register that the original may hold any value in, whatever the others
//! are. An operation passes on those of its operands' that still reach every value: a bit
//! that only follows from undefined ones, as a copied sign does, is not among them. Values
//! handed on may differ in masked bits; branches, addresses and stores are compared whole.

use std::collections::BTreeSet;
use std::rc::Rc;
use vlk_arch::arch::RegisterIndex;

use super::side::Side;
use super::walk::unwinds;
use super::{Application, Candidate};
use crate::Script;
use vlk_ir::ir::cfg::{self, Cfg};
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, Select, Stmt, StmtKind};
use vlk_smt::smt::holds;
use vlk_smt::smt::term::{Term, Terms};

/// Where the masks' registers start: the mask of register `r` is `r` past it.
const BASE: RegisterIndex = 1 << 31;

pub(super) fn of(register: RegisterIndex) -> RegisterIndex {
    BASE + register
}

pub(super) fn is(register: RegisterIndex) -> bool {
    register >= BASE
}

pub(super) fn masked(registers: &[RegisterIndex]) -> BTreeSet<RegisterIndex> {
    registers
        .iter()
        .filter(|&&register| is(register))
        .map(|register| register - BASE)
        .collect()
}

/// The registers the original side may give undefined bits: those assigned an undefined
/// value, those a landing pad reads though the unwinder restores nothing there, and those
/// assigned a value read from one of them. None when a register
/// of either side is past [`BASE`] already, which a mask would be taken for.
pub(super) fn registers(application: &Application) -> Option<BTreeSet<RegisterIndex>> {
    let blocks = &application.before;
    let named = blocks
        .iter()
        .chain(&application.after)
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            let mut registers = BTreeSet::new();
            for expr in stmt.operands() {
                crate::registers_read(expr, &mut registers);
            }
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                registers.insert(register);
            });
            registers.last().is_some_and(|&register| is(register))
        });
    if named {
        return None;
    }
    let mut found = lost_in_pads(application);
    loop {
        let before = found.len();
        for stmt in blocks.iter().flat_map(|block| &block.stmts) {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && reads_undefined(value, &found)
            {
                found.insert(dest.index);
            }
        }
        if found.len() == before {
            return Some(found);
        }
    }
}

/// The registers a landing pad that `call` unwinds into finds nothing in. The exception and
/// the selector of its handler are in two of those the unwinder does not restore.
pub(super) fn lost(call: &Stmt) -> impl Iterator<Item = RegisterIndex> {
    let received = call
        .call()
        .and_then(|call| call.convention.landing_pad_registers());
    let received = received.map(|(exception, selector)| [exception, selector]);
    let lost = call.lost_unwinding().iter();
    lost.filter(move |register| received.is_none_or(|received| !received.contains(register)))
}

/// The registers some landing pad reads before it writes them that a call which unwinds there
/// may leave changed.
fn lost_in_pads(application: &Application) -> BTreeSet<RegisterIndex> {
    let (blocks, landing_pads) = (&application.before, &application.landing_pads);
    if landing_pads.is_empty() {
        return BTreeSet::new();
    }
    let live = super::candidates::live(blocks, &Cfg::new(blocks, landing_pads));
    let index = cfg::index(blocks);
    let mut lost = BTreeSet::new();
    for (number, block) in blocks.iter().enumerate() {
        for stmt in &block.stmts {
            for pad in unwinds(blocks, landing_pads, number, stmt) {
                let Some(&pad) = index.get(&pad) else {
                    continue;
                };
                lost.extend(self::lost(stmt).filter(|register| live[pad].contains(register)));
            }
        }
    }
    lost.remove(&application.stack_entries.0);
    lost
}

fn reads_undefined(expr: &Expr, found: &BTreeSet<RegisterIndex>) -> bool {
    match expr {
        Expr::Apply {
            op: Operation::Undefined,
            ..
        } => true,
        Expr::Reg { index, .. } => found.contains(index),
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads_undefined(child, found)),
    }
}

pub(super) fn reads_mask(expr: &Expr) -> bool {
    let mut read = BTreeSet::new();
    crate::registers_read(expr, &mut read);
    read.into_iter().any(is)
}

/// That the two sides agree on register `register` outside its mask.
pub(super) fn candidate(register: RegisterIndex) -> Candidate {
    let kept = Expr::bin(
        BinOp::And,
        Expr::Reg {
            index: register,
            width: 64,
        },
        Expr::bin(
            BinOp::Xor,
            Expr::Reg {
                index: of(register),
                width: 64,
            },
            Expr::number(u64::MAX),
        ),
    );
    (kept.clone(), kept)
}

/// The mask of the low `bits` bits of `expr` on the original side, `side`, given the
/// registers that carry one and what its undefined values are, in order; none when no bit
/// of it is undefined.
pub(super) fn mask(
    script: &mut Script,
    side: &mut Side,
    (expr, bits): (&Expr, u32),
    masked: &BTreeSet<RegisterIndex>,
    undefined: &[Term],
) -> Option<Term> {
    let terms = Rc::clone(&script.terms);
    let mut masks = Masks {
        terms: &terms,
        script,
        side,
        masked,
        root: expr,
        undefined,
    };
    let mask = masks.of(expr, bits)?;
    Some(script.define(terms.low(mask, bits)))
}

struct Masks<'a> {
    terms: &'a Terms,
    script: &'a mut Script,
    side: &'a mut Side,
    masked: &'a BTreeSet<RegisterIndex>,
    root: &'a Expr,
    undefined: &'a [Term],
}

impl Masks<'_> {
    /// The mask of `expr`, of which the low `bits` bits count.
    fn of(&mut self, expr: &Expr, bits: u32) -> Option<Term> {
        let t = self.terms;
        let mask = match expr {
            Expr::Reg { index, width } => {
                if !self.masked.contains(index) {
                    return None;
                }
                t.low(self.side.term(self.script, of(*index)), u32::from(*width))
            }
            Expr::Apply {
                op: Operation::Undefined,
                ..
            } => t.constant(u64::MAX),
            Expr::SignExtend { value, width } => {
                let width = u32::from(*width) * 8;
                let mask = self.of(value, bits.min(width))?;
                if bits <= width {
                    mask
                } else {
                    t.low(mask, width - 1)
                }
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
            } => self.operation(*op, (lhs, rhs), u32::from(*width), bits)?,
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                } = &**select;
                self.choice((*cond, *width), [lhs, rhs], [then, els], bits)?
            }
            _ => return None,
        };
        Some(self.script.define(mask))
    }

    fn operation(
        &mut self,
        op: BinOp,
        (lhs, rhs): (&Expr, &Expr),
        width: u32,
        bits: u32,
    ) -> Option<Term> {
        let t = self.terms;
        let count = match rhs {
            Expr::Const(count, _) => Some((count & 63) as u32),
            _ => None,
        };
        let read = |other: &Expr| match (op, other) {
            (BinOp::And, Expr::Const(kept, _)) => bits.min(64 - kept.leading_zeros()),
            _ => bits,
        };
        let shifted =
            |mask: Term, shift: &'static str, count: Term| t.apply(shift, &[mask, t.low(count, 6)]);
        let mask = match op {
            BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let sides = [(lhs, rhs), (rhs, lhs)];
                let masks = sides.map(|(one, other)| self.of(one, read(other)));
                let mut parts = Vec::new();
                for (number, (_, other)) in sides.into_iter().enumerate() {
                    let Some(mask) = masks[number] else {
                        continue;
                    };
                    parts.push(match op {
                        BinOp::Xor => mask,
                        BinOp::Add | BinOp::Sub => self.upper(mask, bits),
                        BinOp::Mul => {
                            let (upper, other) = (self.upper(mask, bits), self.value(other));
                            let lowest = t.apply("bvand", &[other, t.apply("bvneg", &[other])]);
                            t.apply("bvmul", &[upper, lowest])
                        }
                        _ => {
                            let mut passes = self.value(other);
                            if op == BinOp::Or {
                                passes = t.apply("bvnot", &[passes]);
                            }
                            if let Some(free) = masks[1 - number] {
                                passes = t.apply("bvor", &[passes, free]);
                            }
                            t.apply("bvand", &[mask, passes])
                        }
                    });
                }
                match parts[..] {
                    [] => return None,
                    [one] => one,
                    _ => t.apply("bvor", &parts),
                }
            }
            BinOp::Shl => {
                let mask = self.of(lhs, bits.saturating_sub(count.unwrap_or(0)))?;
                shifted(mask, "bvshl", self.value(rhs))
            }
            BinOp::Shr => {
                let mask = self.of(lhs, count.map_or(64, |count| (bits + count).min(64)))?;
                shifted(mask, "bvlshr", self.value(rhs))
            }
            // The sign and its copies are one value.
            BinOp::Sar => {
                let mask = self.of(lhs, width)?;
                shifted(t.low(mask, width - 1), "bvlshr", self.value(rhs))
            }
            _ => return None,
        };
        let apart = self.apart(lhs, rhs);
        Some(self.when(apart, mask))
    }

    /// The mask of the arm taken. Where undefined bits decide which one is, the only bit the
    /// arms differ in is undefined too.
    fn choice(
        &mut self,
        (cond, width): (Cond, u8),
        compared: [&Expr; 2],
        arms: [&Expr; 2],
        bits: u32,
    ) -> Option<Term> {
        let t = self.terms;
        let zero = t.constant(0);
        let width = u32::from(width);
        let deciding = compared.map(|expr| self.of(expr, width));
        let masks = arms.map(|expr| self.of(expr, bits));
        if deciding.iter().chain(&masks).all(Option::is_none) {
            return None;
        }
        let [then, els] = masks.map(|mask| mask.unwrap_or(zero));
        let [lhs, rhs] = compared.map(|expr| self.value(expr));
        let arm = t.choose(holds(t, cond, lhs, rhs, width), then, els);
        if deciding.iter().all(Option::is_none) {
            return Some(arm);
        }
        // What the undefined bits of one operand reach: its extremes, and the other operand.
        let sign = t.constant(1 << (width - 1));
        let mut outcomes = Vec::new();
        for (number, mask) in deciding.into_iter().enumerate() {
            let Some(mask) = mask else { continue };
            let (value, other) = if number == 0 { (lhs, rhs) } else { (rhs, lhs) };
            let least = t.apply("bvand", &[value, t.apply("bvnot", &[mask])]);
            let most = t.apply("bvor", &[value, mask]);
            let top = t.apply("bvand", &[mask, sign]);
            for reached in [
                t.apply("bvor", &[least, top]),
                t.apply("bvand", &[most, t.apply("bvnot", &[top])]),
                t.apply("bvor", &[least, t.apply("bvand", &[mask, other])]),
                least,
                most,
            ] {
                let reached = self.script.define(reached);
                let (lhs, rhs) = if number == 0 {
                    (reached, rhs)
                } else {
                    (lhs, reached)
                };
                outcomes.push(self.script.define(holds(t, cond, lhs, rhs, width)));
            }
        }
        let refused: Vec<Term> = outcomes.iter().map(|&it| t.not(it)).collect();
        let [first, second] = arms.map(|expr| self.value(expr));
        let common = self.script.define(t.apply("bvand", &[then, els]));
        let apart = t.apply("bvxor", &[first, second]);
        let apart = t.apply("bvand", &[apart, t.apply("bvnot", &[common])]);
        let bit = self.script.define(t.low(apart, bits));
        let mut independent = Vec::new();
        for expr in compared {
            independent.extend(arms.map(|arm| self.apart(expr, arm)));
        }
        let independent = t.every(&independent);
        let below = t.apply("bvsub", &[bit, t.constant(1)]);
        let either = [
            independent,
            self.apart(compared[0], compared[1]),
            t.test("or", &outcomes),
            t.test("or", &refused),
            t.equal(t.apply("bvand", &[bit, below]), zero),
        ];
        let decided: Vec<Term> = deciding
            .into_iter()
            .flatten()
            .map(|mask| t.equal(t.low(mask, width), zero))
            .collect();
        let settled = t.test("or", &[independent, t.test("and", &decided)]);
        let arm = self.when(settled, arm);
        Some(t.choose(t.test("and", &either), t.apply("bvor", &[common, bit]), arm))
    }

    fn value(&mut self, expr: &Expr) -> Term {
        let before = super::run::undefined_before(self.root, expr)
            .expect("an operand is part of the value it is read for");
        let value = self
            .side
            .evaluate(self.script, expr, &self.undefined[before..]);
        self.script.define(value.term)
    }

    /// `mask` where it is every bit from one up to the last of `bits`: a sum with such an
    /// operand reaches every value there, and carries nothing past it.
    fn upper(&mut self, mask: Term, bits: u32) -> Term {
        let t = self.terms;
        let top = t.apply("bvshl", &[mask, t.constant(u64::from(64 - bits))]);
        let top = self.script.define(top);
        let lowest = t.apply("bvneg", &[top]);
        let whole = t.equal(t.apply("bvand", &[top, lowest]), lowest);
        self.when(whole, mask)
    }

    /// That no undefined bits are read by both expressions, which could not be chosen apart.
    fn apart(&mut self, one: &Expr, other: &Expr) -> Term {
        let t = self.terms;
        let mut read = BTreeSet::new();
        crate::registers_read(one, &mut read);
        let mut defined = Vec::new();
        for &register in read
            .iter()
            .filter(|&register| self.masked.contains(register))
        {
            let shared = bits_read(one, register, u64::MAX) & bits_read(other, register, u64::MAX);
            if shared != 0 {
                let mask = self.side.term(self.script, of(register));
                let mask = t.apply("bvand", &[mask, t.constant(shared)]);
                defined.push(t.equal(mask, t.constant(0)));
            }
        }
        match defined[..] {
            [] => t.boolean(true),
            _ => t.every(&defined),
        }
    }

    fn when(&self, condition: Term, mask: Term) -> Term {
        let t = self.terms;
        if condition == t.boolean(true) {
            mask
        } else {
            t.choose(condition, mask, t.constant(0))
        }
    }
}

/// The bits of `register` that the bits `wanted` of `expr` may depend on.
fn bits_read(expr: &Expr, register: RegisterIndex, wanted: u64) -> u64 {
    match expr {
        Expr::Reg { index, width } if *index == register => {
            wanted & vlk_ir::ir::semantics::mask(u32::from(*width))
        }
        Expr::Bin {
            op: op @ (BinOp::And | BinOp::Or | BinOp::Xor),
            lhs,
            rhs,
            ..
        } => {
            let kept = |other: &Expr| match (op, other) {
                (BinOp::And, Expr::Const(kept, _)) => wanted & kept,
                _ => wanted,
            };
            bits_read(lhs, register, kept(rhs)) | bits_read(rhs, register, kept(lhs))
        }
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .fold(0, |read, child| read | bits_read(child, register, u64::MAX)),
    }
}

pub(super) fn set(before: &mut Side, after: &mut Side, register: RegisterIndex, term: Term) {
    for side in [before, after] {
        side.registers.insert(of(register), term);
    }
}
