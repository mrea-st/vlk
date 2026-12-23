//! Every bit of an operation's result is undefined when an operand has an undefined
//! bit, except where a constant mask or shift fixes it. Values handed on may differ in
//! masked bits; branches, addresses and stores are compared whole.

use std::collections::BTreeSet;

use super::side::Side;
use super::{Application, Candidate};
use crate::{BITS, Script};
use vlk_ir::ir::{BinOp, Expr, Operation, StmtKind};
use vlk_smt::smt::{constant, low};

/// Where the masks' registers start: the mask of register `r` is `r` past it.
const BASE: u16 = 0x8000;

pub(super) fn of(register: u16) -> u16 {
    BASE + register
}

pub(super) fn is(register: u16) -> bool {
    register >= BASE
}

pub(super) fn masked(registers: &[u16]) -> BTreeSet<u16> {
    registers
        .iter()
        .filter(|&&register| is(register))
        .map(|register| register - BASE)
        .collect()
}

/// The registers the original side may give undefined bits: those assigned
/// an undefined value or a value read from one of them. None when a register
/// of either side is past [`BASE`] already, which a mask would be taken for.
pub(super) fn registers(application: &Application) -> Option<BTreeSet<u16>> {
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
    let mut found = BTreeSet::new();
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

fn reads_undefined(expr: &Expr, found: &BTreeSet<u16>) -> bool {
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
pub(super) fn candidate(register: u16) -> Candidate {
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

/// The mask of `expr` on the original side, `side`, given the registers that
/// carry one; none when no bit of it is undefined.
pub(super) fn mask(
    script: &mut Script,
    side: &mut Side,
    expr: &Expr,
    masked: &BTreeSet<u16>,
) -> Option<String> {
    let term = match expr {
        Expr::Const(..) | Expr::Load { .. } => return None,
        Expr::Reg { index, width } => {
            if !masked.contains(index) {
                return None;
            }
            low(&side.term(script, of(*index)), u32::from(*width))
        }
        Expr::Apply {
            op: Operation::Undefined,
            ..
        } => constant(u64::MAX),
        Expr::Bin { op, lhs, rhs, .. } => match (op, lhs.as_ref(), rhs.as_ref()) {
            (BinOp::And | BinOp::Or, other, Expr::Const(value, _))
            | (BinOp::And | BinOp::Or, Expr::Const(value, _), other) => {
                let inner = mask(script, side, other, masked)?;
                let kept = if *op == BinOp::And { *value } else { !*value };
                format!("(bvand {inner} {})", constant(kept))
            }
            (BinOp::Shl | BinOp::Shr | BinOp::Sar, value, Expr::Const(count @ 0..64, _)) => {
                let inner = mask(script, side, value, masked)?;
                let shift = match op {
                    BinOp::Shl => "bvshl",
                    BinOp::Shr => "bvlshr",
                    _ => "bvashr",
                };
                format!("({shift} {inner} {})", constant(*count))
            }
            _ => spread(script, side, expr, masked)?,
        },
        _ => spread(script, side, expr, masked)?,
    };
    Some(script.define(BITS, term))
}

/// Every bit, when an operand has an undefined bit.
fn spread(
    script: &mut Script,
    side: &mut Side,
    expr: &Expr,
    masked: &BTreeSet<u16>,
) -> Option<String> {
    let inner: Vec<String> = vlk_ir::ir::visit::children(expr)
        .into_iter()
        .filter_map(|child| mask(script, side, child, masked))
        .collect();
    let any = match &inner[..] {
        [] => return None,
        [one] => one.clone(),
        _ => format!("(bvor {})", inner.join(" ")),
    };
    let none = constant(0);
    Some(format!(
        "(ite (= {any} {none}) {none} {})",
        constant(u64::MAX)
    ))
}

pub(super) fn set(before: &mut Side, after: &mut Side, register: u16, term: &str) {
    for side in [before, after] {
        side.registers.insert(of(register), term.to_owned());
    }
}
