use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::visit::{for_each_write, statement_destinations};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Operation, StmtKind};

/// How many low bits can be set in what each variable holds. An address
/// takes a whole pointer however small its value: in a position-independent
/// image the value is only an offset from where the image is loaded.
pub fn value_bits(ir: &FunctionIr) -> FxHashMap<u16, u32> {
    let pointer = u32::from(vlk_arch::arch::pointer_bits(ir.isa));
    let variable = |index: u16| (vlk_ir::ir::TEMP_BASE..vlk_ir::ir::VALUE_BASE).contains(&index);
    let mut known: FxHashMap<u16, u32> = FxHashMap::default();
    let mut assigned = Vec::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let mut write = |index: u16, width: u32| {
            if variable(index) {
                let bits = known.entry(index).or_insert(0);
                *bits = (*bits).max(width);
            }
        };
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                write(dest.index, 0);
                if variable(dest.index) {
                    assigned.push((dest.index, u32::from(dest.width), value));
                }
            }
            StmtKind::Unsupported { .. } => for_each_write(stmt, |index| write(index, 64)),
            _ => {
                for dest in statement_destinations(stmt) {
                    write(dest.index, u32::from(dest.width));
                }
            }
        }
    }
    // Each round widens what an assignment shows to be wider, until none
    // does. A value that keeps growing, as a counter does a bit a round,
    // grows to the next width of an integer type at once.
    let mut grown: FxHashMap<u16, u32> = FxHashMap::default();
    for _ in 0..=64 {
        let mut changed = false;
        for (index, width, value) in &assigned {
            let mut bits = if address(value, &ir.addresses) {
                pointer
            } else {
                let bits = value_width_in(value, &known).min(range_bits(value, &known));
                bits.min(*width)
            };
            let entry = known.entry(*index).or_insert(0);
            if bits > *entry {
                let times = grown.entry(*index).or_insert(0);
                *times += 1;
                if *times > 2 {
                    bits = [8, 16, 32, 64]
                        .into_iter()
                        .find(|width| *width >= bits)
                        .unwrap_or(64);
                }
                *entry = bits;
                changed = true;
            }
        }
        if !changed {
            return known;
        }
    }
    for bits in known.values_mut() {
        *bits = 64;
    }
    known
}

/// The values of a variable that all extend the sign of their low `bits` up to bit `whole`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignExtended {
    pub bits: u32,
    pub whole: u32,
}

/// The variables that hold nothing but sign-extended values, and constants that fit beside
/// them.
pub fn sign_extended(ir: &FunctionIr) -> FxHashMap<u16, SignExtended> {
    let variable = |index: u16| (vlk_ir::ir::TEMP_BASE..vlk_ir::ir::VALUE_BASE).contains(&index);
    let mut held: FxHashMap<u16, Option<SignExtended>> = FxHashMap::default();
    let mut extends: FxHashSet<u16> = FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            for_each_write(stmt, |index| {
                held.insert(index, None);
            });
            continue;
        };
        if !variable(dest.index) {
            continue;
        }
        let whole = u32::from(dest.width);
        let bits = match value {
            Expr::Const(value, _) => {
                let number = vlk_ir::ir::semantics::sign_extend(*value, whole);
                [8, 16, 32]
                    .into_iter()
                    .find(|bits| vlk_ir::ir::semantics::sign_extend(*value, *bits) == number)
            }
            value => {
                extends.insert(dest.index);
                sign_bits(value)
            }
        };
        let found = bits
            .filter(|bits| *bits < whole)
            .map(|bits| SignExtended { bits, whole });
        held.entry(dest.index)
            .and_modify(|known| {
                *known = known.zip(found).map(|(known, found)| SignExtended {
                    bits: known.bits.max(found.bits),
                    whole: known.whole.min(found.whole),
                });
            })
            .or_insert(found);
    }
    held.into_iter()
        .filter(|(index, _)| extends.contains(index))
        .filter_map(|(index, held)| Some((index, held?)))
        .collect()
}

/// Whether `expr` is an address, one chosen among some, or one moved by an offset: where
/// the code does not say, it is one of the `addresses` the output names.
pub(crate) fn address(expr: &Expr, addresses: &std::collections::BTreeSet<u64>) -> bool {
    match expr {
        _ if expr.is_address() => true,
        Expr::Const(..) => expr.place().is_some_and(|value| addresses.contains(&value)),
        Expr::Select { then, els, .. } => address(then, addresses) || address(els, addresses),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => address(lhs, addresses) || address(rhs, addresses),
        _ => false,
    }
}

fn range_bits(expr: &Expr, known: &FxHashMap<u16, u32>) -> u32 {
    let read = |index: u16, width: u32| {
        Some(crate::ssa::ranges::Fact::width(
            width.min(known.get(&index).copied().unwrap_or(64)),
        ))
    };
    crate::ssa::ranges::expression(expr, &read)
        .map_or(64, |fact| 64 - fact.anywhere().hi.leading_zeros())
}

pub fn value_width_in(expr: &Expr, known: &FxHashMap<u16, u32>) -> u32 {
    let bits = |expr| value_width_in(expr, known);
    match expr {
        Expr::Reg { index, width } => {
            u32::from(*width).min(known.get(index).copied().unwrap_or(64))
        }
        Expr::Const(..) => 64 - crate::ssa::ranges::of(expr).hi.leading_zeros(),
        Expr::Load { width, signed, .. } => {
            if *signed {
                64
            } else {
                u32::from(*width) * 8
            }
        }
        Expr::SignExtend { value, width } => {
            let zero = bits(value);
            if zero < u32::from(*width) * 8 {
                zero
            } else {
                64
            }
        }
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => match op {
            BinOp::And => bits(lhs).min(bits(rhs)),
            BinOp::Or | BinOp::Xor => bits(lhs).max(bits(rhs)),
            BinOp::Add => (bits(lhs).max(bits(rhs)) + 1).min(64),
            BinOp::Mul => (bits(lhs) + bits(rhs)).min(64),
            BinOp::Shl => match rhs.as_ref() {
                Expr::Const(amount, _) => (bits(lhs) + (amount & 63) as u32).min(64),
                _ => 64,
            },
            BinOp::Shr => match rhs.as_ref() {
                Expr::Const(amount, _) => bits(lhs).saturating_sub((amount & 63) as u32),
                _ => bits(lhs),
            },
            BinOp::DivU => bits(lhs),
            BinOp::ModU => bits(lhs).min(bits(rhs)),
            // Without a sign to read, a signed operation is the unsigned one.
            BinOp::Sar | BinOp::DivS | BinOp::ModS
                if bits(lhs) < u32::from(*width)
                    && (*op == BinOp::Sar || bits(rhs) < u32::from(*width)) =>
            {
                bits(lhs)
            }
            BinOp::Sar | BinOp::DivS | BinOp::ModS => 64,
            BinOp::Sub | BinOp::MulHigh | BinOp::MulHighS => 64,
        }
        .min(u32::from(*width)),
        Expr::Select { then, els, .. } => bits(then).max(bits(els)),
        // A comparison of strings is a signed `int`.
        Expr::Apply {
            op: Operation::String(_),
            ..
        } => 64,
        Expr::Apply { .. } => vlk_ir::ir::semantics::width(expr),
    }
}

pub fn sign_bits(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::SignExtend { width, .. }
        | Expr::Load {
            width,
            signed: true,
            ..
        } => Some(u32::from(*width) * 8),
        _ => None,
    }
}
