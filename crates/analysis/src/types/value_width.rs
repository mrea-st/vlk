use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::semantics::value_width_in;
use vlk_ir::ir::visit::{for_each_write, statement_destinations};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind};

/// How many low bits can be set in what each variable holds. An address
/// takes a whole pointer however small its value: in a position-independent
/// image the value is only an offset from where the image is loaded.
pub fn value_bits(ir: &FunctionIr) -> FxHashMap<RegisterIndex, u32> {
    let pointer = u32::from(vlk_arch::arch::pointer_bits(ir.isa));
    let variable =
        |index: RegisterIndex| (vlk_ir::ir::TEMP_BASE..vlk_ir::ir::VALUE_BASE).contains(&index);
    let mut known: FxHashMap<RegisterIndex, u32> = FxHashMap::default();
    let mut assigned = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let mut write = |index: RegisterIndex, width: u32| {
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
    let mut grown: FxHashMap<RegisterIndex, u32> = FxHashMap::default();
    for _ in 0..=64 {
        let mut changed = false;
        for (index, width, value) in &assigned {
            let before = known[index];
            // As wide as any value assigned there.
            if before >= pointer.max(*width) {
                continue;
            }
            let mut bits = if address(value, &ir.code.addresses) {
                pointer
            } else {
                let bits = value_width_in(value, &known).min(*width);
                // The range only matters where it keeps this from widening the variable.
                if bits > before {
                    bits.min(range_bits(value, &known))
                } else {
                    bits
                }
            };
            if bits > before {
                let times = grown.entry(*index).or_insert(0);
                *times += 1;
                if *times > 2 {
                    bits = [8, 16, 32, 64]
                        .into_iter()
                        .find(|width| *width >= bits)
                        .unwrap_or(64);
                }
                known.insert(*index, bits);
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
pub fn sign_extended(ir: &FunctionIr) -> FxHashMap<RegisterIndex, SignExtended> {
    let variable =
        |index: RegisterIndex| (vlk_ir::ir::TEMP_BASE..vlk_ir::ir::VALUE_BASE).contains(&index);
    let mut held: FxHashMap<RegisterIndex, Option<SignExtended>> = FxHashMap::default();
    let mut extends: FxHashSet<RegisterIndex> = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            for dest in statement_destinations(stmt) {
                held.insert(dest.index, None);
            }
            // The other registers a call may change are none of the variables.
            if matches!(&stmt.kind, StmtKind::Unsupported { .. }) {
                for_each_write(stmt, |index| {
                    held.insert(index, None);
                });
            }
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
        Expr::Select(select) => address(&select.then, addresses) || address(&select.els, addresses),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => address(lhs, addresses) || address(rhs, addresses),
        _ => false,
    }
}

fn range_bits(expr: &Expr, known: &FxHashMap<RegisterIndex, u32>) -> u32 {
    let read = |index: RegisterIndex, width: u32| {
        Some(crate::ssa::ranges::Fact::width(
            width.min(known.get(&index).copied().unwrap_or(64)),
        ))
    };
    crate::ssa::ranges::expression(expr, &read)
        .map_or(64, |fact| 64 - fact.anywhere().hi.leading_zeros())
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
