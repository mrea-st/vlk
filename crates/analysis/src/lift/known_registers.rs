//! The constants registers hold, for navigation, before rendering passes discard machine
//! accesses.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{Block, Expr};
use vlk_loader::loader::Image;

pub fn resolve(expr: &Expr, values: &rustc_hash::FxHashMap<RegisterIndex, Expr>) -> Expr {
    let mut resolved = expr.clone();
    resolve_in_place(&mut resolved, values);
    resolved
}

fn resolve_in_place(expr: &mut Expr, values: &rustc_hash::FxHashMap<RegisterIndex, Expr>) {
    if let Expr::Reg { index, width } = expr {
        if let Some(Expr::Const(value, origin)) = values.get(index) {
            let low = if *width >= 64 {
                *value
            } else {
                *value & ((1u64 << *width) - 1)
            };
            *expr = if low == *value {
                Expr::literal(low, *origin)
            } else {
                Expr::number(low)
            };
        }
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        resolve_in_place(child, values);
    }
    if let Expr::Bin { .. } = expr
        && let Expr::Bin {
            op,
            width,
            lhs,
            rhs,
            ..
        } = std::mem::replace(expr, Expr::number(0))
    {
        *expr = Expr::op(op, width, *lhs, *rhs);
    }
}

pub fn advance(stmt: &vlk_ir::ir::Stmt, values: &mut FxHashMap<RegisterIndex, Expr>) {
    let assigned = match &stmt.kind {
        vlk_ir::ir::StmtKind::Assign { dest, value, .. } if dest.width >= 32 => {
            let mut value = resolve(value, values);
            if dest.width == 32 && !matches!(value, Expr::Const(value, _) if value >> 32 == 0) {
                value = Expr::bin(vlk_ir::ir::BinOp::And, value, Expr::number(u32::MAX as u64));
            }
            Some((dest.index, value))
        }
        _ => None,
    };
    vlk_ir::ir::visit::for_each_write(stmt, |register| {
        values.remove(&register);
    });
    // Propagating a load could invent another read, or reuse stale memory.
    if let Some((register, value @ Expr::Const(..))) = assigned {
        values.insert(register, value);
    }
}

/// Only constants that agree on every incoming path reach a block. Exception
/// entries receive unknown registers, independently of their normal predecessors.
pub fn constants(blocks: &[Block], image: &Image) -> Vec<FxHashMap<RegisterIndex, Expr>> {
    let starts = blocks
        .iter()
        .enumerate()
        .filter(|(at, block)| *at == 0 || image.landing_pads.contains_key(&block.start))
        .map(|(at, _)| (at, FxHashMap::default()));
    vlk_ir::ir::cfg::forward(
        &mut vlk_ir::ir::cfg::analysis(
            |values: &mut FxHashMap<RegisterIndex, Expr>, _, stmt| advance(stmt, values),
            vlk_ir::ir::cfg::agree,
        ),
        blocks,
        &vlk_ir::ir::cfg::Cfg::normal(blocks),
        starts,
    )
    .into_iter()
    .map(Option::unwrap_or_default)
    .collect()
}
