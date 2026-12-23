use rustc_hash::FxHashMap;

use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind, VALUE_BASE, VARIABLE_BASE};

pub(crate) fn register_scales(ir: &FunctionIr) -> FxHashMap<u16, u64> {
    let mut scales = FxHashMap::default();
    let mut writes = FxHashMap::<u16, usize>::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            *writes.entry(register).or_default() += 1;
        }
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            continue;
        };
        if dest.index < VARIABLE_BASE || dest.width != 64 {
            continue;
        }
        let (index, scale) = match value {
            Expr::Bin {
                op: BinOp::Mul,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (index, Expr::Const(scale, _)) | (Expr::Const(scale, _), index) => (index, *scale),
                _ => continue,
            },
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } => match rhs.as_ref() {
                Expr::Const(shift, _) if *shift < 31 => (lhs.as_ref(), 1u64 << shift),
                _ => continue,
            },
            _ => continue,
        };
        // A 32-bit index times this scale cannot wrap a signed 64-bit offset.
        if !(2..=i32::MAX as u64).contains(&scale) {
            continue;
        }
        let bounded = match index {
            Expr::Reg { width, .. } => matches!(width, 8 | 16 | 32),
            Expr::Load { width, .. } | Expr::SignExtend { width, .. } => matches!(width, 1 | 2 | 4),
            _ => false,
        };
        if bounded {
            scales.insert(dest.index, scale);
        }
    }
    scales.retain(|register, _| {
        writes.get(register) == Some(&1) && !ir.params.iter().any(|param| param.index == *register)
    });
    if scales.is_empty() {
        return scales;
    }
    let candidates = scales.keys().copied().collect();
    let Some(unobserved) = crate::ssa::unobserved_on_entry(ir, &[u64::MAX], candidates) else {
        return FxHashMap::default();
    };
    scales.retain(|register, _| unobserved.contains(register));
    scales
}

/// The scales of [`register_scales`], and the alignment of every other variable that
/// has one in all its values.
pub fn address_register_scales(ir: &FunctionIr) -> FxHashMap<u16, u64> {
    let mut scales = register_scales(ir);
    let Some(ssa) = crate::ssa::build(ir) else {
        return scales;
    };
    let ranges = crate::ssa::ranges::Ranges::solve(&ssa);
    let mut zeros: FxHashMap<u16, u32> = FxHashMap::default();
    for (value, register) in (VALUE_BASE..).zip(&ssa.origin) {
        if *register >= VARIABLE_BASE
            && let Some(fact) = ranges.fact(value)
        {
            let clear = fact.zeros.trailing_ones();
            let known = zeros.entry(*register).or_insert(clear);
            *known = (*known).min(clear);
        }
    }
    for param in &ir.params {
        zeros.remove(&param.index);
    }
    for (register, bits) in zeros {
        if bits > 0 {
            scales.entry(register).or_insert(1 << bits.min(31));
        }
    }
    scales
}
