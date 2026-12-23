use rustc_hash::FxHashMap;

use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind, VARIABLE_BASE};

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
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (index, Expr::Const(scale)) | (Expr::Const(scale), index) => (index, *scale),
                _ => continue,
            },
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            } => match rhs.as_ref() {
                Expr::Const(shift) if *shift < 31 => (lhs.as_ref(), 1u64 << shift),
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

pub fn address_register_scales(ir: &FunctionIr) -> FxHashMap<u16, u64> {
    let mut scales = register_scales(ir);
    if !ir.landing_pads.is_empty() {
        return scales;
    }
    let mut written = rustc_hash::FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            if register >= VARIABLE_BASE {
                written.insert(register);
            }
        });
    }
    for param in &ir.params {
        written.remove(&param.index);
    }
    let Some(defined) = crate::ssa::unobserved_on_entry(ir, &[u64::MAX], written) else {
        return scales;
    };
    for (register, scale) in aligned_registers(ir, &defined) {
        scales.entry(register).or_insert(scale);
    }
    scales
}

/// The alignment of each register of `defined`, whose definitions alone give
/// the values it is read with; any other holds unknown bits.
fn aligned_registers(ir: &FunctionIr, defined: &rustc_hash::FxHashSet<u16>) -> FxHashMap<u16, u64> {
    let mut zeros: FxHashMap<u16, u32> = defined.iter().map(|register| (*register, 64)).collect();
    // Start with all low bits clear, then discard every bit any definition
    // can set. This also proves alignment for initialized loop counters.
    for _ in 0..=64 {
        let mut changed = false;
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            let read = |register, _| {
                let bits = zeros.get(&register).copied().unwrap_or(0);
                crate::ssa::ranges::Fact::bits(vlk_ir::ir::semantics::mask(bits), 0)
            };
            let bits = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } if dest.width == 64 => {
                    crate::ssa::ranges::expression(value, &read)
                        .map_or(0, |fact| fact.zeros.trailing_ones())
                }
                _ => 0,
            };
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                if let Some(known) = zeros.get_mut(&register) {
                    let next = (*known).min(bits);
                    changed |= next != *known;
                    *known = next;
                }
            });
        }
        if !changed {
            zeros.retain(|_, bits| *bits > 0);
            return zeros
                .into_iter()
                .map(|(register, bits)| (register, 1u64 << bits.min(31)))
                .collect();
        }
    }
    FxHashMap::default()
}
