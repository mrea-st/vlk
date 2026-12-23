use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind, VARIABLE_BASE};

#[cfg(test)]
mod tests;

fn whole(value: &Expr, register: u16, bits: u8) -> bool {
    if let Expr::Reg { index, width } = value
        && *index == register
    {
        return *width == bits;
    }
    vlk_ir::ir::visit::children(value)
        .into_iter()
        .all(|child| whole(child, register, bits))
}

fn replace(value: &mut Expr, phases: &[(u16, u64)], bits: u8) {
    if let Expr::Reg { index, width } = value
        && *width == bits
        && let Some((_, phase)) = phases.iter().find(|(register, _)| register == index)
    {
        *value = Expr::bin(BinOp::Add, value.clone(), Expr::number(*phase));
        // The register keeps only `bits` bits of what it is assigned, so the phase put
        // back wraps there too.
        if bits < 64 {
            *value = Expr::bin(
                BinOp::And,
                value.clone(),
                Expr::number(vlk_ir::ir::semantics::mask(u32::from(bits))),
            );
        }
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(value) {
        replace(child, phases, bits);
    }
}

/// Those of `phases` whose register the function can hold another value in: a variable
/// that every statement reads and writes whole, and that has no value on entry.
pub(super) fn movable(ir: &FunctionIr, phases: &[(u16, u64)]) -> Vec<(u16, u64)> {
    if phases.is_empty() {
        return Vec::new();
    }
    let Some(demanded) = crate::ssa::entry_demands(ir, &[]) else {
        return Vec::new();
    };
    let bits = super::pointer_bits(ir);
    phases
        .iter()
        .copied()
        .filter(|(register, _)| {
            *register >= VARIABLE_BASE
                && demanded.get(register).copied().unwrap_or(0) == 0
                && !ir.params.iter().any(|param| param.index == *register)
                && ir.blocks.iter().flat_map(|block| &block.stmts).all(|stmt| {
                    let writes = vlk_ir::ir::visit::statement_writes(stmt);
                    (!writes.contains(register)
                        || matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == *register && dest.width == bits))
                        && stmt.operands().into_iter().all(|value| whole(value, *register, bits))
                })
        })
        .collect()
}

/// Makes each register of `phases` that is [`movable`] hold what lies its phase before,
/// and returns those registers.
pub(super) fn normalize(ir: &mut FunctionIr, phases: &[(u16, u64)]) -> Vec<u16> {
    let phases = movable(ir, phases);
    if phases.is_empty() {
        return Vec::new();
    }
    let bits = super::pointer_bits(ir);
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for value in stmt.operands_mut() {
            replace(value, &phases, bits);
        }
        if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
            && let Some((_, phase)) = phases.iter().find(|(register, _)| *register == dest.index)
        {
            // The register keeps the low bits alone, whether or not the value wraps there.
            let mut assigned = &*value;
            if let Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } = assigned
                && bits == 32
                && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
            {
                assigned = lhs;
            }
            *value = Expr::bin(BinOp::Sub, assigned.clone(), Expr::number(*phase));
        }
    }
    crate::passes::simplify::simplify(ir);
    phases.into_iter().map(|(register, _)| register).collect()
}
