use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::opaque;
use vlk_ir::ir::visit::{children, statement_registers};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, StmtKind, VARIABLE_BASE};
use vlk_types::types::CType;

use super::{Groups, interference, rename};

/// Reuses same-origin pointer locals once their printed types and layouts
/// are known. No definition or memory access moves.
pub(crate) fn reuse_pointers(ir: &mut FunctionIr) {
    // A protected call can leave before later definitions in its block.
    if !ir.code.landing_pads.is_empty() || ir.code.blocks.iter().any(opaque) {
        return;
    }
    let mut excluded = FxHashSet::default();
    let mut defined = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                defined.insert(dest.index);
                // Partial register writes also appear as full-width masks
                // and merges, even when a declared type remains a pointer.
                if dest.width != 64
                    || matches!(
                        value,
                        Expr::Bin {
                            op: BinOp::And | BinOp::Or | BinOp::Xor,
                            ..
                        }
                    )
                {
                    excluded.insert(dest.index);
                }
            }
            StmtKind::Call(_) => {
                let (writes, reads) = statement_registers(stmt);
                excluded.extend(writes);
                excluded.extend(&reads);
                // Implicit machine-register arguments are not renamed.
                excluded.extend(
                    ir.code
                        .variable_registers
                        .iter()
                        .filter_map(|(variable, origin)| {
                            reads.contains(origin).then_some(*variable)
                        }),
                );
            }
            _ => {}
        }
        for operand in stmt.operands() {
            narrow_reads(operand, &mut excluded);
        }
    }
    let mut origins: BTreeMap<RegisterIndex, Vec<RegisterIndex>> = BTreeMap::new();
    for (&variable, &origin) in &ir.code.variable_registers {
        if variable >= VARIABLE_BASE && defined.contains(&variable) && !excluded.contains(&variable)
        {
            origins.entry(origin).or_default().push(variable);
        }
    }
    let several = |origins: &BTreeMap<_, Vec<_>>| {
        let mut variables = origins.values();
        variables.any(|variables| variables.len() > 1)
    };
    if !several(&origins) {
        return;
    }
    let types = crate::types::variables::types(ir);
    for variables in origins.values_mut() {
        variables.retain(|variable| types.get(variable).is_some_and(|ty| known_layout(ir, ty)));
    }
    if !several(&origins) {
        return;
    }
    let (interferes, _, entry) = interference(ir, &|_| None);
    let mut groups = Groups::default();
    for variables in origins.values() {
        for (at, variable) in variables.iter().enumerate() {
            for earlier in &variables[..at] {
                if types[earlier] == types[variable]
                    && groups.join(*earlier, *variable, &interferes, &entry)
                {
                    break;
                }
            }
        }
    }
    if groups.leader.is_empty() {
        return;
    }
    let renamed: FxHashMap<RegisterIndex, RegisterIndex> = groups
        .leader
        .keys()
        .map(|variable| (*variable, groups.find(*variable)))
        .collect();
    let class = |variable: RegisterIndex| renamed.get(&variable).copied().unwrap_or(variable);
    let mut candidate = ir.clone();
    for stmt in candidate
        .code
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        rename(stmt, &renamed);
    }
    candidate
        .code
        .variable_registers
        .retain(|variable, _| !renamed.contains_key(variable));
    candidate
        .types
        .value_types
        .retain(|variable, _| !renamed.contains_key(variable));
    for variable in renamed.values() {
        candidate
            .types
            .value_types
            .insert(*variable, types[variable].clone());
    }
    for variable in &mut candidate.types.pointer_values {
        *variable = class(*variable);
    }
    candidate.types.pointer_values.sort_unstable();
    candidate.types.pointer_values.dedup();
    for access in &mut candidate.types.accesses {
        access.register = class(access.register);
    }
    for structure in &mut candidate.types.structures {
        for variable in &mut structure.elements {
            *variable = class(*variable);
        }
        structure.elements.sort_unstable();
        structure.elements.dedup();
    }
    // Combining uses must not change inference, including types of other
    // variables whose loaded element types depend on these pointers.
    let after = crate::types::variables::types(&candidate);
    if types
        .iter()
        .all(|(variable, ty)| after.get(&class(*variable)) == Some(ty))
    {
        *ir = candidate;
    }
}

fn narrow_reads(expr: &Expr, excluded: &mut FxHashSet<RegisterIndex>) {
    if let Expr::Reg { index, width } = expr
        && *width != 64
    {
        excluded.insert(*index);
    }
    for child in children(expr) {
        narrow_reads(child, excluded);
    }
}

fn known_layout(ir: &FunctionIr, ty: &CType) -> bool {
    if let Some(size) = ty.pointee_size(vlk_arch::arch::pointer_bytes(ir.isa)) {
        return size != 0;
    }
    let Some(name) = ty.pointee_struct() else {
        return false;
    };
    ir.types
        .structures
        .iter()
        .any(|structure| structure.name == name)
        || ir
            .types
            .definitions
            .iter()
            .any(|definition| definition.name == format!("struct {name}"))
}

#[cfg(test)]
mod tests;
