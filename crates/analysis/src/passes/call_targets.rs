//! Call targets loaded right before an indirect call, written into the call.

use rustc_hash::FxHashSet;

use vlk_base::target::Format;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::CType;

/// `value` without the mask that cuts it to a 32-bit pointer.
fn unmask(value: &Expr, pointer_width: u8) -> &Expr {
    match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if pointer_width == 4 && **rhs == Expr::Const(0xffff_ffff) => lhs.as_ref(),
        _ => value,
    }
}

/// The register `value` reads a whole pointer from.
fn pointer_register(value: &Expr, pointer_width: u8) -> Option<u16> {
    match unmask(value, pointer_width) {
        Expr::Reg { index, width } if *width == 64 || *width == pointer_width * 8 => Some(*index),
        _ => None,
    }
}

/// Whether both values are the same pointer.
pub fn same_pointer(one: &Expr, other: &Expr, pointer_width: u8) -> bool {
    match (
        pointer_register(one, pointer_width),
        pointer_register(other, pointer_width),
    ) {
        (Some(one), Some(other)) => one == other,
        _ => one == other,
    }
}

pub fn slot(through: &Expr, pointer_width: u8) -> Option<(&Expr, u64)> {
    let Expr::Load { addr, width, .. } = through else {
        return None;
    };
    if *width != pointer_width {
        return None;
    }
    match unmask(addr, pointer_width) {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(offset) => Some((unmask(lhs, pointer_width), *offset)),
            _ => None,
        },
        base => Some((base, 0)),
    }
}

pub fn receiver_type<'ir>(
    ir: &'ir FunctionIr,
    receiver: &Expr,
    depth: usize,
) -> Option<&'ir CType> {
    if depth == 0 {
        return None;
    }
    match receiver {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if **rhs == Expr::Const(0xffff_ffff) => receiver_type(ir, lhs, depth - 1),
        Expr::Reg { index, width }
            if *width == 64 || *width == vlk_arch::arch::pointer_bytes(ir.isa) * 8 =>
        {
            if let Some(ty) = ir
                .params
                .iter()
                .find(|param| param.index == *index)
                .map(|param| &param.ty)
                .or_else(|| ir.value_types.get(index))
            {
                return Some(ty);
            }
            let mut assignments = ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *index));
            let Some(Stmt {
                kind: StmtKind::Assign { value, .. },
                ..
            }) = assignments.next()
            else {
                return None;
            };
            if assignments.next().is_some() {
                return None;
            }
            receiver_type(ir, value, depth - 1)
        }
        Expr::Load { addr, width, .. } if *width == vlk_arch::arch::pointer_bytes(ir.isa) => {
            let Some(offset) = super::frame_slots::checked_frame_slot(
                addr,
                0,
                vlk_arch::arch::stack_pointer(ir.isa),
            ) else {
                return None;
            };
            ir.stack_params
                .iter()
                .find(|param| param.offset == offset)
                .map(|param| &param.ty)
        }
        _ => None,
    }
}

pub fn com_method<'ir>(
    ir: &'ir FunctionIr,
    receiver: &Expr,
    offset: u64,
) -> Option<&'ir vlk_types::types::Member> {
    let ty = receiver_type(ir, receiver, 8);
    let Some(interface) = ty.and_then(CType::pointee_struct) else {
        return None;
    };
    let mut tables = ir.members.iter().filter(|member| {
        member.structure == interface && member.offset == 0 && member.name == "lpVtbl"
    });
    let Some(table) = tables.next() else {
        return None;
    };
    if tables.next().is_some() {
        return None;
    }
    let Some(table_name) = table.ty.pointee_struct() else {
        return None;
    };
    if table.width != u64::from(vlk_arch::arch::pointer_bytes(ir.isa))
        || table_name != format!("{interface}Vtbl")
    {
        return None;
    }
    let Ok(offset) = i64::try_from(offset) else {
        return None;
    };
    let mut methods = ir
        .members
        .iter()
        .filter(|member| member.structure == table_name && member.offset == offset);
    let Some(method) = methods.next() else {
        return None;
    };
    if methods.next().is_some() || method.width != u64::from(vlk_arch::arch::pointer_bytes(ir.isa))
    {
        return None;
    }
    let CType::Pointer(function) = &method.ty else {
        return None;
    };
    let CType::Function { params, .. } = function.as_ref() else {
        return None;
    };
    if params.first().and_then(CType::pointee_struct) != Some(interface) {
        return None;
    }
    Some(method)
}

/// Writes the table load of a COM call's receiver into the call's target, as
/// `p->lpVtbl->Method(p)` reads, when the loaded table pointer has no other reader.
pub fn inline_com_tables(ir: &mut FunctionIr, format: Option<Format>) {
    if !matches!(format, Some(Format::Pe | Format::Coff)) {
        return;
    }
    super::checked("passes::call_targets::inline_com_tables", ir, |ir| {
        let width = vlk_arch::arch::pointer_bytes(ir.isa);
        inline_loads(ir, |ir, call, receiver| {
            let StmtKind::Call(Call {
                through: Some(through),
                args: Some(args),
                ..
            }) = &call.kind
            else {
                return false;
            };
            slot(through, width).is_some_and(|(_, offset)| {
                args.first()
                    .is_some_and(|first| same_pointer(first, receiver, width))
                    && com_method(ir, receiver, offset).is_some()
            })
        });
    });
}

/// Writes a table pointer loaded only for the indirect call right after it into the
/// call's target, as `((uint64_t (*)())*(uint64_t *)(*p + 0x8))(p)`. A call
/// `keeps_target` holds is left as it is.
pub fn inline_target_loads(ir: &mut FunctionIr, keeps_target: impl Fn(&FunctionIr, &Stmt) -> bool) {
    super::checked("passes::call_targets::inline_target_loads", ir, |ir| {
        inline_loads(ir, |ir, call, _| !keeps_target(ir, call));
    });
}

/// Writes the pointer loaded right before an indirect call into the call's target, where
/// nothing else reads it and `joins` agrees, given the call and the address loaded from.
fn inline_loads(ir: &mut FunctionIr, joins: impl Fn(&FunctionIr, &Stmt, &Expr) -> bool) {
    let width = vlk_arch::arch::pointer_bytes(ir.isa);
    let mut pairs = Vec::new();
    let mut live_out = None;
    for (block_index, block) in ir.blocks.iter().enumerate() {
        for (position, pair) in block.stmts.windows(2).enumerate() {
            let [
                Stmt {
                    kind:
                        StmtKind::Assign {
                            dest,
                            value:
                                value @ Expr::Load {
                                    addr,
                                    width: loaded,
                                    ..
                                },
                            ..
                        },
                    ..
                },
                call @ Stmt {
                    kind:
                        StmtKind::Call(Call {
                            target: None,
                            through: Some(through),
                            ..
                        }),
                    ..
                },
            ] = pair
            else {
                continue;
            };
            let base = slot(through, width).map_or(through, |(base, _)| base);
            if dest.width < width * 8
                || *loaded != width
                || pointer_register(base, width) != Some(dest.index)
            {
                continue;
            }
            let mut without_target = call.clone();
            if let StmtKind::Call(Call { through, .. }) = &mut without_target.kind {
                *through = None;
            }
            let overwritten = call
                .call_outputs()
                .iter()
                .any(|output| output.dest.index == dest.index && output.dest.width == 64);
            let live_out = live_out.get_or_insert_with(|| vlk_ir::ir::cfg::live_out(ir));
            if vlk_ir::ir::visit::statement_reads_register(&without_target, dest.index)
                || !(overwritten
                    || dead_after(
                        &block.stmts[position + 2..],
                        dest.index,
                        &live_out[block_index],
                    ))
                || !joins(ir, call, addr)
            {
                continue;
            }
            pairs.push((block_index, position, (dest.index, value.clone())));
        }
    }
    for (block, position, replacement) in pairs.into_iter().rev() {
        let stmts = &mut ir.blocks[block].stmts;
        if let StmtKind::Call(Call { through, .. }) = &mut stmts[position + 1].kind
            && let Some(target) = through.take()
        {
            *through = Some(vlk_ir::ir::visit::substitute_values(target, &[replacement]));
        }
        stmts.remove(position);
    }
}

/// Whether no statement after the call reads `register` before one writes all of it,
/// nor a later block when the block leaves it as it is.
fn dead_after(stmts: &[Stmt], register: u16, live_out: &FxHashSet<u16>) -> bool {
    let whole = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Assign { dest, .. } => dest.index == register && dest.width == 64,
        StmtKind::Call(_) => stmt
            .call_outputs()
            .iter()
            .any(|output| output.dest.index == register && output.dest.width == 64),
        _ => false,
    };
    for stmt in stmts {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        if reads.contains(&register) {
            return false;
        }
        if writes.contains(&register) {
            return whole(stmt);
        }
    }
    !live_out.contains(&register)
}

#[cfg(test)]
mod tests;
