//! Call targets loaded right before an indirect call, written into the call.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::target::Format;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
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
            let Some(Stmt::Assign { value, .. }) = assignments.next() else {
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
    super::checked(
        "passes::call_targets::inline_com_tables",
        ir,
        inline_com_tables_unchecked,
    );
}

fn inline_com_tables_unchecked(ir: &mut FunctionIr) {
    let width = vlk_arch::arch::pointer_bytes(ir.isa);
    let mut reads = FxHashMap::<u16, usize>::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for register in vlk_ir::ir::visit::statement_reads(stmt) {
            *reads.entry(register).or_default() += 1;
        }
    }
    for block_index in 0..ir.blocks.len() {
        for position in (1..ir.blocks[block_index].stmts.len()).rev() {
            let stmts = &ir.blocks[block_index].stmts;
            let Stmt::Assign {
                dest,
                value:
                    Expr::Load {
                        addr: receiver,
                        width: loaded,
                        ..
                    },
                ..
            } = &stmts[position - 1]
            else {
                continue;
            };
            let Stmt::Call {
                target: None,
                through: Some(through),
                args: Some(args),
                ..
            } = &stmts[position]
            else {
                continue;
            };
            let Some((base, offset)) = slot(through, width) else {
                continue;
            };
            let mut argument_reads = FxHashSet::default();
            for arg in args {
                vlk_ir::ir::visit::collect_reads(arg, &mut argument_reads);
            }
            if argument_reads.contains(&dest.index)
                || *loaded != width
                || dest.width != 64
                || pointer_register(base, width) != Some(dest.index)
                || reads.get(&dest.index) != Some(&1)
                || !args
                    .first()
                    .is_some_and(|first| same_pointer(first, receiver, width))
                || com_method(ir, receiver, offset).is_none()
            {
                continue;
            }
            let table = Expr::Load {
                addr: receiver.clone(),
                width,
                signed: false,
            };
            let mut replacement = stmts[position].clone();
            vlk_ir::ir::visit::replace_reads(&mut replacement, &[(dest.index, table)]);
            let stmts = &mut ir.blocks[block_index].stmts;
            stmts[position] = replacement;
            stmts.remove(position - 1);
        }
    }
}

/// Writes a table pointer loaded only for the indirect call right after it into the
/// call's target, as `((uint64_t (*)())*(uint64_t *)(*p + 0x8))(p)`. A call
/// `keeps_target` holds is left as it is.
pub fn inline_target_loads(ir: &mut FunctionIr, keeps_target: impl Fn(&FunctionIr, &Stmt) -> bool) {
    let mut indirect = FxHashSet::default();
    for (block_index, block) in ir.blocks.iter().enumerate() {
        for (position, call) in block.stmts.iter().enumerate() {
            if matches!(
                call,
                Stmt::Call {
                    target: None,
                    through: Some(_),
                    ..
                }
            ) && !keeps_target(ir, call)
            {
                indirect.insert((block_index, position));
            }
        }
    }
    super::checked("passes::call_targets::inline_target_loads", ir, |ir| {
        inline_target_loads_at(ir, &indirect);
    });
}

fn inline_target_loads_at(ir: &mut FunctionIr, indirect: &FxHashSet<(usize, usize)>) {
    if indirect.is_empty() {
        return;
    }
    let live_out = vlk_ir::ir::cfg::live_out(ir);
    for (block_index, block) in ir.blocks.iter_mut().enumerate() {
        for position in (1..block.stmts.len()).rev() {
            if !indirect.contains(&(block_index, position)) {
                continue;
            }
            let Stmt::Assign { dest, value, .. } = &block.stmts[position - 1] else {
                continue;
            };
            let overwritten = block.stmts[position]
                .call_outputs()
                .iter()
                .any(|output| output.dest.index == dest.index && output.dest.width == 64);
            if dest.width != 64
                || !(overwritten
                    || dead_after(
                        &block.stmts[position + 1..],
                        dest.index,
                        &live_out[block_index],
                    ))
                || !matches!(value, Expr::Load { width: 8, .. })
            {
                continue;
            }
            let Stmt::Call {
                through: Some(through),
                ..
            } = &block.stmts[position]
            else {
                continue;
            };
            let mut without_target = block.stmts[position].clone();
            if let Stmt::Call { through, .. } = &mut without_target {
                *through = None;
            }
            let arguments = vlk_ir::ir::visit::statement_reads(&without_target);
            let register = Expr::reg(dest.index, 64);
            let adjacent = match through {
                value if *value == register => true,
                Expr::Load { addr, width: 8, .. } => match addr.as_ref() {
                    value if *value == register => true,
                    Expr::Bin {
                        op: BinOp::Add,
                        lhs,
                        rhs,
                    } => **lhs == register && matches!(rhs.as_ref(), Expr::Const(_)),
                    _ => false,
                },
                _ => false,
            };
            if !adjacent || arguments.contains(&dest.index) {
                continue;
            }
            let replacement = vlk_ir::ir::visit::substitute_values(
                through.clone(),
                &[(dest.index, value.clone())],
            );
            if let Stmt::Call { through, .. } = &mut block.stmts[position] {
                *through = Some(replacement);
            }
            block.stmts.remove(position - 1);
        }
    }
}

/// Whether no statement after the call reads `register` before one writes all of it,
/// nor a later block when the block leaves it as it is.
fn dead_after(stmts: &[Stmt], register: u16, live_out: &FxHashSet<u16>) -> bool {
    let whole = |stmt: &Stmt| match stmt {
        Stmt::Assign { dest, .. } => dest.index == register && dest.width == 64,
        Stmt::Call { .. } => stmt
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
