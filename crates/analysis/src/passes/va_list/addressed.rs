//! A list that is a pointer, where the reads of the arguments cannot be told
//! apart: the addresses the function computes count from the pointer
//! `va_start` leaves.

use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use super::{
    List, Variadic, add, address, below_frame, drop_unused_addresses, fresh_register,
    leaves_frame_open, observed, passed, read_registers_from_saves, references_ranges,
    registers_of, save_areas, saved_places, slot, start,
};
use vlk_ir::ir::{Expr, FunctionIr, Operation, RegRef, Stmt};

/// Counts every address from `first` past the entry stack pointer on from
/// `list`, and gives how many there were. None where an address in the frame
/// might be one of them.
fn count_from(
    expr: &mut Expr,
    list: RegisterIndex,
    first: i64,
    sp: RegisterIndex,
) -> Option<usize> {
    match slot(expr, sp) {
        Some(offset) if offset >= first => {
            let start = Expr::reg(list, 64);
            *expr = match offset - first {
                0 => start,
                past => add(start, Expr::number(past as u64)),
            };
            Some(1)
        }
        Some(_) => Some(0),
        None => {
            let sum = matches!(expr, Expr::Bin { .. });
            let mut count = 0;
            for child in vlk_ir::ir::visit::children_mut(expr) {
                // An index may take the stack pointer itself anywhere.
                if sum && matches!(child, Expr::Reg { index, .. } if *index == sp) {
                    return None;
                }
                count += count_from(child, list, first, sp)?;
            }
            Some(count)
        }
    }
}

pub(super) fn recover(ir: &FunctionIr, layout: Variadic) -> Option<FunctionIr> {
    if layout.has_register_area() {
        return None;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if leaves_frame_open(ir, sp) {
        return None;
    }
    let mut used = registers_of(ir);
    let mut found = passed::with_frame_addresses(ir, sp);
    found.declaration.variadic = true;
    if let Some(saved) = read_registers_from_saves(&found, layout, sp, &mut used) {
        found = saved;
    }
    let saves = crate::passes::register_saves::register_saves(&found);
    if saves.is_none() && layout.saves.is_some() {
        return None;
    }
    let list = List {
        floating: false,
        pair: false,
        layout,
        base: below_frame(&found, sp)?,
        sp,
        named: super::named_registers(ir) as i64,
        named_floats: super::named_floats(ir) as i64,
    };
    let areas = save_areas(&found, saves.as_ref(), &list)?;
    let setup = start(&found, &list, saves.as_ref(), areas)?;
    let own = saved_places(&found, saves.as_ref(), sp)?;
    passed::place(&mut found, saves.as_ref(), setup.clone())?;
    let pointer = fresh_register(&mut used)?;
    let incoming = layout.incoming(list.named);
    let mut count = 0;
    for stmt in found
        .code
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        if !vlk_ir::ir::va_list::is_list_access(stmt) {
            for expr in stmt.operands_mut() {
                count += count_from(expr, pointer, incoming, sp)?;
            }
        }
    }
    let (block, position) =
        found
            .code
            .blocks
            .iter()
            .enumerate()
            .find_map(|(block, contents)| {
                let position = contents
                    .stmts
                    .iter()
                    .position(vlk_ir::ir::va_list::is_list_access)?;
                Some((block, position))
            })?;
    // What comes before `va_start` has no list to read yet.
    if count == 0
        || found.code.blocks[..block]
            .iter()
            .flat_map(|contents| &contents.stmts)
            .chain(&found.code.blocks[block].stmts[..position])
            .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&pointer))
    {
        return None;
    }
    let taken = Expr::Load {
        addr: Box::new(address(sp, list.base)),
        width: layout.list.descriptor().pointer,
        signed: false,
    };
    found.code.blocks[block].stmts.insert(
        position + 1,
        Stmt::assign(
            RegRef {
                index: pointer,
                width: 64,
            },
            Expr::apply(Operation::VaList, vec![taken]),
        ),
    );
    crate::passes::dce::dce(&mut found);
    drop_unused_addresses(&mut found, sp, &own);
    // Every register `va_start` saves is an argument with no name.
    let unnamed: FxHashSet<RegisterIndex> = setup
        .operands()
        .into_iter()
        .filter_map(|expr| match expr {
            Expr::Reg { index, .. } if *index != sp => Some(*index),
            _ => None,
        })
        .collect();
    let mut rest = found.clone();
    rest.code.blocks[block]
        .stmts
        .retain(|stmt| !vlk_ir::ir::va_list::is_list_access(stmt));
    let live = vlk_ir::ir::cfg::Liveness::of(&rest);
    let seen = observed(&rest, |expr| references_ranges(expr, sp, &own));
    (!seen
        && live
            .entering(0)
            .all(|register| !unnamed.contains(&register)))
    .then_some(found)
}

#[cfg(test)]
mod tests;
