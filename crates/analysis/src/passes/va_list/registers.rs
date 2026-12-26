//! Fields of a list that the compiler keeps in registers: it knows what the
//! setup stores, and starts a register with that instead of a load.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::Cfg;
use vlk_ir::ir::visit::{statement_reads, statement_writes_register};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, RegRef, Stmt, StmtKind};

use super::region::{Slots, constant_slots, step_slots};
use super::{Held, Known, List, address, held, list_reached, reads_slots, slot};

type At = (usize, usize);

/// Where a register takes what a field holds, and where it moves on.
#[derive(Default)]
struct Writes {
    sets: Vec<At>,
    steps: Vec<(At, RegRef)>,
    other: bool,
}

/// Reads each field from the list where a register that stands for it starts.
/// A field nothing else reads is also stored to each time its register moves
/// on: its bytes are free to hold that.
pub(super) fn keep_in_list(ir: &mut FunctionIr, list: &List) {
    for field in list.fields() {
        start_from_list(ir, list, field);
    }
    let slots = constant_slots(ir, list);
    read_areas(ir, list, &slots);
    if !list_reached(ir, list) {
        store_steps(ir, list, &slots);
    }
}

/// What `field` holds, where `known` has it whole or in constants.
fn content(known: &Slots, field: (i64, u8), big_endian: bool) -> Option<Expr> {
    let slots = known.iter().map(|(slot, value)| (*slot, value));
    super::stored(slots, field, big_endian)
        .filter(|value| matches!(value, Expr::Const(..)) || known.contains_key(&field))
}

/// The register `expr` is, or is a constant away from; none for an address in
/// the frame.
fn moved_from(expr: &Expr, sp: RegisterIndex) -> Option<RegisterIndex> {
    match expr {
        Expr::Reg { index, .. } => Some(*index).filter(|index| *index != sp),
        Expr::SignExtend { value, .. } => moved_from(value, sp),
        Expr::Bin {
            op: BinOp::Add | BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => moved_from(lhs, sp),
        _ => None,
    }
}

/// The registers that are loaded from `field` or stored there, with those
/// they are copied to or from.
pub(super) fn stand_for(ir: &FunctionIr, list: &List, field: (i64, u8)) -> BTreeSet<RegisterIndex> {
    let mut found = BTreeSet::new();
    loop {
        let before = found.len();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } if slot(addr, list.sp) == Some(field.0) && *width == field.1 => {
                    found.extend(moved_from(value, list.sp));
                }
                StmtKind::Assign { dest, value, .. } => {
                    let from = moved_from(value, list.sp);
                    if from.is_some_and(|from| found.contains(&from))
                        || held(value, list, &Known::default())
                            .is_some_and(|(held, _)| held.field == field)
                    {
                        found.insert(dest.index);
                    }
                    if found.contains(&dest.index) {
                        found.extend(from);
                    }
                }
                _ => {}
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

/// Loads `field` into each register that stands for it where that is set to
/// what the field holds, or is about to.
fn start_from_list(ir: &mut FunctionIr, list: &List, field: (i64, u8)) {
    let registers = stand_for(ir, list, field);
    if registers.is_empty() {
        return;
    }
    let slots = constant_slots(ir, list);
    let big_endian = ir.big_endian;
    let load = || Expr::load(address(list.sp, field.0), field.1);
    for (block, known) in ir.code.blocks.iter_mut().zip(slots) {
        let Some(mut known) = known else {
            continue;
        };
        // The registers set before the field is.
        let mut early: BTreeMap<RegisterIndex, (RegRef, Expr)> = BTreeMap::new();
        let mut stmts = Vec::new();
        for mut stmt in std::mem::take(&mut block.stmts) {
            let holds = content(&known, field, big_endian);
            let goes_on = match &stmt.kind {
                StmtKind::Assign { .. } => true,
                StmtKind::Store { addr, width, .. } => slot(addr, list.sp)
                    .is_some_and(|at| vlk_ir::ir::frame::apart(field, (at, *width))),
                _ => false,
            };
            let reads = statement_reads(&stmt);
            early.retain(|register, (dest, value)| {
                let ready = holds.as_ref() == Some(value);
                let needed = !goes_on || reads.contains(register);
                if ready && needed {
                    stmts.push(Stmt::assign(*dest, load()));
                }
                !(ready && needed) && !statement_writes_register(&stmt, *register)
            });
            if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
                && registers.contains(&dest.index)
                && dest.width >= field.1 * 8
            {
                let constant = match &*value {
                    Expr::Const(value, _) => Some(Expr::number(*value)),
                    value => slot(value, list.sp).map(|offset| address(list.sp, offset)),
                };
                if constant.is_some() && constant == holds {
                    *value = load();
                } else if let Some(constant) = constant {
                    early.insert(dest.index, (*dest, constant));
                }
            }
            step_slots(&mut known, &stmt, list, big_endian);
            stmts.push(stmt);
        }
        let holds = content(&known, field, big_endian);
        stmts.extend(
            early
                .into_values()
                .filter(|(_, value)| holds.as_ref() == Some(value))
                .map(|(dest, _)| Stmt::assign(dest, load())),
        );
        block.stmts = stmts;
    }
}

/// Keeps in the list each field that its register alone holds.
fn store_steps(ir: &mut FunctionIr, list: &List, slots: &[Option<Slots>]) {
    let moved: Vec<((i64, u8), Writes)> = list
        .fields()
        .into_iter()
        .filter_map(|field| Some((field, holder(ir, list, field, slots)?)))
        .collect();
    let mut stores: Vec<(At, Stmt)> = Vec::new();
    for ((offset, width), writes) in moved {
        for (block, position) in writes.sets {
            if let StmtKind::Assign { value, .. } = &mut ir.code.blocks[block].stmts[position].kind
            {
                *value = Expr::load(address(list.sp, offset), width);
            }
        }
        stores.extend(writes.steps.into_iter().map(|(at, dest)| {
            let value = Expr::reg(dest.index, dest.width);
            (at, Stmt::store(address(list.sp, offset), value, width))
        }));
    }
    stores.sort_by_key(|(at, _)| *at);
    for ((block, position), store) in stores.into_iter().rev() {
        ir.code.blocks[block].stmts.insert(position + 1, store);
    }
}

/// The writes of the one register that stands for `field`, which nothing reads.
fn holder(
    ir: &FunctionIr,
    list: &List,
    field: (i64, u8),
    slots: &[Option<Slots>],
) -> Option<Writes> {
    let bits = field.1 * 8;
    let mut found: BTreeMap<RegisterIndex, Writes> = BTreeMap::new();
    for (block, contents) in ir.code.blocks.iter().enumerate() {
        let Some(mut known) = slots[block].clone() else {
            continue;
        };
        for (position, stmt) in contents.stmts.iter().enumerate() {
            let at = (block, position);
            if stmt
                .operands()
                .into_iter()
                .any(|expr| reads_slots(expr, list.sp, &[field]))
            {
                return None;
            }
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    let writes = found.entry(dest.index).or_default();
                    let before = Held { field, past: 0 };
                    let own: Known = [false, true]
                        .map(|exact| ((dest.index, exact), before))
                        .into_iter()
                        .collect();
                    if dest.width < bits {
                        writes.other = true;
                    } else if content(&known, field, ir.big_endian).as_ref() == Some(value) {
                        writes.sets.push(at);
                    } else if held(value, list, &own).is_some_and(|(held, _)| held.past != 0) {
                        writes.steps.push((at, *dest));
                    } else {
                        writes.other = true;
                    }
                }
                _ => vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    found.entry(register).or_default().other = true;
                }),
            }
            step_slots(&mut known, stmt, list, ir.big_endian);
        }
    }
    let cfg = Cfg::of(ir);
    let entered = vlk_ir::ir::cfg::Liveness::of(ir);
    let mut holders = found.into_iter().filter(|(register, writes)| {
        if writes.other || writes.sets.is_empty() || writes.steps.is_empty() {
            return false;
        }
        // The field holds what it was set up with until the register moves on.
        let after = cfg.after(writes.steps.iter().map(|((block, _), _)| *block));
        !entered.enters(0, *register)
            && writes.sets.iter().all(|(block, position)| {
                !after[*block]
                    && !writes
                        .steps
                        .iter()
                        .any(|((stepped, at), _)| stepped == block && at < position)
            })
    });
    let (_, writes) = holders.next()?;
    holders.next().is_none().then_some(writes)
}

/// Counts from the area the list points to, where the code counts from the
/// address the list was given.
fn read_areas(ir: &mut FunctionIr, list: &List, slots: &[Option<Slots>]) {
    fn replace(expr: &mut Expr, area: &Expr, field: &Expr) {
        if let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } = expr
            && !matches!(rhs.as_ref(), Expr::Const(..))
        {
            for side in [lhs, rhs] {
                if side.as_ref() == area {
                    **side = field.clone();
                }
            }
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            replace(child, area, field);
        }
    }
    if !list.layout.has_register_area() {
        return;
    }
    let descriptor = list.layout.list.descriptor();
    let big_endian = ir.big_endian;
    for (contents, known) in ir.code.blocks.iter_mut().zip(slots) {
        let Some(mut known) = known.clone() else {
            continue;
        };
        for stmt in &mut contents.stmts {
            for top in descriptor.tops {
                let field = (list.base + top, descriptor.pointer);
                if let Some(area) = &content(&known, field, big_endian) {
                    let held = Expr::load(address(list.sp, field.0), field.1);
                    for operand in stmt.operands_mut() {
                        replace(operand, area, &held);
                    }
                }
            }
            step_slots(&mut known, stmt, list, big_endian);
        }
    }
}

#[cfg(test)]
mod tests;
