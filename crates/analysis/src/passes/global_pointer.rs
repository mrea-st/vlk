use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::{Expr, Stmt, StmtKind};

/// Drops the stores that keep the global pointer in the frame, where nothing
/// else names the slot. Unoptimized code reads its table through that copy, and
/// calls restore the register from it: once those reads are folded, the copy is
/// no variable of the function, even where the address of one escapes.
pub(crate) fn drop_global_pointer_saves(
    ir: &mut vlk_ir::ir::FunctionIr,
    image: &vlk_loader::loader::Image,
) {
    use vlk_ir::ir::frame::frame_slot;
    let Some(global_pointer) = image.global_pointer else {
        return;
    };
    let word = vlk_arch::arch::pointer_bytes(ir.isa);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let saved = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store {
            addr,
            value: Expr::Const(value, _),
            width,
            ..
        } if *value == global_pointer && *width == word => frame_slot(addr, 0, sp),
        _ => None,
    };
    fn named(expr: &Expr, width: u8, sp: RegisterIndex, found: &mut Vec<(i64, u8)>) {
        if let Some(slot) = frame_slot(expr, 0, sp) {
            found.push((slot, width));
            return;
        }
        let width = match expr {
            Expr::Load { width, .. } => *width,
            _ => 1,
        };
        for child in vlk_ir::ir::visit::children(expr) {
            named(child, width, sp, found);
        }
    }
    let mut slots = FxHashSet::default();
    let mut others = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if vlk_ir::ir::visit::statement_writes_register(stmt, sp) {
            return;
        }
        if let Some(slot) = saved(stmt) {
            slots.insert(slot);
        } else if let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
        {
            named(addr, *width, sp, &mut others);
            named(value, 1, sp, &mut others);
        } else {
            for operand in stmt.operands() {
                named(operand, 1, sp, &mut others);
            }
        }
    }
    slots.retain(|slot| {
        others.iter().all(|(other, width)| {
            other + i64::from(*width) <= *slot || slot + i64::from(word) <= *other
        })
    });
    if slots.is_empty() {
        return;
    }
    for block in &mut ir.code.blocks {
        block
            .stmts
            .retain(|stmt| saved(stmt).is_none_or(|slot| !slots.contains(&slot)));
    }
    // No local reaches into them.
    let mut slots: Vec<i64> = slots.into_iter().collect();
    slots.sort_unstable();
    for slot in slots {
        if !ir.frame.saved_slots.contains(&slot) {
            ir.frame.saved_slots.push(slot);
        }
    }
}
