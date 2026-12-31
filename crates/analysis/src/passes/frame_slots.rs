mod pointed;

use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::stack_pointer;
use vlk_ir::ir::cfg::Place;
use vlk_ir::ir::frame::{Frame, State, frame_address, frame_slot};
use vlk_ir::ir::memory::NARROW_FRAME;
use vlk_ir::ir::visit::{children_mut, statement_reads_register, statement_writes_register};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind, VARIABLE_BASE};

use crate::passes::{copies, dce, frame, simplify};

/// Names each place in the frame as the stack pointer plus a constant, whatever register
/// or slot held its address, where the stack pointer stays a known distance from its value
/// on entry.
pub fn name_addresses(ir: &mut FunctionIr) {
    crate::observer::checked("passes::frame_slots::name_addresses", ir, |ir| {
        let frame = Frame::of(ir);
        if let Some(kept) = kept_addresses(ir, &frame) {
            note_pointed_ranges(ir, &frame, kept);
            rename(ir, &frame, false);
        }
    });
}

/// Names each place in the frame from the stack pointer's value on entry and drops what
/// moves the stack pointer, so that a slot has one address everywhere. A return that leaves
/// it elsewhere keeps one move, right before it.
pub fn settle(ir: &mut FunctionIr) {
    crate::observer::checked("passes::frame_slots::settle", ir, settle_unchecked)
}

fn settle_unchecked(ir: &mut FunctionIr) {
    let frame = Frame::of(ir);
    let Some(kept) = kept_addresses(ir, &frame) else {
        return;
    };
    note_pointed_ranges(ir, &frame, kept);
    rename(ir, &frame, true);
    simplify::simplify(ir);
    // Before the restores, whose registers nothing here reads, go as dead.
    frame::elide_callee_saves(ir);
    dce::dce(ir);
    frame::drop_dead_frame_stores(ir);
    // Code that has a slot's address may read or write it unseen.
    if !vlk_ir::ir::memory::frame_addresses_escape(&ir.code.blocks, stack_pointer(ir.isa)) {
        copies::inline_local_copies(ir);
    }
    simplify::simplify(ir);
}

/// Whether the stack pointer is a known distance from its value on entry wherever a
/// statement reads it, and wherever one sets it.
pub(crate) fn followed(ir: &FunctionIr, frame: &Frame) -> bool {
    kept_addresses(ir, frame).is_some()
}

/// Whether a variable or a slot is ever given an address below where the stack pointer was
/// on entry; none where the stack pointer is not [`followed`].
fn kept_addresses(ir: &FunctionIr, frame: &Frame) -> Option<bool> {
    let sp = stack_pointer(ir.isa);
    let names =
        |stmt: &Stmt| statement_reads_register(stmt, sp) || statement_writes_register(stmt, sp);
    // Code no path reaches, such as padding, may stay as it is.
    let reached = (0..ir.code.blocks.len()).all(|block| {
        frame.entry(block).is_some() || !ir.code.blocks[block].stmts.iter().any(names)
    });
    let mut known = true;
    let mut kept = false;
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        // A callee is entered with the stack pointer.
        let read = statement_reads_register(stmt, sp) || matches!(&stmt.kind, StmtKind::Call(_));
        known &= !read || state.displacement().is_some();
        known &= match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == sp => {
                state.stack(value).is_some()
            }
            _ => !statement_writes_register(stmt, sp),
        };
        kept |= match &stmt.kind {
            StmtKind::Assign { dest, value } if dest.index >= VARIABLE_BASE => Some(value),
            StmtKind::Store { value, .. } => Some(value),
            _ => None,
        }
        .and_then(|value| state.stack(value))
        .is_some_and(|address| address < 0);
    });
    (reached && known).then_some(kept)
}

/// Adds the ranges of the frame reached through pointers to those the function is known to
/// have. There is none where no address is `kept` in a variable or a slot.
fn note_pointed_ranges(ir: &mut FunctionIr, frame: &Frame, kept: bool) {
    // The end of a register save area names the area, not what lies past it.
    if ir.declaration.variadic {
        return;
    }
    if kept {
        ir.frame.pointed_ranges.extend(pointed::ranges(ir, frame));
    }
    ir.frame.pointed_ranges.sort_unstable();
    ir.frame.pointed_ranges.dedup();
}

/// Rewrites each value that is an address in the frame as the stack pointer plus a
/// constant: from where the stack pointer is, or from where it was on entry when `settled`.
fn rename(ir: &mut FunctionIr, frame: &Frame, settled: bool) {
    let sp = stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let returns = |stmt: &Stmt| matches!(stmt.kind, StmtKind::Ret { .. });
    for block in 0..ir.code.blocks.len() {
        let Some(mut state) = frame.entry(block).cloned() else {
            continue;
        };
        for position in 0..ir.code.blocks[block].stmts.len() {
            let stmt = &ir.code.blocks[block].stmts[position];
            let mut named = stmt.clone();
            let displacement = state.displacement();
            let settled = settled && !(ir.frame.returns_moved && returns(stmt));
            if let Some(from) = if settled { Some(0) } else { displacement } {
                Naming {
                    state: &state,
                    sp,
                    from,
                    settled,
                    narrow,
                }
                .statement(&mut named);
            }
            if settled
                && let Some(moved) = displacement
                && let Some(Call {
                    pushed_args,
                    stack_depth,
                    ..
                }) = named.call_mut()
            {
                // The stack pointer no longer moves for the arguments or the frame; the
                // call keeps how far below the entry it was made.
                *pushed_args = 0;
                *stack_depth = stack_depth.wrapping_add_signed(moved.wrapping_neg());
            }
            state.step(Place { block, position }, stmt);
            if named != *stmt {
                ir.code.blocks[block].stmts[position] = named;
            }
            if settled && let Some(moved) = state.displacement() {
                ir.frame.bottom = ir.frame.bottom.min(moved);
            }
        }
        let moves =
            |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp);
        if settled && ir.code.blocks[block].stmts.iter().any(moves) {
            ir.code.blocks[block].stmts.retain(|stmt| !moves(stmt));
        }
        if settled
            && ir.frame.returns_moved
            && let Some(moved) = state.displacement().filter(|moved| *moved != 0)
            && let Some(end) = ir.code.blocks[block].stmts.iter().position(returns)
        {
            let mut place = frame_address(sp, moved);
            if narrow {
                place = Expr::bin(BinOp::And, place, Expr::number(0xffff_ffff));
            }
            let left = Stmt::assign(RegRef::new(sp, 64), place);
            ir.code.blocks[block].stmts.insert(end, left);
        }
    }
}

/// What the addresses in the frame are named with at a statement.
struct Naming<'a> {
    state: &'a State,
    sp: RegisterIndex,
    /// Where `sp` is.
    from: i64,
    settled: bool,
    /// Whether addresses are 32 bits wide.
    narrow: bool,
}

impl Naming<'_> {
    /// Names the addresses in the frame that `expr` holds. Where only its `low` 32 bits are
    /// used, what an address of that width has above them does not matter.
    fn name(&self, expr: &mut Expr, low: bool) {
        if !self.settled && frame_slot(expr, 0, self.sp).is_some() {
            return;
        }
        let value = self.state.value(expr);
        if let Some(offset) = value.stack().and_then(|at| at.checked_sub(self.from))
            && (low || !self.narrow || address_only(expr))
        {
            *expr = frame_address(self.sp, offset);
            return;
        }
        // The distance between two places in the frame.
        if let Expr::Bin {
            op: BinOp::Sub,
            lhs,
            ..
        } = expr
            && let Some(distance) = value.number()
            && self.state.value(lhs).in_frame().is_some()
        {
            *expr = Expr::number(distance);
            return;
        }
        let address = matches!(expr, Expr::Load { .. });
        for child in children_mut(expr) {
            self.name(child, address);
        }
    }

    fn statement(&self, stmt: &mut Stmt) {
        match &mut stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                self.name(addr, true);
                self.name(value, *width <= 4);
            }
            StmtKind::Assign { dest, value, .. } => self.name(value, dest.width <= 32),
            _ => {
                for operand in stmt.operands_mut() {
                    self.name(operand, false);
                }
            }
        }
    }
}

/// Whether `expr`, an address 32 bits wide, has nothing above them.
fn address_only(expr: &Expr) -> bool {
    match expr {
        Expr::Reg { .. } | Expr::Load { signed: false, .. } => true,
        Expr::Bin {
            op: BinOp::And,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask, _) if *mask <= 0xffff_ffff) => true,
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Const(by, _) if (*by as i64).unsigned_abs() < NARROW_FRAME.unsigned_abs())
                && address_only(lhs)
        }
        _ => false,
    }
}

#[cfg(test)]
mod addresses_tests;
#[cfg(test)]
mod tests;
