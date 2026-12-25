mod pointed;

use vlk_arch::arch::stack_pointer;
use vlk_ir::ir::cfg::Place;
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::memory::NARROW_FRAME;
use vlk_ir::ir::visit::{children_mut, statement_reads_register, statement_writes_register};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};

use crate::passes::{copies, dce, frame, simplify};

/// Names each place in the frame as the stack pointer plus a constant, whatever register
/// or slot held its address, where the stack pointer stays a known distance from its value
/// on entry.
pub fn name_addresses(ir: &mut FunctionIr) {
    crate::passes::checked("passes::frame_slots::name_addresses", ir, |ir| {
        let frame = Frame::of(ir);
        if followed(ir, &frame) {
            rename(ir, &frame, false);
        }
    });
}

/// Names each place in the frame from the stack pointer's value on entry and drops what
/// moves the stack pointer, so that a slot has one address everywhere.
pub fn settle(ir: &mut FunctionIr) {
    crate::passes::checked("passes::frame_slots::settle", ir, settle_unchecked)
}

fn settle_unchecked(ir: &mut FunctionIr) {
    let frame = Frame::of(ir);
    if !followed(ir, &frame) {
        return;
    }
    rename(ir, &frame, true);
    simplify::simplify(ir);
    // Before the restores, whose registers nothing here reads, go as dead.
    frame::elide_callee_saves(ir);
    dce::dce(ir);
    frame::drop_dead_frame_stores(ir);
    // Code that has a slot's address may read or write it unseen.
    if !vlk_ir::ir::memory::frame_addresses_escape(&ir.blocks, stack_pointer(ir.isa)) {
        copies::inline_local_copies(ir);
    }
    simplify::simplify(ir);
}

/// Whether the stack pointer is a known distance from its value on entry wherever a
/// statement reads it, and wherever one sets it.
pub(crate) fn followed(ir: &FunctionIr, frame: &Frame) -> bool {
    let sp = stack_pointer(ir.isa);
    let names =
        |stmt: &Stmt| statement_reads_register(stmt, sp) || statement_writes_register(stmt, sp);
    // Code no path reaches, such as padding, may stay as it is.
    let reached = (0..ir.blocks.len())
        .all(|block| frame.entry(block).is_some() || !ir.blocks[block].stmts.iter().any(names));
    let mut known = true;
    frame.visit(&ir.blocks, |state, _, stmt| {
        // A callee is entered with the stack pointer.
        let read = statement_reads_register(stmt, sp) || matches!(&stmt.kind, StmtKind::Call(_));
        known &= !read || state.displacement().is_some();
        known &= match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == sp => {
                state.stack(value).is_some()
            }
            _ => !statement_writes_register(stmt, sp),
        };
    });
    reached && known
}

/// Rewrites each value that is an address in the frame as the stack pointer plus a
/// constant: from where the stack pointer is, or from where it was on entry when `settled`.
fn rename(ir: &mut FunctionIr, frame: &Frame, settled: bool) {
    // The end of a register save area names the area, not what lies past it.
    if !ir.variadic {
        ir.pointed_ranges.extend(pointed::ranges(ir, frame));
        ir.pointed_ranges.sort_unstable();
        ir.pointed_ranges.dedup();
    }
    let sp = stack_pointer(ir.isa);
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    for (block, body) in ir.blocks.iter_mut().enumerate() {
        let Some(mut state) = frame.entry(block).cloned() else {
            continue;
        };
        for (position, stmt) in body.stmts.iter_mut().enumerate() {
            let original = stmt.clone();
            let displacement = state.displacement();
            if let Some(from) = if settled { Some(0) } else { displacement } {
                Naming {
                    state: &state,
                    sp,
                    from,
                    settled,
                    narrow,
                }
                .statement(stmt);
            }
            if settled
                && let Some(moved) = displacement
                && let StmtKind::Call(Call {
                    pushed_args,
                    stack_depth,
                    ..
                }) = &mut stmt.kind
            {
                // The stack pointer no longer moves for the arguments or the frame; the
                // call keeps how far below the entry it was made.
                *pushed_args = 0;
                *stack_depth = stack_depth.wrapping_add_signed(moved.wrapping_neg());
            }
            state.step(Place { block, position }, &original);
            if settled && let Some(moved) = state.displacement() {
                ir.frame_bottom = ir.frame_bottom.min(moved);
            }
        }
        if settled {
            body.stmts.retain(
                |stmt| !matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp),
            );
        }
    }
}

/// What the addresses in the frame are named with at a statement.
struct Naming<'a> {
    state: &'a State,
    sp: u16,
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

pub fn frame_address(sp: u16, offset: i64) -> Expr {
    if offset == 0 {
        Expr::reg(sp, 64)
    } else {
        Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64))
    }
}

/// How far the stack pointer is from its value on entry before each statement of a block
/// and after its last; `None` where no path leads or where that is not known.
pub type Displacements = Vec<Vec<Option<i64>>>;

pub fn displacements(ir: &FunctionIr) -> Displacements {
    let sp = stack_pointer(ir.isa);
    let moves = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Unsupported { .. } => true,
        StmtKind::Call(Call { pushed_args, .. }) if *pushed_args != 0 => true,
        _ => statement_writes_register(stmt, sp),
    };
    if !ir.blocks.iter().flat_map(|block| &block.stmts).any(moves) {
        return ir
            .blocks
            .iter()
            .map(|block| vec![Some(0); block.stmts.len() + 1])
            .collect();
    }
    let frame = Frame::of(ir);
    ir.blocks
        .iter()
        .enumerate()
        .map(|(block, body)| {
            let Some(mut state) = frame.entry(block).cloned() else {
                return vec![None; body.stmts.len() + 1];
            };
            let mut found = vec![state.displacement()];
            for (position, stmt) in body.stmts.iter().enumerate() {
                state.step(Place { block, position }, stmt);
                found.push(state.displacement());
            }
            found
        })
        .collect()
}

/// Whether two places of the frame, each an offset and a width in bytes, share no byte.
pub(crate) fn apart((one, bytes): (i64, u8), (other, other_bytes): (i64, u8)) -> bool {
    use vlk_ir::ir::frame::Address;
    Address::stack(one).apart(bytes, Address::stack(other), other_bytes)
}

/// The entry-frame offset of an address that is exactly `sp + k`, given the
/// frame displacement at that point.
pub fn frame_slot(expr: &Expr, frame: i64, sp: u16) -> Option<i64> {
    match expr {
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } if sp == vlk_arch::arch::aarch64::SP => {
            let (base, mask) = match (lhs.as_ref(), rhs.as_ref()) {
                (base, Expr::Const(mask, _)) | (Expr::Const(mask, _), base) if *mask < 16 => {
                    (base, *mask)
                }
                _ => return None,
            };
            // AAPCS64 aligns the entry stack pointer to sixteen bytes.
            frame_slot(base, frame, sp).map(|offset| offset | mask as i64)
        }
        Expr::Reg { index, width: 64 } if *index == sp => Some(frame),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (base, Expr::Const(delta, _)) | (Expr::Const(delta, _), base) => {
                frame_slot(base, frame, sp).and_then(|offset| offset.checked_add(*delta as i64))
            }
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(delta, _) => {
                frame_slot(lhs, frame, sp).and_then(|offset| offset.checked_sub(*delta as i64))
            }
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod addresses_tests;
#[cfg(test)]
mod tests;
