use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::stack_pointer;

use super::{Address, Frame, VolatileSlots};
use crate::ir::cfg::Place;
use crate::ir::visit::{children, low_word, statement_writes_register};
use crate::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};

pub fn frame_address(sp: RegisterIndex, offset: i64) -> Expr {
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
        StmtKind::Call(call) if call.pushed_args != 0 => true,
        _ => statement_writes_register(stmt, sp),
    };
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(moves)
    {
        return ir
            .code
            .blocks
            .iter()
            .map(|block| vec![Some(0); block.stmts.len() + 1])
            .collect();
    }
    let frame = Frame::of(ir);
    ir.code
        .blocks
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

/// Whether a return leaves the stack pointer elsewhere than where it was on entry. On an
/// architecture whose calls push the return address, it is at that address at each.
pub fn returns_moved(ir: &FunctionIr) -> bool {
    vlk_arch::arch::link_register(ir.isa).is_some()
        && displacements(ir)
            .iter()
            .zip(&ir.code.blocks)
            .flat_map(|(moved, block)| block.stmts.iter().zip(moved))
            .any(|(stmt, moved)| {
                matches!(stmt.kind, StmtKind::Ret { .. }) && moved.is_some_and(|moved| moved != 0)
            })
}

/// Whether two places of the frame, each an offset and a width in bytes, share no byte.
pub fn apart((one, bytes): (i64, u8), (other, other_bytes): (i64, u8)) -> bool {
    Address::stack(one).apart(bytes, Address::stack(other), other_bytes)
}

/// The entry-frame offset of an address that is exactly `sp + k`, given the
/// frame displacement at that point.
pub fn frame_slot(expr: &Expr, frame: i64, sp: RegisterIndex) -> Option<i64> {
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

/// Which reads of memory may be volatile: those outside the frame, and those of a slot the
/// debug information declares so.
pub struct MayBeVolatile {
    /// The register the addresses in the frame are counted from.
    pub sp: RegisterIndex,
    slots: VolatileSlots,
    /// Whether `sp` is where it was on entry throughout.
    settled: bool,
}

impl MayBeVolatile {
    pub fn of(ir: &FunctionIr) -> Self {
        let sp = stack_pointer(ir.isa);
        let slots = VolatileSlots::of(ir);
        let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
        let settled = slots.is_empty() || !stmts.any(|stmt| statement_writes_register(stmt, sp));
        Self { sp, slots, settled }
    }

    pub fn reads(&self, expr: &Expr) -> bool {
        matches!(expr, Expr::Load { addr, width, .. } if self.holds(addr, *width))
            || children(expr).into_iter().any(|child| self.reads(child))
    }

    /// Whether an access to the `width` bytes at `addr` may be volatile.
    pub fn holds(&self, addr: &Expr, width: u8) -> bool {
        if self.slots.is_empty() {
            return !uses_stack(addr, self.sp);
        }
        let addr = low_word(addr);
        !self.settled
            || frame_slot(addr, 0, self.sp)
                .is_none_or(|offset| self.slots.accessed(Address::stack(offset), width))
    }
}

/// Whether `expr` loads through an address that does not use the stack pointer `sp`.
pub fn reads_outside_frame(expr: &Expr, sp: RegisterIndex) -> bool {
    matches!(expr, Expr::Load { addr, .. } if !uses_stack(addr, sp))
        || children(expr)
            .into_iter()
            .any(|child| reads_outside_frame(child, sp))
}

fn uses_stack(addr: &Expr, sp: RegisterIndex) -> bool {
    match addr {
        Expr::Reg { index, .. } => *index == sp,
        Expr::Load { .. } => false,
        _ => children(addr)
            .into_iter()
            .any(|child| uses_stack(child, sp)),
    }
}
