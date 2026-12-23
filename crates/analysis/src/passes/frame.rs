use vlk_ir::ir::frame::{Address, VolatileSlots};
use vlk_ir::ir::visit::{children, statement_writes_register};
use vlk_ir::ir::{Expr, FunctionIr};

mod saves;
mod stores;

pub use saves::elide_callee_saves;
pub use stores::drop_dead_frame_stores;

/// Which reads of memory may be volatile: those outside the frame, and those of a slot the
/// debug information declares so.
pub struct MayBeVolatile {
    /// The register the addresses in the frame are counted from.
    pub sp: u16,
    slots: VolatileSlots,
    /// Whether `sp` is where it was on entry throughout.
    settled: bool,
}

impl MayBeVolatile {
    pub fn of(ir: &FunctionIr) -> Self {
        let sp = vlk_arch::arch::stack_pointer(ir.isa);
        let slots = VolatileSlots::of(ir);
        let mut stmts = ir.blocks.iter().flat_map(|block| &block.stmts);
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
        let addr = vlk_ir::ir::visit::low_word(addr);
        !self.settled
            || super::frame_slots::frame_slot(addr, 0, self.sp)
                .is_none_or(|offset| self.slots.accessed(Address::stack(offset), width))
    }
}

/// Whether `expr` loads through an address that does not use the stack pointer `sp`.
pub(crate) fn reads_outside_frame(expr: &Expr, sp: u16) -> bool {
    matches!(expr, Expr::Load { addr, .. } if !uses_stack(addr, sp))
        || children(expr)
            .into_iter()
            .any(|child| reads_outside_frame(child, sp))
}

fn uses_stack(addr: &Expr, sp: u16) -> bool {
    match addr {
        Expr::Reg { index, .. } => *index == sp,
        Expr::Load { .. } => false,
        _ => children(addr)
            .into_iter()
            .any(|child| uses_stack(child, sp)),
    }
}

#[cfg(test)]
mod tests;
