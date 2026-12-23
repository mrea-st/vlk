use vlk_ir::ir::Expr;
use vlk_ir::ir::visit::children;

mod saves;
mod stores;

pub use saves::elide_callee_saves;
pub use stores::drop_dead_frame_stores;

/// True when the expression loads through an address that does not use the
/// stack pointer `sp`, which may be volatile; stack accesses are ordinary
/// locals.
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
