//! The closure a call through one of Go's function values passes to its code.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::{Expr, FunctionIr, Stmt, StmtKind};

/// Gives each call that goes to the code a closure begins with the closure, which its
/// convention's register holds there. A call through an interface leaves in the register
/// whatever it held before.
pub(super) fn pass(ir: &mut FunctionIr, known: impl Fn(&Stmt) -> bool) {
    let mut calls = Vec::new();
    for (block, body) in ir.code.blocks.iter().enumerate() {
        for (position, stmt) in body.stmts.iter().enumerate() {
            if let StmtKind::Call(call) = &stmt.kind
                && call.through.is_some()
                && let Some(register) = call.convention.closure()
                && !known(stmt)
            {
                calls.push((block, position, register));
            }
        }
    }
    if calls.is_empty() {
        return;
    }
    for &(block, position, register) in &calls {
        if let StmtKind::Call(call) = &mut ir.code.blocks[block].stmts[position].kind {
            call.closure = Some(Expr::reg(register, 64));
        }
    }
    let ssa = crate::ssa::build(ir);
    let definitions: FxHashMap<RegisterIndex, &Expr> = ssa
        .iter()
        .flat_map(|ssa| &ssa.ir.code.blocks)
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Assign { dest, value } if dest.width == 64 => Some((dest.index, value)),
            _ => None,
        })
        .collect();
    for (block, position, _) in calls {
        let passed = ssa.as_ref().is_some_and(|ssa| {
            let StmtKind::Call(call) = &ssa.ir.code.blocks[block].stmts[position].kind else {
                return false;
            };
            let (Some(through), Some(closure)) = (&call.through, &call.closure) else {
                return false;
            };
            matches!(defined(through, &definitions), Expr::Load { addr, width: 8, .. }
                if place(addr, &definitions) == place(closure, &definitions))
        });
        if !passed && let StmtKind::Call(call) = &mut ir.code.blocks[block].stmts[position].kind {
            call.closure = None;
        }
    }
}

/// The value `expr` is a copy of: a register nothing copies to, or a constant.
fn origin<'a>(mut expr: &'a Expr, definitions: &FxHashMap<RegisterIndex, &'a Expr>) -> &'a Expr {
    while let Expr::Reg { index, width: 64 } = expr
        && let Some(value @ (Expr::Reg { .. } | Expr::Const(..))) = definitions.get(index)
    {
        expr = value;
    }
    expr
}

/// The value `expr` is some bytes past, and how many: a closure on the frame is addressed
/// from the stack pointer each time.
fn place<'a>(expr: &'a Expr, definitions: &FxHashMap<RegisterIndex, &'a Expr>) -> (&'a Expr, i64) {
    let (base, offset) = split_offset(defined(expr, definitions));
    (origin(base, definitions), offset)
}

/// What computes `expr`, where that is a register.
fn defined<'a>(expr: &'a Expr, definitions: &FxHashMap<RegisterIndex, &'a Expr>) -> &'a Expr {
    let expr = origin(expr, definitions);
    match expr {
        Expr::Reg { index, .. } => definitions.get(index).copied().unwrap_or(expr),
        _ => expr,
    }
}

#[cfg(test)]
mod tests {
    use super::pass;
    use vlk_base::target::Isa;
    use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};
    use vlk_types::types::Convention;

    #[test]
    fn only_a_call_of_the_code_its_closure_begins_with_passes_it() {
        for (isa, convention) in [
            (Isa::X86_64, Convention::GoAmd64),
            (Isa::AArch64, Convention::GoArm64),
        ] {
            let closure = convention.closure().unwrap();
            let reg = |index| Expr::reg(index, 64);
            let set = |index, value| Stmt::assign(RegRef::new(index, 64), value);
            let passed_from = |from: Expr, code: Expr| {
                let mut ir = FunctionIr::single_block(
                    isa,
                    vec![
                        set(closure, from),
                        set(1, code),
                        Call::through(reg(1), convention).into(),
                        Stmt::ret(reg(0)),
                    ],
                );
                ir.declaration.convention = convention;
                pass(&mut ir, |_| false);
                let StmtKind::Call(call) = &ir.code.blocks[0].stmts[2].kind else {
                    unreachable!();
                };
                call.closure.clone()
            };
            let passed = |code| passed_from(reg(3), code);
            let method = Expr::bin(BinOp::Add, reg(3), Expr::number(0x18));
            assert_eq!(passed(Expr::load(reg(closure), 8)), Some(reg(closure)));
            assert_eq!(passed(Expr::load(reg(3), 8)), Some(reg(closure)));
            assert_eq!(passed(Expr::load(method, 8)), None);
            assert_eq!(passed(reg(4)), None);
            let sp = vlk_arch::arch::stack_pointer(isa);
            let on_frame = |at| Expr::bin(BinOp::Add, reg(sp), Expr::number(at));
            let through = |at| passed_from(on_frame(0x48), Expr::load(on_frame(at), 8));
            assert_eq!(through(0x48), Some(reg(closure)));
            assert_eq!(through(0x50), None);
        }
    }
}
