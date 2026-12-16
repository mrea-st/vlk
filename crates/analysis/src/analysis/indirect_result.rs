use rustc_hash::FxHashSet;

use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_program::program::Program;

use super::summary;

/// A function returning a structure too large for registers writes it
/// through a pointer its caller passes first and returns that pointer: the
/// first parameter is the result, no parameter of the source.
pub(super) fn name_indirect_result(ir: &mut FunctionIr) {
    use vlk_ir::ir::Expr;
    use vlk_types::types::Convention;
    if ir.declared_signature.is_some() {
        return;
    }
    if !matches!(ir.convention, Convention::SysV | Convention::Win64) {
        return;
    }
    let first = ir.convention.arguments()[0];
    let Some(param) = ir.params.iter().position(|param| param.index == first) else {
        return;
    };
    let based = |addr: &Expr| match addr {
        Expr::Reg { index, .. } => *index == first,
        Expr::Bin { lhs, rhs, .. } => {
            matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == first)
                && matches!(rhs.as_ref(), Expr::Const(_))
        }
        _ => false,
    };
    let stmts = || ir.blocks.iter().flat_map(|block| &block.stmts);
    let returns_it = stmts()
        .filter_map(|stmt| match stmt {
            Stmt::Ret { value, .. } => Some(value),
            _ => None,
        })
        .all(|value| matches!(value, Expr::Reg { index, width: 64 } if *index == first));
    let writes_through =
        stmts().any(|stmt| matches!(stmt, Stmt::Store { addr, .. } if based(addr)));
    let returns = stmts().any(|stmt| matches!(stmt, Stmt::Ret { .. }));
    if returns && returns_it && writes_through {
        ir.params[param].name = "result".to_owned();
    }
}

/// Drops values `AArch64` code leaves in x8 that no path reads: a call reads x8 only
/// when its callee may return through memory.
pub(super) fn drop_unread_indirect_result(ir: &mut FunctionIr, program: &Program) {
    const INDIRECT: u16 = 8;
    if ir.isa != vlk_base::target::Isa::AArch64 {
        return;
    }
    let reads = |expr: &vlk_ir::ir::Expr| {
        let mut read = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(expr, &mut read);
        read.contains(&INDIRECT)
    };
    let before = |stmt: &Stmt, after: bool| match stmt {
        _ if stmt.operands().into_iter().any(reads) => true,
        Stmt::Call {
            target: Some(target),
            args: Some(_),
            ..
        } if !summary::summary(program, *target).indirect_result => {
            after && !stmt.call_clobbers().contains(&INDIRECT)
        }
        _ => {
            let (writes, read) = vlk_ir::ir::visit::statement_registers(stmt);
            read.contains(&INDIRECT) || (after && !writes.contains(&INDIRECT))
        }
    };
    let successors = vlk_ir::ir::cfg::all_successors(ir);
    let out = |index: usize, leaving: bool| leaving || vlk_ir::ir::cfg::opaque(&ir.blocks[index]);
    let live = vlk_ir::ir::cfg::backward(
        &successors,
        &false,
        |leaving, entry| *leaving |= *entry,
        |index, leaving| {
            ir.blocks[index]
                .stmts
                .iter()
                .rev()
                .fold(out(index, *leaving), |after, stmt| before(stmt, after))
        },
    );
    let outs: Vec<bool> = (0..ir.blocks.len())
        .map(|index| out(index, successors[index].iter().any(|next| live[*next])))
        .collect();
    for (block, mut after) in ir.blocks.iter_mut().zip(outs) {
        let mut dead = Vec::new();
        for (position, stmt) in block.stmts.iter().enumerate().rev() {
            if matches!(stmt, Stmt::Assign { dest, .. } if dest.index == INDIRECT) && !after {
                dead.push(position);
            }
            after = before(stmt, after);
        }
        for position in dead {
            block.stmts.remove(position);
        }
    }
}
