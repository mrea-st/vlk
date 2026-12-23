use rustc_hash::FxHashSet;

use vlk_ir::ir::{Call, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;

/// Drops the stack protector's guard copy on entry and its check before each return,
/// with the blocks only that check reached.
pub(super) fn drop_stack_protector(ir: &mut FunctionIr, image: &Image) {
    use vlk_ir::ir::Expr;
    let fails = |block: &vlk_ir::ir::Block| {
        block.stmts.iter().any(|stmt| {
            matches!(&stmt.kind, StmtKind::Call(Call { target: Some(target), .. })
                if image.functions.get(target).and_then(|function| function.name.as_deref())
                    .is_some_and(|name| name.trim_start_matches('_') == "stack_chk_fail"))
        })
    };
    let failing: FxHashSet<u64> = ir
        .blocks
        .iter()
        .filter(|block| fails(block))
        .map(|block| block.start)
        .collect();
    if failing.is_empty() {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let in_frame = |expr: &Expr| match expr {
        Expr::Load { addr, .. } => {
            let mut read = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(addr, &mut read);
            read.contains(&sp)
        }
        _ => false,
    };
    let mut guarded: Vec<(Expr, Expr)> = Vec::new();
    for index in 0..ir.blocks.len() {
        let next = ir.blocks.get(index + 1).map(|block| block.start);
        let Some(Stmt {
            kind:
                StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        }) = ir.blocks[index].stmts.last()
        else {
            continue;
        };
        let (copy, guard) = match (in_frame(lhs), in_frame(rhs)) {
            (true, false) => (lhs.clone(), rhs.clone()),
            (false, true) => (rhs.clone(), lhs.clone()),
            _ => continue,
        };
        let continues = match cond {
            vlk_ir::ir::Cond::Ne if failing.contains(target) => next,
            vlk_ir::ir::Cond::Eq if next.is_some_and(|next| failing.contains(&next)) => {
                Some(*target)
            }
            _ => continue,
        };
        let Some(continues) = continues else {
            continue;
        };
        *ir.blocks[index].stmts.last_mut().expect("a branch") = Stmt::branch(continues);
        guarded.push((copy, guard));
    }
    if guarded.is_empty() {
        return;
    }
    for block in &mut ir.blocks {
        block.stmts.retain(|stmt| {
            !matches!(&stmt.kind, StmtKind::Store { addr, value, .. }
            if guarded.iter().any(|(copy, guard)| {
                matches!(copy, Expr::Load { addr: slot, .. } if slot.as_ref() == addr)
                    && guard == value
            }))
        });
    }
    loop {
        let reached: FxHashSet<usize> = vlk_ir::ir::cfg::Cfg::normal(&ir.blocks)
            .successors
            .into_iter()
            .flatten()
            .collect();
        let before = ir.blocks.len();
        let mut position = 0;
        ir.blocks.retain(|block| {
            position += 1;
            position == 1 || reached.contains(&(position - 1)) || !failing.contains(&block.start)
        });
        if ir.blocks.len() == before {
            break;
        }
    }
}
