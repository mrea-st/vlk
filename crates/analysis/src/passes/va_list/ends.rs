//! Where the lists of a function end.

use rustc_hash::FxHashSet;

use vlk_ir::ir::cfg::{Cfg, UnusedStarts};
use vlk_ir::ir::va_list::{Layout, open, open_at_returns, started, step};
use vlk_ir::ir::{Block, Expr, FunctionIr, MachineInstruction, Stmt, StmtKind};

/// Puts `va_end` for a list before it starts again, on each way that leads from where it
/// is open to where it need not be, and before each return that not all lists reach open.
pub(super) fn insert(ir: &mut FunctionIr, layout: Layout) {
    let end = |lists: Vec<Expr>| {
        lists.into_iter().map(move |list| {
            Stmt::machine(MachineInstruction::VaEnd(layout), vec![list], Vec::new())
        })
    };
    let cfg = Cfg::of(ir);
    let entries = open(ir, &cfg);
    let mut fresh = UnusedStarts::of(ir);
    let mut between: Vec<(usize, Block)> = Vec::new();
    for (block, entry) in entries.iter().enumerate() {
        let Some(mut open) = entry.clone() else {
            continue;
        };
        let mut stmts = Vec::new();
        for stmt in std::mem::take(&mut ir.code.blocks[block].stmts) {
            if let Some(list) = started(&stmt).filter(|list| open.contains(*list)) {
                stmts.extend(end(vec![list.clone()]));
            }
            step(&mut open, &stmt);
            stmts.push(stmt);
        }
        let successors = cfg.branches(block);
        for &next in successors {
            let Some(entered) = &entries[next] else {
                continue;
            };
            let left = apart(&open, entered);
            if left.is_empty() {
                continue;
            }
            let branch = stmts
                .last()
                .is_some_and(|last| last.targets().next().is_some());
            if successors.len() == 1 {
                let at = stmts.len() - usize::from(branch);
                stmts.splice(at..at, end(left));
                continue;
            }
            // Only this way ends them.
            let start = fresh.take();
            let mut way: Vec<Stmt> = end(left).collect();
            let target = ir.code.blocks[next].start;
            if let Some(last) = stmts.last_mut()
                && last.targets().any(|to| *to == target)
            {
                for to in last.targets_mut().filter(|to| **to == target) {
                    *to = start;
                }
                way.push(Stmt::branch(target));
                between.push((ir.code.blocks.len(), Block { start, stmts: way }));
            } else {
                between.push((block + 1, Block { start, stmts: way }));
            }
        }
        ir.code.blocks[block].stmts = stmts;
    }
    between.sort_by_key(|(at, _)| *at);
    for (at, block) in between.into_iter().rev() {
        ir.code.blocks.insert(at, block);
    }
    let everywhere = open_at_returns(ir);
    let entries = open(ir, &Cfg::of(ir));
    for (block, entry) in ir.code.blocks.iter_mut().zip(entries) {
        let Some(mut open) = entry else { continue };
        for stmt in &block.stmts {
            step(&mut open, stmt);
        }
        if matches!(
            block.stmts.last(),
            Some(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            })
        ) {
            let at = block.stmts.len() - 1;
            block.stmts.splice(at..at, end(apart(&open, &everywhere)));
        }
    }
}

/// The lists of `open` that are not in `other`, in the order of their addresses.
fn apart(open: &FxHashSet<Expr>, other: &FxHashSet<Expr>) -> Vec<Expr> {
    let mut lists: Vec<Expr> = open.difference(other).cloned().collect();
    lists.sort_unstable_by_key(|list| vlk_ir::ir::memory::split_offset(list).1);
    lists
}

#[cfg(test)]
mod tests;
