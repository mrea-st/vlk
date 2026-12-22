use rustc_hash::FxHashSet;

use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_loader::loader::Image;

pub(super) fn drop_unreached(
    blocks: &mut Vec<vlk_ir::ir::Block>,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) {
    use vlk_ir::ir::Stmt;
    if blocks.iter().any(|block| {
        matches!(
            block.stmts.last(),
            Some(Stmt::BrIndirect { .. } | Stmt::Br { target: None, .. })
        )
    }) {
        return;
    }
    let Some(seen) = vlk_ir::ir::cfg::reachable(blocks, landing_pads) else {
        return;
    };
    let mut position = 0;
    blocks.retain(|_| {
        position += 1;
        seen[position - 1]
    });
}

/// A landing pad no path reached to begin with stays.
pub(super) fn drop_folded_away(ir: &mut FunctionIr, reached: &FxHashSet<u64>) {
    if ir
        .blocks
        .iter()
        .any(|block| matches!(block.stmts.last(), Some(Stmt::BrIndirect { .. })))
    {
        return;
    }
    let now = vlk_ir::ir::cfg::reached(ir);
    ir.blocks
        .retain(|block| now.contains(&block.start) || !reached.contains(&block.start));
}

/// Only loads from code or constant data go; other loads may touch a device.
pub(super) fn drop_dead_constant_reads(ir: &mut FunctionIr, image: &Image) {
    use vlk_ir::ir::Expr;
    let constant = |address: u64| {
        image.section_at(address).is_some_and(|section| {
            section.executable
                || section.read_only
                || section.name.contains("rodata")
                || section.name.contains("rel.ro")
                || section.name.contains("__const")
        })
    };
    // Every load reads at a constant base inside such memory, plus offsets,
    // or in the function's own frame, as an index spilled there.
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    fn constant_loads(expr: &Expr, constant: &dyn Fn(u64) -> bool, sp: u16) -> bool {
        match expr {
            Expr::Load { addr, .. } => {
                let mut base: Option<u64> = None;
                let mut wrap = u64::MAX;
                let mut frame = false;
                let mut indexed = false;
                let mut terms = vec![addr.as_ref()];
                while let Some(term) = terms.pop() {
                    match term {
                        Expr::Bin {
                            op: vlk_ir::ir::BinOp::Add,
                            lhs,
                            rhs,
                        } => terms.extend([lhs.as_ref(), rhs.as_ref()]),
                        // A 32-bit target cuts the sum to an address.
                        Expr::Bin {
                            op: vlk_ir::ir::BinOp::And,
                            lhs,
                            rhs,
                        } if **rhs == Expr::Const(0xffff_ffff) => {
                            wrap = 0xffff_ffff;
                            terms.push(lhs);
                        }
                        Expr::Const(value) => {
                            base = Some(base.unwrap_or(0).wrapping_add(*value));
                        }
                        Expr::Reg { index, .. } if *index == sp => frame = true,
                        other if !constant_loads(other, constant, sp) => return false,
                        _ => indexed = true,
                    }
                }
                match (frame, base) {
                    (true, offset) => {
                        !indexed && offset.is_none_or(|offset| (offset as i64).abs() < 0x1_0000)
                    }
                    (false, base) => base.is_some_and(|base| constant(base & wrap)),
                }
            }
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .all(|child| constant_loads(child, constant, sp)),
        }
    }
    let live_out = vlk_ir::ir::cfg::live_out(ir);
    for (index, mut live) in live_out.into_iter().enumerate() {
        let mut keep = vec![true; ir.blocks[index].stmts.len()];
        for (position, stmt) in ir.blocks[index].stmts.iter().enumerate().rev() {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            if let Stmt::Assign { dest, value, .. } = stmt
                && !live.contains(&dest.index)
                && constant_loads(value, &constant, sp)
            {
                keep[position] = false;
                continue;
            }
            for written in &writes {
                live.remove(written);
            }
            live.extend(reads);
        }
        let mut position = 0;
        ir.blocks[index].stmts.retain(|_| {
            position += 1;
            keep[position - 1]
        });
    }
}

#[cfg(test)]
mod tests;
