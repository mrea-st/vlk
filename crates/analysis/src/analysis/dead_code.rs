use crate::ssa::ranges::{MAX_GUARD_DEPTH, Ranges};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind, cfg::Cfg};
use vlk_loader::loader::Image;

pub(super) fn drop_unreached(
    blocks: &mut Vec<vlk_ir::ir::Block>,
    landing_pads: &vlk_ir::ir::cfg::LandingPads,
) {
    let cfg = Cfg::new(blocks, landing_pads);
    let Some(seen) = cfg.reached_within() else {
        return;
    };
    let mut position = 0;
    blocks.retain(|_| {
        position += 1;
        seen[position - 1]
    });
}

/// A landing pad no path reached to begin with stays.
pub(super) fn drop_folded_away(ir: &mut FunctionIr, before: &Cfg) {
    let now = Cfg::of(ir);
    if now.reached_within().is_some() {
        ir.blocks
            .retain(|block| now.reaches(block.start) || !before.reaches(block.start));
    }
}

/// Removes assignments nothing reads whose loads only read memory the program does not
/// write or the function's own frame; other loads may touch a device.
pub(super) fn drop_dead_constant_reads(ir: &mut FunctionIr, image: &Image) {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let fixed = |address: u64| {
        image
            .section_at(address)
            .is_some_and(vlk_loader::loader::Section::fixed)
    };
    drop_dead(ir, &mut |_, value| {
        loads(value).all(|(addr, _)| in_frame(addr, sp) || based_at(addr).is_some_and(fixed))
    });
    let mut unknown = Vec::new();
    drop_dead(ir, &mut |at, value| {
        if loads(value).next().is_some() {
            unknown.push(at);
        }
        false
    });
    if unknown.is_empty() {
        return;
    }
    // Where an address is computed in steps, what each may be tells what it reads.
    let Some(ssa) = crate::ssa::build(ir) else {
        return;
    };
    let ranges = Ranges::solve(&ssa);
    unknown.retain(|(block, position)| {
        let (
            Stmt {
                kind: StmtKind::Assign { value, .. },
                ..
            },
            Stmt {
                kind: StmtKind::Assign { value: named, .. },
                ..
            },
        ) = (
            &ir.blocks[*block].stmts[*position],
            &ssa.ir.blocks[*block].stmts[*position],
        )
        else {
            return false;
        };
        loads(value)
            .zip(loads(named))
            .all(|((addr, _), (named, width))| {
                in_frame(addr, sp)
                    || ranges
                        .eval(named, *block, MAX_GUARD_DEPTH)
                        .is_some_and(|fact| {
                            image.section_at(fact.lo).is_some_and(|section| {
                                section.fixed()
                                    && fact.hi - section.vaddr
                                        <= section.size.saturating_sub(u64::from(width))
                            })
                        })
            })
    });
    drop_dead(ir, &mut |at, _| unknown.contains(&at));
}

/// Removes the assignments nothing reads that `may_go` allows, by block and position.
fn drop_dead(ir: &mut FunctionIr, may_go: &mut dyn FnMut((usize, usize), &Expr) -> bool) {
    let live_out = vlk_ir::ir::cfg::live_out(ir);
    for (index, mut live) in live_out.into_iter().enumerate() {
        let mut keep = vec![true; ir.blocks[index].stmts.len()];
        for (position, stmt) in ir.blocks[index].stmts.iter().enumerate().rev() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && !live.contains(&dest.index)
                && may_go((index, position), value)
            {
                keep[position] = false;
                continue;
            }
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            for written in &writes {
                live.remove(written);
            }
            live.extend(reads);
        }
        let mut keep = keep.into_iter();
        ir.blocks[index]
            .stmts
            .retain(|_| keep.next().unwrap_or(true));
    }
}

/// The address and width of each load in `expr`.
fn loads(expr: &Expr) -> impl Iterator<Item = (&Expr, u8)> {
    let mut pending = vec![expr];
    std::iter::from_fn(move || {
        while let Some(expr) = pending.pop() {
            pending.extend(vlk_ir::ir::visit::children(expr));
            if let Expr::Load { addr, width, .. } = expr {
                return Some((addr.as_ref(), *width));
            }
        }
        None
    })
}

fn in_frame(addr: &Expr, sp: u16) -> bool {
    let addr = match addr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if **rhs == Expr::Const(0xffff_ffff) => lhs,
        addr => addr,
    };
    crate::passes::frame_slots::checked_frame_slot(addr, 0, sp)
        .is_some_and(|slot| slot.abs() < 0x1_0000)
}

/// The constant that a sum of a constant and indexes counts from.
fn based_at(addr: &Expr) -> Option<u64> {
    match addr {
        Expr::Const(address) => Some(*address),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (based_at(lhs), based_at(rhs)) {
            (Some(one), Some(other)) => Some(one.wrapping_add(other)),
            (one, other) => one.or(other),
        },
        // A 32-bit target cuts the sum to an address.
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if **rhs == Expr::Const(0xffff_ffff) => Some(based_at(lhs)? & 0xffff_ffff),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
