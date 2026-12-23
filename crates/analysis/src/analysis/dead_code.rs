use crate::ssa::ranges::{MAX_GUARD_DEPTH, Ranges};
use vlk_ir::ir::cfg::{Cfg, Liveness};
use vlk_ir::ir::visit::loads;
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};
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
/// write or what the function's own frame holds that is not volatile; other loads may
/// touch a device.
pub(super) fn drop_dead_constant_reads(ir: &mut FunctionIr, image: &Image) {
    let volatile = crate::passes::frame::MayBeVolatile::of(ir);
    let fixed = |address: u64| {
        image
            .section_at(address)
            .is_some_and(vlk_loader::loader::Section::fixed)
    };
    drop_dead(ir, &mut |_, value| {
        loads(value)
            .iter()
            .all(|(addr, width)| !volatile.holds(addr, *width) || based_at(addr).is_some_and(fixed))
    });
    let mut unknown = Vec::new();
    drop_dead(ir, &mut |at, value| {
        if !loads(value).is_empty() {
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
            .into_iter()
            .zip(loads(named))
            .all(|((addr, _), (named, width))| {
                !volatile.holds(addr, width)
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
    let unread: rustc_hash::FxHashSet<_> = unknown.into_iter().collect();
    drop_dead(ir, &mut |at, _| unread.contains(&at));
}

/// Removes the assignments nothing reads that `may_go` allows, by block and position.
pub(super) fn drop_dead(
    ir: &mut FunctionIr,
    may_go: &mut dyn FnMut((usize, usize), &Expr) -> bool,
) {
    let liveness = Liveness::of(ir);
    for (index, block) in ir.blocks.iter_mut().enumerate() {
        let mut live = liveness.at_end(index);
        let mut keep = vec![true; block.stmts.len()];
        for (position, stmt) in block.stmts.iter().enumerate().rev() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && !live.contains(dest.index)
                && may_go((index, position), value)
            {
                keep[position] = false;
                continue;
            }
            live.before(position, stmt);
        }
        let mut keep = keep.into_iter();
        block.stmts.retain(|_| keep.next().unwrap_or(true));
    }
}

/// The place in the image that `addr` counts from. A constant whose origin is unknown is
/// one where nothing else in the sum can be a pointer: the rest is constant or scaled.
fn based_at(addr: &Expr) -> Option<u64> {
    let sum = vlk_ir::ir::visit::low_word(addr);
    let mut terms = vec![sum];
    let mut constants = Vec::new();
    let mut scaled = true;
    while let Some(term) = terms.pop() {
        match term {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => terms.extend([lhs.as_ref(), rhs.as_ref()]),
            Expr::Const(value, _) => constants.push((term, *value)),
            other => {
                scaled &= matches!(
                    other,
                    Expr::Bin {
                        op: BinOp::Mul | BinOp::Shl,
                        ..
                    }
                );
            }
        }
    }
    constants
        .iter()
        .any(|(term, _)| term.is_address() || scaled && term.place().is_some())
        .then(|| {
            let base = constants
                .iter()
                .fold(0u64, |sum, (_, value)| sum.wrapping_add(*value));
            if std::ptr::eq(sum, addr) {
                base
            } else {
                base & 0xffff_ffff
            }
        })
}

#[cfg(test)]
mod tests;
