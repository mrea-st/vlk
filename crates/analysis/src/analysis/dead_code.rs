use crate::ssa::ranges::{MAX_GUARD_DEPTH, Ranges};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::cfg::{Cfg, Liveness};
use vlk_ir::ir::visit::loads;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, Stmt, StmtKind};
use vlk_loader::loader::Image;

pub(super) fn drop_unreached(blocks: &mut Vec<Block>, landing_pads: &vlk_ir::ir::cfg::LandingPads) {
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

/// Whether blocks went that nothing leads to since branches were decided. A landing pad no
/// path reached to begin with stays, and what a case that a switch does not show may lead to.
/// Other code no path reached goes where only a jump to an unknown place could have led there,
/// and no exception handler.
pub(super) fn drop_folded_away(ir: &mut FunctionIr, image: &Image, before: &Cfg) -> bool {
    let now = Cfg::of(ir);
    let open = |block: usize| {
        matches!(
            ir.code.blocks[block].stmts.last(),
            Some(Stmt {
                kind: StmtKind::Switch { open: true, .. },
                ..
            })
        )
    };
    let reached = now.order();
    if reached.iter().any(|at| now.leaves(*at) && !open(*at)) {
        return false;
    }
    let place = |start: u64| before.index.get(&start).copied();
    let switches = reached.iter().filter(|at| open(**at));
    let cases = before.after(switches.filter_map(|at| place(ir.code.blocks[*at].start)));
    let left =
        image.exception_handlers.is_empty() && before.order().iter().any(|at| before.leaves(*at));
    let pads: Vec<usize> = (ir.code.landing_pads.iter())
        .filter_map(|(pad, _)| place(*pad))
        .collect();
    let from_pads = before.after(pads.iter().copied());
    let unreached =
        |at: usize| !before.reached()[at] && (!left || pads.contains(&at) || from_pads[at]);
    let stays = |block: &Block| {
        now.reaches(block.start) || place(block.start).is_none_or(|at| cases[at] || unreached(at))
    };
    if ir.code.blocks.iter().all(stays) {
        return false;
    }
    ir.code.blocks.retain(stays);
    true
}

/// Removes assignments nothing reads whose loads only read memory the program does not
/// write or what the function's own frame holds that is not volatile; other loads may
/// touch a device.
pub(super) fn drop_dead_constant_reads(ir: &mut FunctionIr, image: &Image) {
    let volatile = vlk_ir::ir::frame::MayBeVolatile::of(ir);
    let fixed = |address: u64| {
        image
            .section_at(address)
            .is_some_and(vlk_loader::loader::Section::fixed)
    };
    let mut unknown = Vec::new();
    let mut dropped = false;
    drop_dead(ir, &mut |at, value| {
        let harmless = loads(value).iter().all(|(addr, width)| {
            !volatile.holds(addr, *width) || based_at(addr, &|_| None).is_some_and(fixed)
        });
        if harmless {
            dropped = true;
        } else {
            unknown.push(at);
        }
        harmless
    });
    // Without those that are gone, more may be unread.
    if dropped {
        unknown.clear();
        drop_dead(ir, &mut |at, value| {
            if !loads(value).is_empty() {
                unknown.push(at);
            }
            false
        });
    }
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
            &ir.code.blocks[*block].stmts[*position],
            &ssa.ir.code.blocks[*block].stmts[*position],
        )
        else {
            return false;
        };
        loads(value)
            .into_iter()
            .zip(loads(named))
            .all(|((addr, _), (named, width))| {
                !volatile.holds(addr, width)
                    || based_at(named, &|value| ranges.assigned(value)).is_some_and(fixed)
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
    for index in 0..ir.code.blocks.len() {
        let stmts = &ir.code.blocks[index].stmts;
        let mut live = liveness.at_end(index);
        let mut keep = vec![true; stmts.len()];
        for (position, stmt) in stmts.iter().enumerate().rev() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && !live.contains(dest.index)
                && may_go((index, position), value)
            {
                keep[position] = false;
                continue;
            }
            live.before(position, stmt);
        }
        if keep.contains(&false) {
            let mut keep = keep.into_iter();
            let stmts = &mut ir.code.blocks[index].stmts;
            stmts.retain(|_| keep.next().unwrap_or(true));
        }
    }
}

/// The place in the image that `addr` counts from. A constant whose origin is unknown is
/// one where nothing else in the sum can be a pointer: the rest is constant or scaled, or
/// a register `assigned` tells was given a scaled value.
fn based_at<'a>(
    addr: &'a Expr,
    assigned: &dyn Fn(RegisterIndex) -> Option<&'a Expr>,
) -> Option<u64> {
    let sum = vlk_ir::ir::visit::low_word(addr);
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(sum, false, &mut terms);
    let scaled = terms
        .iter()
        .all(|&(term, _)| matches!(term, Expr::Const(..)) || is_scaled(term, assigned));
    terms
        .iter()
        .any(|(term, negative)| !negative && term.is_address() || scaled && term.place().is_some())
        .then(|| {
            let base = super::structures::constant_of(&terms);
            if std::ptr::eq(sum, addr) {
                base
            } else {
                base & 0xffff_ffff
            }
        })
}

/// Whether `value`, of whatever width, is a multiple of something, itself or by what the
/// register it is was assigned. Registers may be copies of each other around a loop.
pub(super) fn is_scaled<'a>(
    mut value: &'a Expr,
    assigned: &dyn Fn(RegisterIndex) -> Option<&'a Expr>,
) -> bool {
    let mut followed = Vec::new();
    loop {
        value = match vlk_ir::ir::visit::low_word(value) {
            Expr::Bin {
                op: BinOp::Mul | BinOp::Shl,
                ..
            } => return true,
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs: mask,
                ..
            } if matches!(mask.as_ref(), Expr::Const(..)) => lhs,
            Expr::SignExtend { value, .. } => value,
            Expr::Reg { index, .. } if !followed.contains(index) => {
                followed.push(*index);
                let Some(value) = assigned(*index) else {
                    return false;
                };
                value
            }
            _ => return false,
        }
    }
}

#[cfg(test)]
mod tests;
