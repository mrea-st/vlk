use rustc_hash::FxHashSet;
use vlk_ir::ir::{Block, Expr, FunctionIr, Operation, RegRef, Stmt, StmtKind};

/// The addresses inside `extent` where an exception may resume: each landing
/// pad, and the end of each call range that leads to one.
pub(super) fn exception_starts(
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    extent: std::ops::Range<u64>,
) -> FxHashSet<u64> {
    landing_pads
        .iter()
        .flat_map(|(_, sites)| sites.iter().map(|(_, end)| *end))
        .chain(landing_pads.iter().map(|(pad, _)| *pad))
        .filter(|address| extent.contains(address))
        .collect()
}

/// What a landing pad finds in the registers a callee may change, which the unwinder does
/// not restore, whatever the callee is known to leave as it was where it returns: the
/// exception and the selector of its handler in theirs, and nothing known in the others.
/// The first statements of the pad read the exception and the selector directly; what the
/// code after them still reads is set where the pad starts.
pub(super) fn receive_exceptions(
    blocks: &mut [Block],
    landing_pads: &vlk_ir::ir::cfg::LandingPads,
    convention: vlk_types::types::Convention,
) {
    let Some((exception, selector)) = convention.landing_pad_registers() else {
        return;
    };
    if landing_pads.is_empty() {
        return;
    }
    let received = |register: u16| match register {
        _ if register == exception => Some(vlk_ir::ir::EXCEPTION),
        _ if register == selector => Some(vlk_ir::ir::SELECTOR),
        _ => None,
    };
    let pads: FxHashSet<u64> = landing_pads.iter().map(|(pad, _)| *pad).collect();
    for block in blocks
        .iter_mut()
        .filter(|block| pads.contains(&block.start))
    {
        let mut replaced: Vec<(u16, Expr)> = [exception, selector]
            .into_iter()
            .filter_map(|register| Some((register, Expr::reg(received(register)?, 64))))
            .collect();
        for stmt in &mut block.stmts {
            vlk_ir::ir::visit::replace_reads(stmt, &replaced);
            let written = vlk_ir::ir::visit::statement_writes(stmt);
            replaced.retain(|(register, _)| !written.contains(register));
            if replaced.is_empty() {
                break;
            }
        }
    }
    let live = read_from(blocks, landing_pads, |register| {
        received(register).is_some()
    });
    for (block, live) in blocks.iter_mut().zip(live) {
        if !pads.contains(&block.start) {
            continue;
        }
        let found = convention
            .clobbered()
            .iter()
            .filter(|register| live.contains(register))
            .map(|&index| Stmt {
                at: None,
                kind: StmtKind::Assign {
                    dest: RegRef { index, width: 64 },
                    value: received(index).map_or_else(
                        || Expr::apply(Operation::Undefined, Vec::new()),
                        |value| Expr::reg(value, 64),
                    ),
                },
            });
        block.stmts.splice(0..0, found);
    }
}

/// The registers whose values the code from the start of each block on names, and those
/// for which `unnamed` holds that a call there may read without naming them.
fn read_from(
    blocks: &[Block],
    landing_pads: &vlk_ir::ir::cfg::LandingPads,
    unnamed: impl Fn(u16) -> bool,
) -> Vec<FxHashSet<u16>> {
    let cfg = vlk_ir::ir::cfg::Cfg::new(blocks, landing_pads);
    vlk_ir::ir::cfg::backward(&cfg, &FxHashSet::default(), |block, entries, live| {
        for next in cfg.branches(block) {
            live.extend(&entries[*next]);
        }
        for (position, stmt) in blocks[block].stmts.iter().enumerate().rev() {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                live.remove(&register);
            });
            for operand in stmt.operands() {
                vlk_ir::ir::visit::collect_reads(operand, live);
            }
            live.extend(
                stmt.unnamed_call_reads()
                    .into_iter()
                    .filter(|r| unnamed(*r)),
            );
            for unwind in &cfg.unwinds[block] {
                if unwind.position == position {
                    live.extend(&entries[unwind.pad]);
                }
            }
        }
    })
}

/// Ends a block after each call that may unwind where the block goes on to
/// write a register the landing pad reads: the pad receives what the
/// register held at the call, not at the end of the block.
pub(super) fn split_at_unwinding_calls(ir: &mut FunctionIr) {
    if ir.landing_pads.is_empty() {
        return;
    }
    let live = vlk_ir::ir::cfg::live_in(ir);
    let index = vlk_ir::ir::cfg::index(&ir.blocks);
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut starts: FxHashSet<u64> = ir.blocks.iter().map(|block| block.start).collect();
    let mut split = Vec::with_capacity(ir.blocks.len());
    for position in 0..ir.blocks.len() {
        let block = &ir.blocks[position];
        let mut cuts = Vec::new();
        // What the statements after the one looked at write.
        let mut written = FxHashSet::default();
        for (at, stmt) in block.stmts.iter().enumerate().rev() {
            let mut own = FxHashSet::default();
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                own.insert(register);
            });
            if let Stmt {
                at: Some(call),
                kind: StmtKind::Call(_),
            } = stmt
                && ir.landing_pads.iter().any(|(pad, sites)| {
                    sites.iter().any(|(from, to)| from <= call && call < to)
                        && index.get(pad).is_some_and(|pad| {
                            live[*pad].iter().any(|register| {
                                *register != sp
                                    && written.contains(register)
                                    && !own.contains(register)
                            })
                        })
                })
                && let Some((next, start)) = following(&block.stmts, at, *call)
                && starts.insert(start)
            {
                cuts.push((next, start));
            }
            written.extend(own);
        }
        let block = &mut ir.blocks[position];
        let mut parts = Vec::with_capacity(cuts.len());
        for (next, start) in cuts {
            parts.push(Block {
                start,
                stmts: block.stmts.split_off(next),
            });
        }
        split.push(std::mem::replace(
            block,
            Block {
                start: 0,
                stmts: Vec::new(),
            },
        ));
        split.extend(parts.into_iter().rev());
    }
    ir.blocks = split;
}

/// Where the statements of the instruction after the call `call`, the
/// statement at `at`, begin, and the instruction's address.
fn following(stmts: &[Stmt], at: usize, call: u64) -> Option<(usize, u64)> {
    let (named, start) = stmts
        .iter()
        .enumerate()
        .skip(at + 1)
        .find_map(|(position, stmt)| {
            let origin = stmt.origin().filter(|origin| *origin != call)?;
            Some((position, origin))
        })?;
    // Statements without an address, as a temporary's, belong to the
    // instruction after them.
    let unnamed = stmts[at + 1..named]
        .iter()
        .rev()
        .take_while(|stmt| stmt.origin().is_none())
        .count();
    Some((named - unnamed, start))
}

#[cfg(test)]
mod tests;
