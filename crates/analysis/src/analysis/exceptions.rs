use rustc_hash::FxHashSet;
use vlk_ir::ir::{Block, FunctionIr, Stmt, StmtKind};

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

/// A landing pad receives the exception in the return register and the
/// handler selector in the next: its reads of them before writing them read
/// those.
pub(super) fn receive_exceptions(
    blocks: &mut [vlk_ir::ir::Block],
    pads: &FxHashSet<u64>,
    isa: vlk_base::target::Isa,
) {
    let (exception, selector) = match isa {
        vlk_base::target::Isa::I386 | vlk_base::target::Isa::X86_64 => (0, 2),
        vlk_base::target::Isa::AArch64
        | vlk_base::target::Isa::RiscV32
        | vlk_base::target::Isa::RiscV64
        | vlk_base::target::Isa::PowerPc
        | vlk_base::target::Isa::PowerPc64 => (0, 1),
        vlk_base::target::Isa::Mips32 | vlk_base::target::Isa::Mips64 => (2, 3),
        vlk_base::target::Isa::Arm32
        | vlk_base::target::Isa::Wasm32
        | vlk_base::target::Isa::Unsupported => return,
    };
    for block in blocks
        .iter_mut()
        .filter(|block| pads.contains(&block.start))
    {
        let mut received = vec![
            (exception, vlk_ir::ir::Expr::reg(vlk_ir::ir::EXCEPTION, 64)),
            (selector, vlk_ir::ir::Expr::reg(vlk_ir::ir::SELECTOR, 64)),
        ];
        for stmt in &mut block.stmts {
            vlk_ir::ir::visit::replace_reads(stmt, &received);
            let written = vlk_ir::ir::visit::statement_writes(stmt);
            received.retain(|(register, _)| !written.contains(register));
            if received.is_empty() {
                break;
            }
        }
    }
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
