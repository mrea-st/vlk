use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::aarch64::LR;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::visit::for_each_write;
use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, Operation, RegRef, Stmt, StmtKind, cfg, is_temp, semantics,
};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

/// The functions that probe the stack for a large frame, by platform.
const STACK_PROBES: [(Format, Isa, &str); 3] = [
    (Format::MachO, Isa::X86_64, "____chkstk_darwin"),
    (Format::MachO, Isa::AArch64, "___chkstk_darwin"),
    (Format::Pe, Isa::X86_64, "__chkstk"),
];

/// Where the image has the probe of its platform.
fn probes_of(image: &Image) -> FxHashSet<u64> {
    let probe = |address: &u64| {
        crate::conventions::runtime::callee_name(image, *address).is_some_and(|(name, outside)| {
            outside && STACK_PROBES.contains(&(image.format, image.isa, name))
        })
    };
    let entries = image.functions.keys().chain(image.imports.keys());
    entries.copied().filter(probe).collect()
}

/// The stack probe touches each page the frame will cover and keeps the registers around
/// it, the arguments included, which a call would leave unknown.
pub(crate) fn drop_stack_probes(blocks: &mut [Block], program: &Program) {
    let image = program.image();
    let known = &program.facts().stack_probes;
    let known = known.get_or_init(|| probes_of(image));
    if known.is_empty() {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    for block in blocks {
        let may_probe = |stmt: &Stmt| {
            stmt.call().is_some_and(|call| {
                matches!(call.through, Some(Expr::Reg { .. }))
                    || super::called(image, stmt).is_some_and(|callee| known.contains(&callee))
            })
        };
        if !block.stmts.iter().any(may_probe) {
            continue;
        }
        let mut slots: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
        let mut addresses: FxHashMap<RegisterIndex, semantics::Constant> = FxHashMap::default();
        let mut probes = Vec::new();
        for (position, stmt) in block.stmts.iter().enumerate() {
            let callee = match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        through: Some(Expr::Reg { index, width: 64 }),
                        ..
                    } = &**call =>
                {
                    slots.get(index).copied()
                }
                _ => super::called(image, stmt),
            };
            if callee.is_some_and(|callee| known.contains(&callee)) {
                probes.push(position);
            }
            let constant = |expr: &Expr| {
                let register = |index| addresses.get(&index).copied();
                semantics::constant(expr, &register, &|_| None)
            };
            let mut slot = None;
            let mut address = None;
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.width == 64
            {
                match value {
                    Expr::Load { addr, width: 8, .. } => {
                        slot = constant(addr)
                            .map(|(slot, _)| slot)
                            .filter(|slot| image.imports.contains_key(slot))
                            .map(|slot| (dest.index, slot));
                    }
                    value => {
                        address = constant(value).map(|value| (dest.index, value));
                    }
                }
            }
            for_each_write(stmt, |register| {
                slots.remove(&register);
                addresses.remove(&register);
            });
            if let Some((register, slot)) = slot {
                slots.insert(register, slot);
            }
            if let Some((register, value)) = address {
                addresses.insert(register, value);
            }
        }
        let mut dropped = Vec::new();
        for position in probes {
            dropped.push(position);
            // AArch64 code saves the link register on the stack around the
            // call; the save would read as a store into the frame.
            if image.isa == Isa::AArch64
                && let Some(restore) = link_restore(&block.stmts, position, sp)
                && let Some(save) = link_save(&block.stmts, position, sp)
            {
                dropped.push(restore);
                dropped.push(save);
            }
        }
        dropped.sort_unstable();
        dropped.dedup();
        for position in dropped.into_iter().rev() {
            if image.format == Format::Pe {
                // The Windows helper may clobber these scratch registers.
                block.stmts.splice(
                    position..=position,
                    [10, 11].map(|index| {
                        Stmt::assign(
                            RegRef { index, width: 64 },
                            Expr::apply(Operation::Undefined, Vec::new()),
                        )
                    }),
                );
            } else {
                block.stmts.remove(position);
            }
        }
    }
}

/// A large frame may also be made page by page, touching each, until the stack pointer is
/// where the code before the loop computed. Makes it at once, in the block it starts in.
pub(super) fn join_probe_loops(blocks: &mut Vec<Block>, sp: RegisterIndex) {
    let mut index = 1;
    while index < blocks.len() {
        let Some((at, bytes)) = probe_loop(blocks, index, sp) else {
            index += 1;
            continue;
        };
        let made = Expr::bin(BinOp::Sub, Expr::reg(sp, 64), Expr::number(bytes));
        let mut stmts = vec![Stmt {
            at,
            ..Stmt::assign(RegRef::new(sp, 64), made)
        }];
        blocks.remove(index);
        let before = &mut blocks[index - 1].stmts;
        before.pop_if(|last| matches!(last.kind, StmtKind::Brif { .. }));
        if (blocks.get(index)).is_some_and(|next| !jumped_to(blocks, next.start)) {
            stmts.extend(blocks.remove(index).stmts);
        }
        blocks[index - 1].stmts.extend(stmts);
    }
}

fn jumped_to(blocks: &[Block], start: u64) -> bool {
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    stmts.any(|stmt| stmt.targets().any(|target| *target == start))
}

/// Where the block at `index` moves the stack pointer, if it is a loop that does nothing but
/// make a frame, and the bytes it makes in all.
fn probe_loop(blocks: &[Block], index: usize, sp: RegisterIndex) -> Option<(Option<u64>, u64)> {
    let Block { start, stmts } = &blocks[index];
    let (last, body) = stmts.split_last()?;
    let StmtKind::Brif {
        cond: Cond::Ne,
        lhs: Expr::Reg { index: lhs, .. },
        rhs: Expr::Reg { index: rhs, .. },
        target,
        ..
    } = &last.kind
    else {
        return None;
    };
    let end = match (*lhs == sp, *rhs == sp) {
        (true, false) => *rhs,
        (false, true) => *lhs,
        _ => return None,
    };
    let below = |expr: &Expr| {
        let offset = vlk_ir::ir::frame::frame_slot(expr, 0, sp)?;
        u64::try_from(offset.checked_neg()?).ok()
    };
    let mut page = None;
    let mut held = None;
    for stmt in body {
        match &stmt.kind {
            StmtKind::Assign { dest, value } if dest.index == sp && page.is_none() => {
                page = Some((stmt.at, below(value).filter(|bytes| *bytes != 0)?));
            }
            StmtKind::Assign { dest, value } if is_temp(dest.index) => {
                held = Some((dest.index, value));
            }
            // It writes back what is there, or zero where nothing is yet.
            StmtKind::Store { addr, value, .. }
                if vlk_ir::ir::frame::frame_slot(addr, 0, sp).is_some() =>
            {
                let same = |expr: &Expr| {
                    let expr = match (expr, held) {
                        (Expr::Reg { index, .. }, Some((dest, value))) if *index == dest => value,
                        _ => expr,
                    };
                    matches!(expr, Expr::Load { addr: from, .. } if **from == *addr)
                };
                let kept = match value {
                    Expr::Const(0, _) => true,
                    Expr::Bin {
                        op: BinOp::Or,
                        lhs,
                        rhs,
                        ..
                    } => same(lhs) && matches!(**rhs, Expr::Const(0, _)),
                    value => same(value),
                };
                if !kept {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let (at, page) = page?;
    let before = &blocks[index - 1].stmts;
    let writes =
        |register| move |stmt: &Stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register);
    let set = before.iter().rposition(writes(end))?;
    let StmtKind::Assign { value, .. } = &before[set].kind else {
        return None;
    };
    let bytes = below(value)?;
    // One that would pass over the loop where nothing is left to make is never taken.
    let is = |expr: &Expr, register| matches!(expr, Expr::Reg { index, .. } if *index == register);
    let enters = before.last().is_none_or(|last| match &last.kind {
        StmtKind::Brif { cond, lhs, rhs, .. } => {
            *cond == Cond::Eq && (is(lhs, sp) && is(rhs, end) || is(lhs, end) && is(rhs, sp))
        }
        _ => cfg::runs_on(Some(last)) && last.targets().next().is_none(),
    });
    (target == start
        && bytes != 0
        && bytes.is_multiple_of(page)
        && !before[set..].iter().any(writes(sp))
        && enters
        && !jumped_to(&blocks[..index], *start)
        && !jumped_to(&blocks[index + 1..], *start))
    .then_some((at, bytes))
}

fn link_restore(stmts: &[Stmt], call: usize, sp: RegisterIndex) -> Option<usize> {
    let position = call.checked_add(1)?;
    match &stmts.get(position)?.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Load { addr, width: 8, .. },
            ..
        } if dest.index == LR
            && matches!(addr.as_ref(), Expr::Reg { index, width: 64 } if *index == sp) =>
        {
            Some(position)
        }
        _ => None,
    }
}

fn link_save(stmts: &[Stmt], call: usize, sp: RegisterIndex) -> Option<usize> {
    let position = stmts[..call].iter().rposition(|stmt| {
        matches!(&stmt.kind, StmtKind::Store { value: Expr::Reg { index, width: 64 }, width: 8, .. }
            if *index == LR)
    })?;
    let StmtKind::Store { addr, .. } = &stmts[position].kind else {
        return None;
    };
    let from_sp = match addr {
        Expr::Reg { index, width: 64 } => *index == sp,
        Expr::Bin { lhs, rhs, .. } => {
            matches!(lhs.as_ref(), Expr::Reg { index, width: 64 } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(..))
        }
        _ => false,
    };
    from_sp.then_some(position)
}
