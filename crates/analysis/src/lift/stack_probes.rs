use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_arch::arch::aarch64::LR;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::visit::{for_each_write, low_word, statement_writes_register};
use vlk_ir::ir::{
    BinOp, Block, Call, Cond, Expr, Operation, RegRef, Stmt, StmtKind, cfg, is_temp, semantics,
};
use vlk_loader::loader::Image;
use vlk_program::program::Program;

/// The functions that probe the stack for a large frame, by platform.
const STACK_PROBES: [(Format, Isa, &str); 4] = [
    (Format::MachO, Isa::X86_64, "____chkstk_darwin"),
    (Format::MachO, Isa::AArch64, "___chkstk_darwin"),
    (Format::MachO, Isa::AArch64, "____chkstk_darwin"),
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

/// A large frame may also be made page by page, touching each. Makes it at once, in the block
/// before the loop.
pub(super) fn join_probe_loops(blocks: &mut Vec<Block>, isa: Isa) {
    let again = |block: &Block| {
        let last = block.stmts.last();
        last.is_some_and(|last| last.targets().any(|target| *target == block.start))
    };
    if !blocks.iter().any(again) {
        return;
    }
    // How many branches lead to each block.
    let mut branches: FxHashMap<u64, usize> = FxHashMap::default();
    for target in (blocks.iter().flat_map(|block| &block.stmts)).flat_map(Stmt::targets) {
        *branches.entry(*target).or_default() += 1;
    }
    let mut index = 1;
    while index < blocks.len() {
        let found = (branches.get(&blocks[index].start) == Some(&1))
            .then(|| probe_loop(blocks, index, isa))
            .flatten();
        let Some(mut stmts) = found else {
            index += 1;
            continue;
        };
        blocks.remove(index);
        let before = &mut blocks[index - 1].stmts;
        if let Some(last) = before.pop_if(|last| matches!(last.kind, StmtKind::Brif { .. })) {
            for target in last.targets() {
                branches.entry(*target).and_modify(|count| *count -= 1);
            }
        }
        let next = blocks.get(index).map(|next| next.start);
        if next.is_some_and(|next| branches.get(&next).is_none_or(|count| *count == 0)) {
            stmts.extend(blocks.remove(index).stmts);
        }
        blocks[index - 1].stmts.extend(stmts);
    }
}

/// The least distance between two probes: a loop that moves less may fill what it makes.
const PAGE: i64 = 4096;

/// A number, past the value a register had before if one is named.
#[derive(Clone, Copy, PartialEq)]
struct Offset {
    from: Option<RegisterIndex>,
    by: i64,
}

/// What registers hold after some statements, by what they held before.
struct Offsets {
    pointer_bits: u8,
    /// None where it is not known.
    held: FxHashMap<RegisterIndex, Option<Offset>>,
}

impl Offsets {
    fn new(isa: Isa) -> Self {
        Self {
            pointer_bits: vlk_arch::arch::pointer_bits(isa),
            held: FxHashMap::default(),
        }
    }

    fn register(&self, index: RegisterIndex) -> Option<Offset> {
        let before = Offset {
            from: Some(index),
            by: 0,
        };
        self.held.get(&index).copied().unwrap_or(Some(before))
    }

    fn of(&self, expr: &Expr) -> Option<Offset> {
        match expr {
            Expr::Const(number, _) => Some(Offset {
                from: None,
                by: *number as i64,
            }),
            Expr::Reg { index, width } if *width >= self.pointer_bits => self.register(*index),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if self.pointer_bits == 32 && matches!(**rhs, Expr::Const(0xffff_ffff, _)) => {
                self.of(lhs)
            }
            Expr::Bin { op, lhs, rhs, .. } => {
                let (lhs, rhs) = (self.of(lhs)?, self.of(rhs)?);
                match op {
                    BinOp::Add if lhs.from.is_none() || rhs.from.is_none() => Some(Offset {
                        from: lhs.from.or(rhs.from),
                        by: lhs.by.checked_add(rhs.by)?,
                    }),
                    BinOp::Sub if rhs.from.is_none() => Some(Offset {
                        from: lhs.from,
                        by: lhs.by.checked_sub(rhs.by)?,
                    }),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn step(&mut self, stmt: &Stmt) {
        let value = match &stmt.kind {
            StmtKind::Assign { value, .. } => self.of(value),
            _ => None,
        };
        for_each_write(stmt, |register| {
            self.held.insert(register, value);
        });
    }
}

/// What the block at `index`, which no other block branches to, does in all, if it is a loop
/// that only makes a frame.
fn probe_loop(blocks: &[Block], index: usize, isa: Isa) -> Option<Vec<Stmt>> {
    let Block { start, stmts } = &blocks[index];
    let (last, body) = stmts.split_last()?;
    let StmtKind::Brif {
        cond: Cond::Ne,
        lhs,
        rhs,
        target,
        ..
    } = &last.kind
    else {
        return None;
    };
    if target != start {
        return None;
    }
    let mut before = Offsets::new(isa);
    for stmt in &blocks[index - 1].stmts {
        before.step(stmt);
    }
    // One that would pass over the loop where nothing is left to make is never taken.
    let enters = |last: &Stmt| match &last.kind {
        StmtKind::Brif {
            cond: Cond::Eq,
            lhs,
            rhs,
            width,
            ..
        } => {
            let sides = before.of(lhs).zip(before.of(rhs));
            let apart = sides
                .filter(|(lhs, rhs)| lhs.from == rhs.from)
                .and_then(|(lhs, rhs)| lhs.by.checked_sub(rhs.by));
            *width >= before.pointer_bits
                && apart.is_some_and(|apart| apart != 0 && i32::try_from(apart).is_ok())
        }
        _ => cfg::runs_on(Some(last)) && last.targets().next().is_none(),
    };
    if !blocks[index - 1].stmts.last().is_none_or(enters) {
        return None;
    }
    let sp = vlk_arch::arch::stack_pointer(isa);
    let (mut once, held) = probe(body, &before, sp)?;
    // How far each register is moved each time.
    let mut moved: Vec<(RegisterIndex, i64)> = Vec::new();
    for (register, held) in &held.held {
        match held {
            Some(Offset { from: None, .. }) => {}
            Some(Offset { from, by }) if *from == Some(*register) => moved.push((*register, *by)),
            _ if is_temp(*register) => {}
            _ => return None,
        }
    }
    moved.sort_unstable();
    let by = |register| {
        let found = moved.iter().find(|(moved, _)| *moved == register);
        found.map_or(0, |(_, by)| *by)
    };
    // Where each side is after the first time, and how far it moves from then on.
    let side = |expr: &Expr| {
        let end = held.of(expr)?;
        let Some(register) = end.from else {
            return Some((end, 0));
        };
        let start = before.register(register)?;
        let first = Offset {
            from: start.from,
            by: start.by.checked_add(end.by)?,
        };
        Some((first, by(register)))
    };
    let ((lhs, lhs_by), (rhs, rhs_by)) = (side(lhs)?, side(rhs)?);
    let apart = lhs.by.checked_sub(rhs.by)?;
    let closer = rhs_by.checked_sub(lhs_by)?;
    if by(sp) > -PAGE || lhs.from != rhs.from || i32::try_from(apart).is_err() {
        return None;
    }
    if apart.checked_rem(closer)? != 0 || apart / closer < 0 {
        return None;
    }
    let mut stmts = Vec::new();
    for (register, by) in moved {
        let by = by.checked_mul(apart / closer)?;
        let op = if by < 0 { BinOp::Sub } else { BinOp::Add };
        let value = Expr::bin(op, Expr::reg(register, 64), Expr::number(by.unsigned_abs()));
        stmts.push(Stmt {
            at: last.at,
            ..Stmt::assign(RegRef::new(register, 64), value)
        });
    }
    stmts.append(&mut once);
    Some(stmts)
}

/// What the low `width` bytes of `expr` are, where `copies` holds temporaries.
fn stored<'a>(expr: &'a Expr, copies: &FxHashMap<RegisterIndex, &'a Expr>, width: u8) -> &'a Expr {
    let expr = match expr {
        Expr::Reg { index, .. } => copies.get(index).copied().unwrap_or(expr),
        _ => expr,
    };
    if width <= 4 { low_word(expr) } else { expr }
}

/// What the last run of a loop with `body` has to do of it, and what registers hold after one,
/// if it does nothing but move registers and touch the stack it makes.
fn probe(body: &[Stmt], before: &Offsets, sp: RegisterIndex) -> Option<(Vec<Stmt>, Offsets)> {
    // A number stays one in the loop where that leaves the register alone.
    let mut held = Offsets {
        pointer_bits: before.pointer_bits,
        held: (before.held.iter())
            .filter(|(_, held)| held.is_some_and(|held| held.from.is_none()))
            .filter(|(register, _)| {
                !(body.iter()).any(|stmt| statement_writes_register(stmt, **register))
            })
            .map(|(register, held)| (*register, *held))
            .collect(),
    };
    let mut once: Vec<Stmt> = Vec::new();
    let mut copies: FxHashMap<RegisterIndex, &Expr> = FxHashMap::default();
    for stmt in body {
        match &stmt.kind {
            StmtKind::Assign { dest, value } if is_temp(dest.index) => {
                copies.insert(dest.index, value);
            }
            StmtKind::Assign { .. } => once.push(stmt.clone()),
            StmtKind::Store { addr, value, width } => {
                let place = held.of(addr).filter(|at| at.from == Some(sp))?;
                let same = |expr: &Expr| {
                    matches!(stored(expr, &copies, *width), Expr::Load { addr, width: read, .. }
                        if read >= width && held.of(addr) == Some(place))
                };
                let kept = match stored(value, &copies, *width) {
                    Expr::Bin {
                        op: BinOp::Or,
                        lhs,
                        rhs,
                        ..
                    } => same(lhs) && matches!(**rhs, Expr::Const(0, _)),
                    value => same(value),
                };
                // What the frame had there is unknown. The last page may keep the frame before.
                let made = place.by.checked_add(i64::from(*width))? <= 0;
                let link = |value: &Expr| {
                    let link = (held.of(value)).and_then(|value| before.register(value.from?));
                    link.is_some_and(|link| link.from == Some(sp))
                };
                match value {
                    _ if kept => {}
                    Expr::Const(0, _) if made => {}
                    Expr::Reg { index, .. } if made && !is_temp(*index) && link(value) => {
                        once.push(stmt.clone());
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        held.step(stmt);
    }
    let reads_temporary = |stmt: &Stmt| {
        let mut operands = stmt.operands().into_iter();
        operands.any(|expr| vlk_ir::ir::visit::reads_any(expr, is_temp))
    };
    (!once.iter().any(reads_temporary)).then_some((once, held))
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

#[cfg(test)]
mod tests;
