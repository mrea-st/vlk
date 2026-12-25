//! Facts the whole-function check takes of the original function, found from its blocks
//! and the convention tables alone rather than from the analyses of the passes it
//! checks, so that a mistake in one of those is not made and approved together.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use super::walk::{Graph, Outside, Walk, Way, walk};
use vlk_ir::ir::memory::{CallReach, call_reach, sp_offset};
use vlk_ir::ir::{Block, Call, Expr, Operation, Stmt, StmtKind, cfg};
use vlk_types::types::Convention;

#[cfg(test)]
mod tests;

/// The registers that may hold a frame address, and the offsets from the stack pointer of
/// the eight bytes that may.
#[derive(Clone, Default, PartialEq)]
struct Held {
    registers: BTreeSet<RegisterIndex>,
    slots: BTreeSet<i64>,
}

impl Held {
    /// Whether the value of `expr` may be a frame address or computed from one.
    fn computes(&self, expr: &Expr, sp: RegisterIndex) -> bool {
        match expr {
            Expr::Load { addr, width, .. } => match sp_offset(addr, sp) {
                Some(read) => self
                    .slots
                    .iter()
                    .any(|&slot| slot < read + i64::from(*width) && read < slot + 8),
                None => !self.slots.is_empty() && self.computes(addr, sp),
            },
            Expr::Reg { index, .. } => self.registers.contains(index),
            other => vlk_ir::ir::visit::children(other)
                .into_iter()
                .any(|child| self.computes(child, sp)),
        }
    }

    /// Whether the callee of `call` may read one of the slots: where it may take arguments
    /// from the stack that are not listed, or among those that are.
    fn passes(&self, call: &Stmt, convention: Convention, sp: RegisterIndex) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        match call_reach(call, convention, |addr| sp_offset(addr, sp)) {
            Some(CallReach::Stack { past, .. })
                if !call.call().is_some_and(Call::may_pass_more) =>
            {
                self.slots.iter().any(|&slot| slot < past)
            }
            _ => true,
        }
    }
}

/// Whether `expr` computes with a register of `held` other than in the address of a load.
fn computes_with(expr: &Expr, held: &BTreeSet<RegisterIndex>) -> bool {
    match expr {
        Expr::Reg { index, .. } => held.contains(index),
        Expr::Load { .. } => false,
        other => vlk_ir::ir::visit::children(other)
            .into_iter()
            .any(|child| computes_with(child, held)),
    }
}

/// The registers a call reads besides its operands, as its convention names them.
fn implicit_reads(stmt: &Stmt) -> Vec<RegisterIndex> {
    let mut reads = stmt.unnamed_call_reads();
    reads.extend(
        stmt.preserved_output_sources()
            .into_iter()
            .map(|(_, register)| register),
    );
    reads
}

/// Whether the function hands out no address in its frame.
///
/// A register may hold a frame address on entry to a block when it may on some way
/// into it; the stack pointer always may, and another register once an assignment
/// computes it from one that may, outside the address of a load, until something else
/// is written to it. The frame escapes where such a value is stored, returned, or handed
/// to a callee or a machine instruction; where a call reads such a register besides its
/// arguments; where a declared call passes memory; and wherever control goes where the
/// blocks do not say, or a statement is not modeled. A call that may throw goes on to the
/// landing pads it unwinds to as well. A callee's own stack pointer is no escape: what a
/// callee reaches from it is what the convention places there.
#[must_use]
pub fn frame_private(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    sp: RegisterIndex,
) -> bool {
    let index = cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    walk(&mut Private { sp }, graph, (0, 0), BTreeSet::from([sp])).is_ok()
}

/// Whether no callee gets an address in the function's frame. Unlike [`frame_private`] this
/// allows one stored at the stack pointer plus a constant, where the stack pointer then
/// stays or moves by constants and no callee may take the slot as an argument.
#[must_use]
pub fn frame_unseen(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    sp: RegisterIndex,
    convention: Convention,
) -> bool {
    let index = cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    let start = Held {
        registers: BTreeSet::from([sp]),
        slots: BTreeSet::new(),
    };
    walk(&mut Unseen { sp, convention }, graph, (0, 0), start).is_ok()
}

struct Unseen {
    sp: RegisterIndex,
    convention: Convention,
}

impl Walk for Unseen {
    type State = Held;
    type Stop = ();

    fn step(&mut self, held: &mut Held, _: (usize, usize), stmt: &Stmt) -> Result<Way, ()> {
        let sp = self.sp;
        let escapes = match &stmt.kind {
            StmtKind::Unsupported { .. }
            | StmtKind::BrIndirect { .. }
            | StmtKind::BrifFlags { .. } => true,
            StmtKind::Assign { dest, value, .. } if dest.index == sp => {
                match sp_offset(value, sp) {
                    Some(by) if dest.width == 64 => {
                        held.slots = held.slots.iter().map(|slot| slot - by).collect();
                        false
                    }
                    _ => !held.slots.is_empty(),
                }
            }
            StmtKind::Assign { dest, value, .. } => {
                if held.computes(value, sp) {
                    held.registers.insert(dest.index);
                } else {
                    held.registers.remove(&dest.index);
                }
                false
            }
            StmtKind::Store {
                addr, value, width, ..
            } if held.computes(value, sp) => match sp_offset(addr, sp) {
                Some(slot) if *width == 8 => {
                    held.slots.insert(slot);
                    false
                }
                _ => true,
            },
            StmtKind::Store { .. } => false,
            StmtKind::Ret { value, .. } => held.computes(value, sp),
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                let operands = stmt.operands();
                let escapes = operands
                    .into_iter()
                    .any(|operand| held.computes(operand, sp))
                    || implicit_reads(stmt)
                        .into_iter()
                        .any(|register| register != sp && held.registers.contains(&register))
                    || held.passes(stmt, self.convention, sp);
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    if register != sp {
                        held.registers.remove(&register);
                    }
                });
                escapes
            }
            StmtKind::Brif { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Br { .. }
            | StmtKind::Trap(_)
            | StmtKind::ExceptionReturn => false,
        };
        if escapes { Err(()) } else { Ok(Way::On) }
    }

    fn join(&self, known: &Held, other: &Held) -> Result<Held, ()> {
        // The slots of ways that moved the stack pointer differently cannot be told apart.
        if known.slots != other.slots {
            return Err(());
        }
        Ok(Held {
            registers: &known.registers | &other.registers,
            slots: known.slots.clone(),
        })
    }

    fn outside(&self, outside: Outside) -> Result<(), ()> {
        match outside {
            Outside::Branch | Outside::Unwinding => Err(()),
            Outside::End => Ok(()),
        }
    }
}

struct Private {
    sp: RegisterIndex,
}

/// The state is the registers that may hold a frame address.
impl Walk for Private {
    type State = BTreeSet<RegisterIndex>;
    type Stop = ();

    fn step(
        &mut self,
        held: &mut BTreeSet<RegisterIndex>,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, ()> {
        let sp = self.sp;
        let escapes = match &stmt.kind {
            StmtKind::Unsupported { .. }
            | StmtKind::BrIndirect { .. }
            | StmtKind::BrifFlags { .. } => true,
            StmtKind::Assign { dest, value, .. } => {
                if dest.index != sp {
                    if computes_with(value, held) {
                        held.insert(dest.index);
                    } else {
                        held.remove(&dest.index);
                    }
                }
                false
            }
            StmtKind::Store { value, .. } | StmtKind::Ret { value, .. } => {
                computes_with(value, held)
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                let escapes = stmt
                    .operands()
                    .into_iter()
                    .any(|operand| computes_with(operand, held))
                    || implicit_reads(stmt)
                        .into_iter()
                        .any(|register| register != sp && held.contains(&register));
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    if register != sp {
                        held.remove(&register);
                    }
                });
                escapes
            }
            StmtKind::Brif { .. }
            | StmtKind::Switch { .. }
            | StmtKind::Br { .. }
            | StmtKind::Trap(_)
            | StmtKind::ExceptionReturn => false,
        };
        if escapes { Err(()) } else { Ok(Way::On) }
    }

    fn join(
        &self,
        known: &BTreeSet<RegisterIndex>,
        other: &BTreeSet<RegisterIndex>,
    ) -> Result<BTreeSet<RegisterIndex>, ()> {
        Ok(known | other)
    }

    fn outside(&self, outside: Outside) -> Result<(), ()> {
        match outside {
            Outside::Branch | Outside::Unwinding => Err(()),
            Outside::End => Ok(()),
        }
    }
}

/// Whether `expr` computes lanes of vector data, with no scalar floating-point
/// operation.
fn vector_data(expr: &Expr) -> bool {
    fn visit(expr: &Expr, lanes: &mut bool, scalar: &mut bool) {
        if let Expr::Apply { op, .. } = expr {
            match op {
                Operation::Lanes(..)
                | Operation::InterleaveLow(_)
                | Operation::InterleaveHigh(_)
                | Operation::Permute { .. }
                | Operation::Lookup { .. }
                | Operation::Pack { .. }
                | Operation::Widen { .. }
                | Operation::Narrow(_)
                | Operation::SumLanes(_)
                | Operation::SumLanesLong { .. }
                | Operation::Compress { .. }
                | Operation::Expand { .. }
                | Operation::LaneMask(_)
                | Operation::SumAbsoluteDifferences => *lanes = true,
                Operation::FloatAdd(_)
                | Operation::FloatSub(_)
                | Operation::FloatMul(_)
                | Operation::FloatDiv(_)
                | Operation::FloatSqrt(_)
                | Operation::FloatNegate(_)
                | Operation::FloatNegateNumber(_)
                | Operation::FloatAbs(_)
                | Operation::FloatMulAdd(_)
                | Operation::FloatScale(_)
                | Operation::FloatExtreme { .. }
                | Operation::FloatChoice { .. }
                | Operation::FloatExponent(_)
                | Operation::FloatSignificand { .. }
                | Operation::FloatFixup(_)
                | Operation::ReciprocalStep { .. }
                | Operation::FloatEqual(_)
                | Operation::FloatLess(_)
                | Operation::FloatLessEqual(_)
                | Operation::FloatUnordered(_)
                | Operation::IntToFloat { .. }
                | Operation::FloatToInt { .. }
                | Operation::FloatRound(..)
                | Operation::Rounded { .. }
                | Operation::FloatConvert { .. }
                | Operation::ExtendSignificand { .. }
                | Operation::ExtendTop(_)
                | Operation::RoundExtended(_)
                | Operation::FloatQuiet(_)
                | Operation::QuadAdd { .. }
                | Operation::Extended(_) => *scalar = true,
                _ => {}
            }
        }
        for child in vlk_ir::ir::visit::children(expr) {
            visit(child, lanes, scalar);
        }
    }
    let (mut lanes, mut scalar) = (false, false);
    visit(expr, &mut lanes, &mut scalar);
    lanes && !scalar
}

/// The blocks each block is entered from, by the branches its statements take and by
/// falling through; none when control may go where the blocks do not say.
fn entered_from(blocks: &[Block]) -> Option<Vec<Vec<usize>>> {
    let index = cfg::index(blocks);
    let mut from = vec![Vec::new(); blocks.len()];
    for (current, block) in blocks.iter().enumerate() {
        let mut falls = true;
        for stmt in &block.stmts {
            if matches!(
                &stmt.kind,
                StmtKind::Unsupported { .. }
                    | StmtKind::BrIndirect { .. }
                    | StmtKind::BrifFlags { .. }
            ) {
                return None;
            }
            for &target in stmt.targets() {
                if let Some(&target) = index.get(&target) {
                    from[target].push(current);
                }
            }
            if !cfg::runs_on(Some(stmt)) {
                falls = false;
                break;
            }
        }
        if falls && current + 1 < blocks.len() {
            from[current + 1].push(current);
        }
    }
    Some(from)
}

/// Whether `stmt` is a call that changes `register` without an output taking it, leaving a
/// value no code may rely on.
fn left_by_call(stmt: &Stmt, register: RegisterIndex) -> bool {
    matches!(&stmt.kind, StmtKind::Call(_))
        && stmt.call_clobbers().contains(&register)
        && !stmt
            .call_outputs()
            .iter()
            .any(|output| output.register == register || output.dest.index == register)
}

/// The assignments, by block and position, that may last write `register` before
/// `position` in block `block`, past those of calls that leave it without a value; none
/// where the value the function or a landing pad enters with may reach there instead, or
/// another statement writes it.
fn reaching(
    blocks: &[Block],
    from: Option<&[Vec<usize>]>,
    pads: &BTreeSet<u64>,
    (block, position): (usize, usize),
    register: RegisterIndex,
) -> Option<Vec<(usize, usize)>> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    let mut pending = vec![(block, position)];
    while let Some((current, end)) = pending.pop() {
        let stmts = &blocks[current].stmts[..end];
        match stmts
            .iter()
            .rposition(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register))
        {
            Some(at) if matches!(&stmts[at].kind, StmtKind::Assign { .. }) => {
                found.push((current, at))
            }
            Some(at) if left_by_call(&stmts[at], register) => {}
            Some(_) => return None,
            None => {
                let from = from?;
                if current == 0 || pads.contains(&blocks[current].start) || from[current].is_empty()
                {
                    return None;
                }
                for &previous in &from[current] {
                    if seen.insert(previous) {
                        pending.push((previous, blocks[previous].stmts.len()));
                    }
                }
            }
        }
    }
    Some(found)
}

/// The base and constant an address adds.
fn split_address(addr: &Expr) -> (Option<&Expr>, i64) {
    match addr {
        Expr::Const(offset, _) => (None, *offset as i64),
        _ => {
            let (base, offset) = vlk_ir::ir::memory::split_offset(addr);
            (Some(base), offset)
        }
    }
}

/// Whether the assignment at `position` of `stmts` loads one half of a vector register
/// next to the assignment that loads its other half from the adjacent eight bytes: the
/// two move sixteen bytes of vector data, where a scalar float fills the low half alone.
fn half_of_a_vector_load(stmts: &[Stmt], position: usize, isa: vlk_base::target::Isa) -> bool {
    let StmtKind::Assign {
        dest,
        value: Expr::Load { addr, width: 8, .. },
        ..
    } = &stmts[position].kind
    else {
        return false;
    };
    let Some(high) = vlk_arch::arch::vector_half(isa, dest.index) else {
        return false;
    };
    let other = if high { dest.index - 1 } else { dest.index + 1 };
    if vlk_arch::arch::vector_half(isa, other) != Some(!high) {
        return false;
    }
    let (base, offset) = split_address(addr);
    let expected = if high { -8 } else { 8 };
    [position.checked_sub(1), Some(position + 1)]
        .into_iter()
        .flatten()
        .filter_map(|at| stmts.get(at))
        .any(|stmt| {
            matches!(
                &stmt.kind,
                StmtKind::Assign {
                    dest: next,
                    value: Expr::Load { addr: next_addr, width: 8, .. },
                    ..
                } if next.index == other && {
                    let (next_base, next_offset) = split_address(next_addr);
                    next_base == base && next_offset.wrapping_sub(offset) == expected
                }
            )
        })
}

/// Registers each call of `blocks`, by block start and position, reads unnamed that
/// hold no argument of it, as the convention tables allow: a floating-point argument
/// register of a call whose floating-point arguments are not named, holding vector data
/// on every way to the call that leaves it a value: each assignment that may last write it
/// computes lanes of vector data or loads a half of a vector register with the other, as
/// no code may rely on what a call leaves in a register without an output; and a register the
/// convention lets a call read besides its arguments (`AArch64`'s indirect result,
/// `SysV`'s vector count), holding a value the function computes with: each assignment that
/// may last write it is read past it in its block, or the call's block reads it up to the
/// call, which it may go through or name as an argument. A register the function or a
/// landing pad may enter with, or another statement may write, is taken to be read; so is
/// one past a block's start where control may go where the blocks do not say.
#[must_use]
pub fn scratch_reads(
    blocks: &[Block],
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    isa: vlk_base::target::Isa,
) -> BTreeMap<(u64, usize), BTreeSet<RegisterIndex>> {
    let mut scratch: BTreeMap<(u64, usize), BTreeSet<RegisterIndex>> = BTreeMap::new();
    let from = entered_from(blocks);
    let pads: BTreeSet<u64> = landing_pads.iter().map(|(pad, _)| *pad).collect();
    for (index, block) in blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            let StmtKind::Call(Call {
                convention,
                floats_named,
                ..
            }) = &stmt.kind
            else {
                continue;
            };
            let named: BTreeSet<RegisterIndex> = stmt
                .preserved_output_sources()
                .into_iter()
                .map(|(_, register)| register)
                .collect();
            for register in stmt.unnamed_call_reads() {
                let float = !floats_named && convention.float_arguments().contains(&register);
                let extra = convention.call_extra().contains(&register);
                if named.contains(&register) || !(float || extra) {
                    continue;
                }
                let Some(assigned) =
                    reaching(blocks, from.as_deref(), &pads, (index, position), register)
                else {
                    continue;
                };
                let vector = float && assigned.iter().all(|&(at_block, at)| {
                    let stmts = &blocks[at_block].stmts;
                    matches!(&stmts[at].kind, StmtKind::Assign { value, .. } if vector_data(value))
                        || half_of_a_vector_load(stmts, at, isa)
                });
                let reading = |stmts: &[Stmt]| {
                    stmts.iter().any(|stmt| {
                        stmt.operands()
                            .into_iter()
                            .any(|operand| vlk_ir::ir::visit::reads_register(operand, register))
                    })
                };
                let computed_with = extra
                    && assigned.iter().all(|&(at_block, at)| {
                        let end = if at_block == index && at < position {
                            position + 1
                        } else {
                            blocks[at_block].stmts.len()
                        };
                        reading(&blocks[at_block].stmts[at + 1..end])
                            || reading(&block.stmts[..=position])
                    });
                if vector || computed_with {
                    scratch
                        .entry((block.start, position))
                        .or_default()
                        .insert(register);
                }
            }
        }
    }
    scratch
}
