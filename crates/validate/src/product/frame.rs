//! Where the addresses of a function's frame are, statement by statement. The passes have
//! an analysis of their own, [`vlk_ir::ir::frame`]: with one for both, a fault in it would
//! pass the check.

use std::collections::{BTreeMap, BTreeSet};

use super::walk::{Graph, Walk, Way, walk};
use vlk_ir::ir::memory::NARROW_FRAME;
use vlk_ir::ir::{
    BinOp, Block, Call, Expr, MachineInstruction, RegRef, Stmt, StmtKind, cfg, visit,
};

/// The registers holding an address in the function's frame, each with how
/// far past the stack pointer's entry value it points.
pub type FrameBases = BTreeMap<u16, i64>;

/// How far past the stack pointer's entry value `value` points, when it is a
/// frame base plus or minus constants.
fn frame_offset(value: &Expr, bases: &FrameBases) -> Option<i64> {
    match value {
        Expr::Reg { index, width: 64 } => bases.get(index).copied(),
        Expr::Bin { op, lhs, rhs, .. } => match (op, rhs.as_ref()) {
            (BinOp::Add, Expr::Const(constant, _)) => {
                Some(frame_offset(lhs, bases)?.wrapping_add(*constant as i64))
            }
            (BinOp::Sub, Expr::Const(constant, _)) => {
                Some(frame_offset(lhs, bases)?.wrapping_sub(*constant as i64))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Sets `dest`'s place among the frame bases after `dest = value`.
fn assign_frame_base(bases: &mut FrameBases, dest: RegRef, value: &Expr) {
    match frame_offset(value, bases) {
        Some(offset) if dest.width == 64 => bases.insert(dest.index, offset),
        _ => bases.remove(&dest.index),
    };
}

/// What is held of the frame before each statement of a function that keeps its frame to
/// itself, as [`FrameAddresses::keeps`] has it of every statement, where every block is
/// reached along the edges from the entry with the stack pointer at one place, a call's
/// unwinding into one of `landing_pads` among the edges. No address outside the frame bases
/// then reaches the frame, as no other register and no memory comes to hold one that is used.
pub fn kept_frame(
    blocks: &[Block],
    sp: u16,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<Vec<FrameAddresses>>> {
    let entries = unwound_frame_addresses(blocks, sp, /* narrow */ false, landing_pads)?;
    blocks
        .iter()
        .zip(entries)
        .map(|(block, mut state)| {
            block
                .stmts
                .iter()
                .map(|stmt| {
                    let before = state.clone();
                    if !before.keeps(stmt) {
                        return None;
                    }
                    state.step(stmt, sp)?;
                    Some(before)
                })
                .collect()
        })
        .collect()
}

/// What the registers and memory hold of the function's frame at a point of a
/// function that may hand frame addresses out. The frame bases hold their
/// distances on every run whatever the function does with them; other
/// registers hold a frame address only where an assignment computes one or the
/// frame escaped before a call or a machine instruction wrote them, and memory
/// holds one only once the frame escaped. The frame escapes where a frame
/// address is stored, passed to a callee, or handed to a machine instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameAddresses {
    pub bases: FrameBases,
    /// Registers other than the bases that may hold a frame address.
    pub others: BTreeSet<u16>,
    /// Whether memory and callees may hold a frame address.
    pub escaped: bool,
    /// Whether addresses are 32 bits wide.
    pub narrow: bool,
}

impl FrameAddresses {
    /// Whether `value` is no frame address: it computes with no register that may
    /// hold one, and with no load once the frame escaped. A select is one of its two
    /// values, whatever its comparison reads.
    #[must_use]
    pub fn outside(&self, value: &Expr) -> bool {
        match value {
            Expr::Reg { index, .. } => {
                !self.bases.contains_key(index) && !self.others.contains(index)
            }
            Expr::Load { .. } => !self.escaped,
            Expr::Select { then, els, .. } => self.outside(then) && self.outside(els),
            _ => visit::children(value)
                .into_iter()
                .all(|child| self.outside(child)),
        }
    }

    /// How far past the stack pointer's entry value `value` points, when it is
    /// a frame base plus or minus constants. With 32-bit addresses, a base read
    /// at 32 bits, or such an address masked to 32 bits, is the address itself
    /// within [`NARROW_FRAME`] of the entry value.
    #[must_use]
    pub fn offset(&self, value: &Expr) -> Option<i64> {
        if !self.narrow {
            return frame_offset(value, &self.bases);
        }
        fn near(offset: i64) -> Option<i64> {
            (offset.unsigned_abs() < NARROW_FRAME.unsigned_abs()).then_some(offset)
        }
        fn narrow(value: &Expr, bases: &FrameBases) -> Option<i64> {
            match value {
                Expr::Reg { index, width: 64 } => bases.get(index).copied(),
                Expr::Reg { index, width: 32 } => near(*bases.get(index)?),
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                } if **rhs == Expr::number(0xffff_ffff) => near(narrow(lhs, bases)? as i32 as i64),
                Expr::Bin { op, lhs, rhs, .. } => match (op, rhs.as_ref()) {
                    (BinOp::Add, Expr::Const(constant, _)) => {
                        Some(narrow(lhs, bases)?.wrapping_add(*constant as i64))
                    }
                    (BinOp::Sub, Expr::Const(constant, _)) => {
                        Some(narrow(lhs, bases)?.wrapping_sub(*constant as i64))
                    }
                    _ => None,
                },
                _ => None,
            }
        }
        narrow(value, &self.bases)
    }

    /// Sets `dest`'s place after `dest = value`.
    pub fn assign(&mut self, dest: RegRef, value: &Expr) {
        let outside = self.outside(value);
        match self.offset(value) {
            Some(offset) if dest.width == 64 => self.bases.insert(dest.index, offset),
            Some(offset)
                if self.narrow
                    && dest.width == 32
                    && offset.unsigned_abs() < NARROW_FRAME.unsigned_abs() =>
            {
                self.bases.insert(dest.index, offset)
            }
            _ => self.bases.remove(&dest.index),
        };
        if self.bases.contains_key(&dest.index) || outside {
            self.others.remove(&dest.index);
        } else {
            self.others.insert(dest.index);
        }
    }

    /// Whether `expr` computes with a frame address other than as the place of a load.
    fn computes(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Reg { index, .. } => self.bases.contains_key(index),
            Expr::Load { addr, .. } => self.reaches(addr),
            _ => visit::children(expr)
                .into_iter()
                .any(|child| self.computes(child)),
        }
    }

    /// Whether `addr` is computed from a frame address, but not by adding a constant.
    fn reaches(&self, addr: &Expr) -> bool {
        self.offset(addr).is_none() && self.computes(addr)
    }

    /// Whether `stmt` uses frame addresses only as the places of loads and stores and to set
    /// a whole register to a frame base plus a constant, hands none to a callee, and reads no
    /// register that may hold one but is no base, as where ways that leave it holding
    /// different ones meet.
    fn keeps(&self, stmt: &Stmt) -> bool {
        if visit::statement_reads(stmt)
            .iter()
            .any(|register| self.others.contains(register))
        {
            return false;
        }
        match &stmt.kind {
            StmtKind::Unsupported { .. } => false,
            StmtKind::Assign { dest, value, .. } => {
                dest.width == 64 && self.offset(value).is_some() || !self.computes(value)
            }
            StmtKind::Store { addr, value, .. } => !self.reaches(addr) && !self.computes(value),
            // A callee reads the registers its convention names besides the arguments.
            _ => {
                !stmt
                    .unnamed_call_reads()
                    .iter()
                    .any(|register| self.bases.contains_key(register))
                    && !stmt
                        .operands()
                        .into_iter()
                        .any(|operand| self.computes(operand))
            }
        }
    }

    /// Applies `stmt`; none when it moves the stack pointer other than by a
    /// constant or is not modeled.
    pub fn step(&mut self, stmt: &Stmt, sp: u16) -> Option<()> {
        match &stmt.kind {
            StmtKind::Unsupported { .. } => return None,
            StmtKind::Assign { dest, value, .. } => self.assign(*dest, value),
            StmtKind::Store { value, .. } => self.escaped |= !self.outside(value),
            StmtKind::Call(_) | StmtKind::Machine { .. } => {
                // A callee reads the registers its convention names besides
                // the arguments.
                let mut implicit = stmt.unnamed_call_reads();
                implicit.extend(
                    stmt.preserved_output_sources()
                        .into_iter()
                        .map(|(_, register)| register),
                );
                self.escaped |= !stmt
                    .operands()
                    .into_iter()
                    .all(|operand| self.outside(operand))
                    || implicit.into_iter().any(|register| {
                        self.bases.contains_key(&register) || self.others.contains(&register)
                    });
                visit::for_each_write(stmt, |register| {
                    self.bases.remove(&register);
                    if self.escaped {
                        self.others.insert(register);
                    } else {
                        self.others.remove(&register);
                    }
                });
            }
            _ => {}
        }
        self.bases.contains_key(&sp).then_some(())
    }

    /// [`Self::step`], going on where the stack pointer is set to a place not known, but for
    /// what `taken` gives, as [`switched_frame`] has it.
    fn step_taking(&mut self, stmt: &Stmt, sp: u16, taken: &BTreeMap<u64, i64>) -> Option<()> {
        if self.step(stmt, sp).is_some() {
            return Some(());
        }
        match &stmt.kind {
            StmtKind::Unsupported { .. } => return None,
            StmtKind::Assign { dest, .. } if dest.index == sp => {
                match stmt.at.and_then(|at| taken.get(&at)) {
                    Some(&offset) => {
                        self.bases.insert(sp, offset);
                        self.others.remove(&sp);
                    }
                    None => {
                        self.others.insert(sp);
                    }
                }
            }
            _ => {}
        }
        Some(())
    }

    /// Whether `addr` may be somewhere in the frame, but not at a place that is known.
    pub fn may_point(&self, addr: &Expr) -> bool {
        self.offset(addr).is_none() && !self.outside(addr)
    }

    /// Whether nothing outside the function holds a frame address once `stmt` is done.
    pub fn kept_past(&self, stmt: &Stmt, sp: u16) -> bool {
        let mut after = self.clone();
        after.step(stmt, sp).is_some() && !after.escaped
    }

    /// Forgets what a call of `convention` leaves in no landing pad it unwinds into: the
    /// unwinder restores only the registers the convention keeps.
    pub fn unwind(&mut self, convention: vlk_types::types::Convention, sp: u16) {
        for register in convention.clobbered() {
            if *register != sp && (self.bases.remove(register).is_some() || self.escaped) {
                self.others.insert(*register);
            }
        }
    }

    /// The state where ways in bringing `self` and `other` meet: a register they leave
    /// holding different frame addresses, or a frame address on one only, is no base.
    fn join(&self, other: &Self) -> Self {
        let mut joined = Self {
            bases: FrameBases::new(),
            others: self.others.union(&other.others).copied().collect(),
            narrow: self.narrow,
            escaped: self.escaped || other.escaped,
        };
        for (register, at) in self.bases.iter().chain(&other.bases) {
            if self.bases.get(register) == other.bases.get(register) {
                joined.bases.insert(*register, *at);
            } else {
                joined.others.insert(*register);
            }
        }
        joined
    }
}

/// What the registers and memory hold of the frame on entry to each block, when
/// [`FrameAddresses::step`] follows every statement and every block is reached
/// along the edges from the entry with the stack pointer at one place. Nothing
/// outside the function holds a frame address on entry. `narrow` is whether
/// addresses are 32 bits wide.
pub fn frame_addresses(blocks: &[Block], sp: u16, narrow: bool) -> Option<Vec<FrameAddresses>> {
    unwound_frame_addresses(blocks, sp, narrow, &[])
}

/// [`frame_addresses`], with a call's unwinding into one of `landing_pads` among the
/// edges. A landing pad is entered with the stack pointer where it was at the call, less
/// the arguments pushed for it, and the registers the convention keeps; the others may
/// hold a frame address where one held one or the frame escaped.
pub fn unwound_frame_addresses(
    blocks: &[Block],
    sp: u16,
    narrow: bool,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<FrameAddresses>> {
    let start = FrameAddresses {
        bases: FrameBases::from([(sp, 0)]),
        others: BTreeSet::new(),
        escaped: false,
        narrow,
    };
    let index = cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    let mut addresses = Addresses { sp, taken: None };
    let entries = walk(&mut addresses, graph, (0, 0), start).ok()?;
    entries.into_iter().collect()
}

/// What is held of the frame before each statement of a function that takes its stack
/// pointer from elsewhere than its frame, as to run a callee on another stack. `taken` gives
/// by instruction how far from the stack pointer on entry the function has it again. Any
/// other stack pointer it takes may be a frame address at no known place, and where ways
/// that bring different ones meet, so is that one. None where the stack pointer is
/// followed throughout.
pub(super) fn switched_frame(
    blocks: &[Block],
    sp: u16,
    narrow: bool,
    taken: &BTreeMap<u64, i64>,
) -> Option<Vec<Vec<FrameAddresses>>> {
    let sets =
        |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == sp);
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    if !taken
        .keys()
        .all(|at| stmts().any(|stmt| stmt.at == Some(*at) && sets(stmt)))
    {
        return None;
    }
    let start = FrameAddresses {
        bases: FrameBases::from([(sp, 0)]),
        others: BTreeSet::new(),
        escaped: false,
        narrow,
    };
    let index = cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads: &[],
        index: &index,
    };
    let mut addresses = Addresses {
        sp,
        taken: Some(taken),
    };
    let entries = walk(&mut addresses, graph, (0, 0), start).ok()?;
    let states: Vec<Vec<FrameAddresses>> = blocks
        .iter()
        .zip(entries)
        .map(|(block, entry)| {
            let mut state = entry?;
            block
                .stmts
                .iter()
                .map(|stmt| {
                    let before = state.clone();
                    state.step_taking(stmt, sp, taken)?;
                    Some(before)
                })
                .collect()
        })
        .collect::<Option<_>>()?;
    let lost = |state: &FrameAddresses| !state.bases.contains_key(&sp);
    (!taken.is_empty() || states.iter().flatten().any(lost)).then_some(states)
}

struct Addresses<'a> {
    sp: u16,
    /// Where stack pointers from elsewhere than the frame are followed, what [`switched_frame`]
    /// knows of them.
    taken: Option<&'a BTreeMap<u64, i64>>,
}

impl Walk for Addresses<'_> {
    type State = FrameAddresses;
    type Stop = ();

    fn step(
        &mut self,
        state: &mut FrameAddresses,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, ()> {
        let followed = match self.taken {
            Some(taken) => state.step_taking(stmt, self.sp, taken),
            None => state.step(stmt, self.sp),
        };
        followed.map(|()| Way::On).ok_or(())
    }

    fn join(&self, known: &FrameAddresses, other: &FrameAddresses) -> Result<FrameAddresses, ()> {
        if self.taken.is_none() && known.bases.get(&self.sp) != other.bases.get(&self.sp) {
            return Err(());
        }
        Ok(known.join(other))
    }

    fn unwind(&self, _: &FrameAddresses, after: &FrameAddresses, call: &Stmt) -> FrameAddresses {
        let mut state = after.clone();
        if let StmtKind::Call(Call {
            pushed_args,
            convention,
            ..
        }) = &call.kind
        {
            state.unwind(*convention, self.sp);
            if let Some(at) = state.bases.get_mut(&self.sp) {
                *at = at.wrapping_add_unsigned(*pushed_args);
            }
        }
        state
    }
}

/// Whether no statement lets a frame address escape, where [`frame_addresses`] follows
/// the function: the frame bases are its only frame addresses, and no callee is handed one.
/// `narrow` is whether addresses are 32 bits wide.
pub fn frame_kept(blocks: &[Block], sp: u16, narrow: bool) -> bool {
    let Some(entries) = frame_addresses(blocks, sp, narrow) else {
        return false;
    };
    blocks.iter().zip(entries).all(|(block, mut state)| {
        !state.escaped
            && block
                .stmts
                .iter()
                .all(|stmt| state.step(stmt, sp).is_some() && !state.escaped)
    })
}

/// Whether the function makes a call or orders its memory accesses before it hands out an
/// address of its frame, `entries` being what is held of it on entry to each block.
pub fn private_first(blocks: &[Block], entries: &[FrameAddresses], sp: u16) -> bool {
    blocks.iter().zip(entries).any(|(block, entry)| {
        let mut state = entry.clone();
        block.stmts.iter().any(|stmt| {
            let leaves = stmt.call().is_some() || orders_memory(stmt);
            let first = leaves && state.kept_past(stmt, sp);
            first || state.step(stmt, sp).is_none()
        })
    })
}

/// Whether `stmt` lets other threads' writes be seen and itself writes at most where its
/// operands point.
pub fn orders_memory(stmt: &Stmt) -> bool {
    vlk_ir::ir::memory::memory_ordering_barrier(stmt)
        && !matches!(
            &stmt.kind,
            StmtKind::Machine {
                instruction: MachineInstruction::ArmCacheZero
                    | MachineInstruction::ArmExclusive { .. },
                ..
            }
        )
}

/// How far each statement of each block finds the stack pointer from its
/// value on entry; none in a block no edge from the entry reaches, and none
/// at all when a statement sets it other than to a register holding a known
/// distance from it, plus or minus constants, or two edges bring it to a
/// block at different places. The registers set to the stack pointer plus or
/// minus constants hold their distances until written, like the stack
/// pointer, whatever memory holds. A call that unwinds into one of
/// `landing_pads` enters it with the stack pointer where it was at the call,
/// less the arguments pushed for it.
pub fn stack_offsets(
    blocks: &[Block],
    sp: u16,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<Vec<Option<i64>>>> {
    let mut found = StackOffsets {
        sp,
        offsets: blocks
            .iter()
            .map(|block| vec![None; block.stmts.len()])
            .collect(),
    };
    let index = cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    walk(&mut found, graph, (0, 0), FrameBases::from([(sp, 0)])).ok()?;
    Some(found.offsets)
}

struct StackOffsets {
    sp: u16,
    offsets: Vec<Vec<Option<i64>>>,
}

impl Walk for StackOffsets {
    type State = FrameBases;
    type Stop = ();

    fn step(
        &mut self,
        bases: &mut FrameBases,
        (block, position): (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, ()> {
        self.offsets[block][position] = bases.get(&self.sp).copied();
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => assign_frame_base(bases, *dest, value),
            _ => visit::for_each_write(stmt, |register| {
                bases.remove(&register);
            }),
        }
        if bases.contains_key(&self.sp) {
            Ok(Way::On)
        } else {
            Err(())
        }
    }

    fn join(&self, known: &FrameBases, other: &FrameBases) -> Result<FrameBases, ()> {
        if known.get(&self.sp) != other.get(&self.sp) {
            return Err(());
        }
        Ok(known
            .iter()
            .filter(|(register, at)| other.get(register) == Some(at))
            .map(|(register, at)| (*register, *at))
            .collect())
    }

    fn unwind(&self, _: &FrameBases, after: &FrameBases, call: &Stmt) -> FrameBases {
        let mut bases = after.clone();
        if let Some(call) = call.call()
            && let Some(at) = bases.get_mut(&self.sp)
        {
            *at = at.wrapping_add_unsigned(call.pushed_args);
        }
        bases
    }
}

#[cfg(test)]
mod tests;
