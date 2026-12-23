//! Where the addresses of a function's frame are, statement by statement. The passes have
//! an analysis of their own, [`vlk_ir::ir::frame`]: with one for both, a fault in it would
//! pass the check.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use vlk_ir::ir::memory::NARROW_FRAME;
use vlk_ir::ir::{BinOp, Block, Call, Expr, RegRef, Stmt, StmtKind, cfg, visit};

/// The registers holding an address in the function's frame, each with how
/// far past the stack pointer's entry value it points.
pub type FrameBases = BTreeMap<u16, i64>;

/// How far past the stack pointer's entry value `value` points, when it is a
/// frame base plus or minus constants.
pub fn frame_offset(value: &Expr, bases: &FrameBases) -> Option<i64> {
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
pub fn assign_frame_base(bases: &mut FrameBases, dest: RegRef, value: &Expr) {
    match frame_offset(value, bases) {
        Some(offset) if dest.width == 64 => bases.insert(dest.index, offset),
        _ => bases.remove(&dest.index),
    };
}

/// Applies `stmt` to the frame bases; none when it uses a frame address other
/// than as the base of a load or store address or to set a whole register to
/// a frame base plus a constant, hands one to a callee, moves the stack
/// pointer other than by a constant, or is not modeled.
pub fn step_frame_bases(bases: &mut FrameBases, stmt: &Stmt, sp: u16) -> Option<()> {
    fn computes(expr: &Expr, bases: &FrameBases) -> bool {
        match expr {
            Expr::Reg { index, .. } => bases.contains_key(index),
            Expr::Load { addr, .. } => addresses(addr, bases),
            _ => visit::children(expr)
                .into_iter()
                .any(|child| computes(child, bases)),
        }
    }
    fn addresses(addr: &Expr, bases: &FrameBases) -> bool {
        frame_offset(addr, bases).is_none() && computes(addr, bases)
    }
    let escapes = match stmt {
        Stmt {
            kind: StmtKind::Unsupported { .. },
            ..
        } => true,
        // A callee reads the registers its convention names besides the
        // arguments.
        Stmt {
            kind: StmtKind::Call(_),
            ..
        } if stmt
            .unnamed_call_reads()
            .into_iter()
            .any(|register| bases.contains_key(&register)) =>
        {
            true
        }
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        } => (dest.width != 64 || frame_offset(value, bases).is_none()) && computes(value, bases),
        Stmt {
            kind: StmtKind::Store { addr, value, .. },
            ..
        } => addresses(addr, bases) || computes(value, bases),
        other => other
            .operands()
            .into_iter()
            .any(|operand| computes(operand, bases)),
    };
    if escapes {
        return None;
    }
    match stmt {
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        } => assign_frame_base(bases, *dest, value),
        other => visit::for_each_write(other, |register| {
            bases.remove(&register);
        }),
    }
    bases.contains_key(&sp).then_some(())
}

/// The frame bases on entry to each block, the stack pointer's among them,
/// when [`step_frame_bases`] follows every statement and every block is
/// reached along the edges from the entry with the stack pointer at one
/// place, a call's unwinding into one of `landing_pads` among the edges. A register that edges into a block leave holding different frame
/// addresses, or a frame address on some and none on others, is no base
/// there, and nothing may read it before it is written. No address outside
/// the frame bases then reaches the frame, as no other register and no
/// memory comes to hold one that is used.
pub fn frame_bases(
    blocks: &[Block],
    sp: u16,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<FrameBases>> {
    #[derive(Clone, PartialEq)]
    struct Followed {
        bases: FrameBases,
        mixed: BTreeSet<u16>,
    }
    let start = Followed {
        bases: FrameBases::from([(sp, 0)]),
        mixed: BTreeSet::new(),
    };
    let entries = follow(
        blocks,
        start,
        |state, _, stmt| {
            if !state.mixed.is_empty()
                && visit::statement_reads(stmt)
                    .iter()
                    .any(|register| state.mixed.contains(register))
            {
                return None;
            }
            visit::for_each_write(stmt, |register| {
                state.mixed.remove(&register);
            });
            step_frame_bases(&mut state.bases, stmt, sp)
        },
        |known, other| {
            (known.bases.get(&sp) == other.bases.get(&sp)).then(|| {
                let mut joined = Followed {
                    bases: FrameBases::new(),
                    mixed: known.mixed.union(&other.mixed).copied().collect(),
                };
                for (register, at) in known.bases.iter().chain(&other.bases) {
                    if known.bases.get(register) == other.bases.get(register) {
                        joined.bases.insert(*register, *at);
                    } else {
                        joined.mixed.insert(*register);
                    }
                }
                joined
            })
        },
        landing_pads,
        // A landing pad is entered with the stack pointer where it was at the call,
        // less the arguments pushed for it, and the bases in registers the convention
        // keeps for the caller, which unwinding restores. The others may still hold a
        // frame address or not, so nothing may read them before writing them.
        |state: &Followed, call| {
            let mut state = state.clone();
            if let StmtKind::Call(Call {
                pushed_args,
                convention,
                ..
            }) = &call.kind
            {
                let clobbered = convention.clobbered();
                let lost: Vec<u16> = state
                    .bases
                    .keys()
                    .copied()
                    .filter(|register| *register != sp && clobbered.contains(register))
                    .collect();
                for register in lost {
                    state.bases.remove(&register);
                    state.mixed.insert(register);
                }
                if let Some(at) = state.bases.get_mut(&sp) {
                    *at = at.wrapping_add_unsigned(*pushed_args);
                }
            }
            state
        },
    )?;
    entries
        .into_iter()
        .map(|entry| entry.map(|followed| followed.bases))
        .collect()
}

/// The frame bases before each statement of each block, where
/// [`frame_bases`] follows them.
pub fn statement_frame_bases(
    blocks: &[Block],
    sp: u16,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<Vec<Arc<FrameBases>>>> {
    let entries = frame_bases(blocks, sp, landing_pads)?;
    let statements = blocks
        .iter()
        .zip(entries)
        .map(|(block, bases)| {
            let mut bases = Arc::new(bases);
            block
                .stmts
                .iter()
                .map(|stmt| {
                    let before = bases.clone();
                    // Following every statement found the entries, so no address
                    // escapes, and most statements change no base.
                    match stmt {
                        Stmt {
                            kind: StmtKind::Assign { dest, value, .. },
                            ..
                        } => {
                            if bases.contains_key(&dest.index)
                                || frame_offset(value, &bases).is_some()
                            {
                                assign_frame_base(Arc::make_mut(&mut bases), *dest, value);
                            }
                        }
                        other => visit::for_each_write(other, |register| {
                            if bases.contains_key(&register) {
                                Arc::make_mut(&mut bases).remove(&register);
                            }
                        }),
                    }
                    before
                })
                .collect()
        })
        .collect();
    Some(statements)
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
    let entries = follow(
        blocks,
        start,
        |state, _, stmt| state.step(stmt, sp),
        |known, other| (known.bases.get(&sp) == other.bases.get(&sp)).then(|| known.join(other)),
        landing_pads,
        |state: &FrameAddresses, call| {
            let mut state = state.clone();
            if let StmtKind::Call(Call {
                pushed_args,
                convention,
                ..
            }) = &call.kind
            {
                for register in convention.clobbered() {
                    if *register != sp && (state.bases.remove(register).is_some() || state.escaped)
                    {
                        state.others.insert(*register);
                    }
                }
                if let Some(at) = state.bases.get_mut(&sp) {
                    *at = at.wrapping_add_unsigned(*pushed_args);
                }
            }
            state
        },
    )?;
    entries.into_iter().collect()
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
    let mut offsets: Vec<Vec<Option<i64>>> = blocks
        .iter()
        .map(|block| vec![None; block.stmts.len()])
        .collect();
    let step = |bases: &mut FrameBases, (block, position): (usize, usize), stmt: &Stmt| {
        offsets[block][position] = bases.get(&sp).copied();
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => assign_frame_base(bases, *dest, value),
            other => {
                for register in visit::statement_writes(other) {
                    bases.remove(&register);
                }
            }
        }
        bases.contains_key(&sp).then_some(())
    };
    let unwind = |bases: &FrameBases, call: &Stmt| {
        let mut bases = bases.clone();
        if let StmtKind::Call(Call { pushed_args, .. }) = &call.kind
            && let Some(at) = bases.get_mut(&sp)
        {
            *at = at.wrapping_add_unsigned(*pushed_args);
        }
        bases
    };
    let join = |known: &FrameBases, other: &FrameBases| {
        (known.get(&sp) == other.get(&sp)).then(|| {
            known
                .iter()
                .filter(|(register, at)| other.get(register) == Some(at))
                .map(|(register, at)| (*register, *at))
                .collect()
        })
    };
    follow(
        blocks,
        FrameBases::from([(sp, 0)]),
        step,
        join,
        landing_pads,
        unwind,
    )?;
    Some(offsets)
}

/// Follows a state along the edges from the entry block, `step` applying
/// each statement reached, which it is given with its block and position,
/// and `join` combining the states edges bring a block. A call other than a
/// tail call that unwinds into one of `landing_pads` brings it the state after
/// the call that `unwind` gives for the call. The
/// state on entry to each block; none in a block no edge reaches, and none
/// at all when `step` or `join` gives none.
fn follow<S: Clone + PartialEq>(
    blocks: &[Block],
    start: S,
    mut step: impl FnMut(&mut S, (usize, usize), &Stmt) -> Option<()>,
    join: impl Fn(&S, &S) -> Option<S>,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
    unwind: impl Fn(&S, &Stmt) -> S,
) -> Option<Vec<Option<S>>> {
    let index = cfg::index(blocks);
    let mut entries: Vec<Option<S>> = vec![None; blocks.len()];
    let mut pending = Vec::new();
    if !blocks.is_empty() {
        entries[0] = Some(start);
        pending.push(0);
    }
    while let Some(block) = pending.pop() {
        let mut state = entries[block].clone()?;
        let mut targets = Vec::new();
        let mut ended = false;
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            step(&mut state, (block, position), stmt)?;
            let mut branch = |target: u64| {
                if let Some(target) = index.get(&target) {
                    targets.push((*target, state.clone()));
                }
            };
            match stmt {
                Stmt {
                    kind: StmtKind::Brif { target, .. },
                    ..
                } => branch(*target),
                Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                } => {
                    branch(*target);
                    ended = true;
                }
                Stmt {
                    kind: StmtKind::Switch { cases, default, .. },
                    ..
                } => {
                    for (_, target) in cases {
                        branch(*target);
                    }
                    if let Some(target) = default {
                        branch(*target);
                    }
                    ended = true;
                }
                Stmt {
                    kind: StmtKind::Ret { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                }
                | Stmt {
                    kind: StmtKind::ExceptionReturn,
                    ..
                }
                | Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                } => ended = true,
                Stmt {
                    at,
                    kind: StmtKind::Call(Call { kind, .. }),
                } if !landing_pads.is_empty() && *kind != vlk_types::types::CallKind::Tail => {
                    for (pad, sites) in landing_pads {
                        if cfg::unwinds_into(blocks, block, *at, sites)
                            && let Some(pad) = index.get(pad)
                        {
                            targets.push((*pad, unwind(&state, stmt)));
                        }
                    }
                }
                _ => {}
            }
            if ended {
                break;
            }
        }
        if !ended && block + 1 < blocks.len() {
            targets.push((block + 1, state));
        }
        for (target, state) in targets {
            let joined = match &entries[target] {
                Some(known) => join(known, &state)?,
                None => state,
            };
            if entries[target].as_ref() != Some(&joined) {
                entries[target] = Some(joined);
                pending.push(target);
            }
        }
    }
    Some(entries)
}

#[cfg(test)]
mod tests;
