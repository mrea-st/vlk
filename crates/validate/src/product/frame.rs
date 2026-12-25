//! Where the addresses of a function's frame are, statement by statement. The passes have
//! an analysis of their own, [`vlk_ir::ir::frame`]: with one for both, a fault in it would
//! pass the check.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use vlk_arch::arch::RegisterIndex;

use super::walk::{Graph, Walk, Way, walk};
use vlk_ir::ir::memory::{CallReach, MayWrite, NARROW_FRAME, call_reach, may_write};
use vlk_ir::ir::{
    BinOp, Block, Call, Expr, MachineInstruction, RegRef, Stmt, StmtKind, cfg, visit,
};

/// The registers holding an address in the function's frame, each with how
/// far past the stack pointer's entry value it points.
pub type FrameBases = BTreeMap<RegisterIndex, i64>;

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
    sp: RegisterIndex,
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
/// holds one only in the slots told or once the frame escaped. The frame escapes where a
/// frame address is stored elsewhere, passed to a callee, or handed to a machine instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameAddresses {
    pub bases: FrameBases,
    /// Registers other than the bases that may hold a frame address.
    pub others: BTreeSet<RegisterIndex>,
    /// Where past the stack pointer's entry value the words lie that may hold one.
    pub slots: BTreeSet<i64>,
    /// The bytes that hold what was last stored there and is no frame address, by where past
    /// the stack pointer's entry value they start, and how many: only the function writes them
    /// until a callee may.
    pub clear: BTreeMap<i64, u8>,
    /// Whether memory and callees may hold a frame address.
    pub escaped: bool,
    /// Whether addresses are 32 bits wide.
    pub narrow: bool,
}

impl FrameAddresses {
    /// Nothing outside the function holds a frame address on entry.
    fn on_entry(sp: RegisterIndex, narrow: bool) -> Self {
        Self {
            bases: FrameBases::from([(sp, 0)]),
            others: BTreeSet::new(),
            slots: BTreeSet::new(),
            clear: BTreeMap::new(),
            escaped: false,
            narrow,
        }
    }

    /// Whether `value` is no frame address: it computes with no register that may
    /// hold one, and with no load once the frame escaped. A select is one of its two
    /// values, whatever its comparison reads.
    #[must_use]
    pub fn outside(&self, value: &Expr) -> bool {
        match value {
            Expr::Reg { index, .. } => {
                !self.bases.contains_key(index) && !self.others.contains(index)
            }
            Expr::Load { addr, width, .. } => {
                let read = self.offset(addr);
                read.is_some_and(|read| self.holds_clear(read, *width))
                    || !self.escaped
                        && match read {
                            Some(read) => !self.slots.iter().any(|&slot| {
                                slot < read + i64::from(*width) && read < slot + self.word()
                            }),
                            None => self.slots.is_empty() || self.outside(addr),
                        }
            }
            Expr::Select { then, els, .. } => self.outside(then) && self.outside(els),
            _ => visit::children(value)
                .into_iter()
                .all(|child| self.outside(child)),
        }
    }

    /// Whether the `width` bytes at `read` are among those of one entry of `clear`.
    fn holds_clear(&self, read: i64, width: u8) -> bool {
        self.clear
            .range(..=read)
            .next_back()
            .is_some_and(|(at, held)| read + i64::from(width) <= at + i64::from(*held))
    }

    /// Follows what the frame's bytes hold past a store of `value` to `width` bytes at `addr`.
    fn overwrite(&mut self, addr: &Expr, value: &Expr, width: u8) {
        let Some(at) = self.offset(addr) else {
            if !self.outside(addr) {
                self.clear.clear();
            }
            return;
        };
        let clear = self.outside(value);
        let end = at.saturating_add(i64::from(width));
        self.clear
            .retain(|other, held| other + i64::from(*held) <= at || end <= *other);
        // An address from elsewhere may reach the caller's bytes.
        if clear && end <= 0 {
            self.clear.insert(at, width);
        }
    }

    /// Forgets the bytes `stmt`, a call or a machine instruction, may write.
    fn overwritten(&mut self, stmt: &Stmt, sp: RegisterIndex) {
        if matches!(stmt.kind, StmtKind::Machine { .. })
            && matches!(may_write(stmt), MayWrite::Nothing)
        {
            return;
        }
        let from = match (stmt.call(), self.bases.get(&sp)) {
            (Some(call), Some(at)) if !self.escaped => {
                let past = |addr: &Expr| Some(self.offset(addr)? - at);
                match call_reach(stmt, call.convention, past) {
                    Some(CallReach::Stack { past, .. }) => at.checked_add(past),
                    _ => None,
                }
            }
            _ => None,
        };
        match from {
            Some(from) => self.clear.retain(|at, _| from <= *at),
            None => self.clear.clear(),
        }
    }

    /// How many bytes an address takes.
    fn word(&self) -> i64 {
        if self.narrow { 4 } else { 8 }
    }

    /// Whether a frame address is out of the function's hands once `stmt` stores `value` to
    /// `width` bytes at `addr`.
    fn stores(&mut self, addr: &Expr, value: &Expr, width: u8) -> bool {
        if self.outside(value) {
            return false;
        }
        let word = self.word();
        match self.offset(addr) {
            Some(slot) if i64::from(width) == word && slot + word <= 0 => {
                self.slots.insert(slot);
                false
            }
            _ => true,
        }
    }

    /// Whether the callee of `stmt` may read one of the slots: where it may take arguments
    /// from the stack that are not listed, or among those that are. A machine instruction
    /// that orders memory reads only where its operands point, as other threads do.
    fn passes(&self, stmt: &Stmt, sp: RegisterIndex) -> bool {
        if orders_memory(stmt) {
            return false;
        }
        let (Some(call), Some(at)) = (stmt.call(), self.bases.get(&sp)) else {
            return !self.slots.is_empty();
        };
        let past = |addr: &Expr| Some(self.offset(addr)? - at);
        match call_reach(stmt, call.convention, past) {
            Some(CallReach::Stack { past, .. }) if !call.may_pass_more() => {
                self.slots.iter().any(|slot| slot - at < past)
            }
            _ => !self.slots.is_empty(),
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
    pub fn step(&mut self, stmt: &Stmt, sp: RegisterIndex) -> Option<()> {
        match &stmt.kind {
            StmtKind::Unsupported { .. } => return None,
            StmtKind::Assign { dest, value, .. } => self.assign(*dest, value),
            StmtKind::Store { addr, value, width } => {
                self.escaped |= self.stores(addr, value, *width);
                self.overwrite(addr, value, *width);
            }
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
                    })
                    || self.passes(stmt, sp);
                self.overwritten(stmt, sp);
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
    fn step_taking(
        &mut self,
        stmt: &Stmt,
        sp: RegisterIndex,
        taken: &BTreeMap<u64, i64>,
    ) -> Option<()> {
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
    pub fn kept_past(&self, stmt: &Stmt, sp: RegisterIndex) -> bool {
        let mut after = self.clone();
        after.step(stmt, sp).is_some() && !after.escaped
    }

    /// Forgets what a call of `convention` leaves in no landing pad it unwinds into: the
    /// unwinder restores only the registers the convention keeps.
    pub fn unwind(&mut self, convention: vlk_types::types::Convention, sp: RegisterIndex) {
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
            slots: self.slots.union(&other.slots).copied().collect(),
            clear: self
                .clear
                .iter()
                .filter(|(at, held)| other.clear.get(at) == Some(held))
                .map(|(at, held)| (*at, *held))
                .collect(),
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
pub fn frame_addresses(
    blocks: &[Block],
    sp: RegisterIndex,
    narrow: bool,
) -> Option<Vec<FrameAddresses>> {
    unwound_frame_addresses(blocks, sp, narrow, &[])
}

/// [`frame_addresses`], with a call's unwinding into one of `landing_pads` among the
/// edges. A landing pad is entered with the stack pointer where it was at the call, less
/// the arguments pushed for it, and the registers the convention keeps; the others may
/// hold a frame address where one held one or the frame escaped.
pub fn unwound_frame_addresses(
    blocks: &[Block],
    sp: RegisterIndex,
    narrow: bool,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<FrameAddresses>> {
    throughout(
        blocks,
        sp,
        partly_followed(blocks, sp, narrow, landing_pads)?,
    )
}

/// `entries` of [`partly_followed`], where every statement is followed. A return of a
/// constant uses neither the stack pointer nor the frame, wherever the ways that meet there
/// leave them, as where a function returns early past the frame it sets up.
pub fn throughout(
    blocks: &[Block],
    sp: RegisterIndex,
    entries: Vec<Option<FrameAddresses>>,
) -> Option<Vec<FrameAddresses>> {
    let start = FrameAddresses::on_entry(sp, entries.first()?.as_ref()?.narrow);
    let entries: Vec<FrameAddresses> = blocks
        .iter()
        .zip(entries)
        .map(|(block, entry)| entry.or_else(|| returns_constant(block).then(|| start.clone())))
        .collect::<Option<_>>()?;
    blocks
        .iter()
        .zip(entries.clone())
        .all(|(block, mut state)| {
            let mut stmts = block.stmts.iter();
            stmts.all(|stmt| state.step(stmt, sp).is_some())
        })
        .then_some(entries)
}

fn returns_constant(block: &Block) -> bool {
    matches!(&block.stmts[..], [stmt] if matches!(&stmt.kind, StmtKind::Ret { .. })
        && visit::statement_reads(stmt).is_empty()
        && visit::statement_loads(stmt).is_empty())
}

/// The same for the blocks up to where the stack pointer is lost: none for one that a way
/// enters past a statement not followed, or that ways enter with the stack pointer at
/// different places, or that no way from the function's start enters; and none at all where
/// a block may go anywhere past that.
pub fn partly_followed(
    blocks: &[Block],
    sp: RegisterIndex,
    narrow: bool,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<Option<FrameAddresses>>> {
    let index = cfg::index(blocks);
    let graph = Graph {
        blocks,
        landing_pads,
        index: &index,
    };
    let start = FrameAddresses::on_entry(sp, narrow);
    let mut walked = Addresses { sp, taken: None };
    let Ok(mut entries) = walk(&mut walked, graph, (0, 0), Some(start.clone()));
    // A trap after a call that does not return does the same whatever it is entered with.
    for (block, entry) in blocks.iter().zip(&mut entries) {
        if entry.is_none()
            && matches!(
                block.stmts[..],
                [Stmt {
                    kind: StmtKind::Trap(_),
                    ..
                }]
            )
        {
            *entry = Some(Some(start.clone()));
        }
    }
    // What runs a block that no way enters is not known, nor then what it leaves behind.
    let graph = cfg::Cfg::open(blocks, landing_pads);
    let mut unreached: Vec<usize> = (0..blocks.len())
        .filter(|&block| entries[block].is_none())
        .collect();
    while let Some(block) = unreached.pop() {
        entries[block] = Some(None);
        for &next in &graph.successors[block] {
            if entries.get(next)?.as_ref().is_some_and(Option::is_some) {
                unreached.push(next);
            }
        }
    }
    Some(entries.into_iter().map(Option::flatten).collect())
}

/// What is held of the frame before each statement of a function that takes its stack
/// pointer from elsewhere than its frame, as to run a callee on another stack. `taken` gives
/// by instruction how far from the stack pointer on entry the function has it again. Any
/// other stack pointer it takes may be a frame address at no known place, and where ways
/// that bring different ones meet, so is that one. None where the stack pointer is
/// followed throughout.
pub(super) fn switched_frame(
    blocks: &[Block],
    sp: RegisterIndex,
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
    let start = Some(FrameAddresses::on_entry(sp, narrow));
    let Ok(entries) = walk(&mut addresses, graph, (0, 0), start);
    let states: Vec<Vec<FrameAddresses>> = blocks
        .iter()
        .zip(entries)
        .map(|(block, entry)| {
            let mut state = entry??;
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
    sp: RegisterIndex,
    /// Where stack pointers from elsewhere than the frame are followed, what [`switched_frame`]
    /// knows of them.
    taken: Option<&'a BTreeMap<u64, i64>>,
}

impl Walk for Addresses<'_> {
    /// None where the function is not followed.
    type State = Option<FrameAddresses>;
    type Stop = Infallible;

    fn step(
        &mut self,
        state: &mut Self::State,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Infallible> {
        let followed = state.as_mut().and_then(|state| match self.taken {
            Some(taken) => state.step_taking(stmt, self.sp, taken),
            None => state.step(stmt, self.sp),
        });
        if followed.is_none() {
            *state = None;
        }
        Ok(Way::On)
    }

    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Infallible> {
        let (Some(known), Some(other)) = (known, other) else {
            return Ok(None);
        };
        let lost = self.taken.is_none() && known.bases.get(&self.sp) != other.bases.get(&self.sp);
        Ok((!lost).then(|| known.join(other)))
    }

    fn unwind(&self, _: &Self::State, after: &Self::State, call: &Stmt) -> Self::State {
        let mut state = after.clone()?;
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
        Some(state)
    }
}

/// The call `old` as the rewritten one names what it passes in registers: one callee is handed
/// the same addresses whichever side says so. None where that tells nothing more.
pub(super) fn named(old: &Stmt, new: &Stmt) -> Option<Stmt> {
    let (call, new) = (old.call()?, new.call()?);
    let register = |index: &RegisterIndex| Expr::reg(*index, 64);
    let mut args = new.args.clone().filter(|_| call.args.is_none());
    if let (Some(args), Some(closure), None) = (&mut args, &call.closure, &new.closure) {
        args.remove(args.iter().rposition(|arg| arg == closure)?);
    }
    let closure = new.closure.as_ref().filter(|_| call.closure.is_none());
    if args.is_none() && closure.is_none() {
        return None;
    }
    let convention = call.convention;
    let args = match args {
        Some(args) if args.len() > convention.arguments().len() => return None,
        Some(args) => Some(
            convention
                .arguments()
                .iter()
                .take(args.len())
                .map(register)
                .collect(),
        ),
        None => call.args.clone(),
    };
    let closure = match closure {
        Some(_) => convention.closure().as_ref().map(register),
        None => call.closure.clone(),
    };
    Some(Stmt {
        at: old.at,
        kind: StmtKind::Call(Call {
            args,
            closure,
            undecided: new.undecided,
            ..call.clone()
        }),
    })
}

/// `before` with each call as [`named`] has it beside its own in `after`.
pub fn with_named_calls<'a>(before: &'a [Block], after: &[Block]) -> std::borrow::Cow<'a, [Block]> {
    let mut blocks = std::borrow::Cow::Borrowed(before);
    for (index, (old, new)) in before.iter().zip(after).enumerate() {
        for (position, stmt) in old.stmts.iter().enumerate() {
            let same = |other: &&Stmt| stmt.at.is_some() && other.at == stmt.at;
            let named = stmt.call().and_then(|_| {
                let mut paired = new.stmts.iter().filter(same);
                named(stmt, paired.find(|other| other.call().is_some())?)
            });
            if let Some(named) = named {
                blocks.to_mut()[index].stmts[position] = named;
            }
        }
    }
    blocks
}

/// Whether no statement lets a frame address escape, where [`frame_addresses`] follows
/// the function: the frame bases are its only frame addresses, and no callee is handed one.
/// `narrow` is whether addresses are 32 bits wide.
pub fn frame_kept(blocks: &[Block], sp: RegisterIndex, narrow: bool) -> bool {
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
pub fn private_first(
    blocks: &[Block],
    entries: &[Option<FrameAddresses>],
    sp: RegisterIndex,
) -> bool {
    blocks.iter().zip(entries).any(|(block, entry)| {
        let Some(mut state) = entry.clone() else {
            return false;
        };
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
    sp: RegisterIndex,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Option<Vec<Vec<Option<i64>>>> {
    let (found, _) = StackOffsets::of(blocks, sp, landing_pads);
    (!found.lost).then_some(found.offsets)
}

/// How far each block finds the stack pointer from its value on entry, as [`stack_offsets`]
/// has it, up to where it is lost: none for a block that a way enters past such a statement
/// or that ways enter with the stack pointer at different places.
pub fn stack_entries(
    blocks: &[Block],
    sp: RegisterIndex,
    landing_pads: &[(u64, Vec<(u64, u64)>)],
) -> Vec<Option<i64>> {
    let (_, entries) = StackOffsets::of(blocks, sp, landing_pads);
    entries
        .into_iter()
        .map(|bases| bases??.get(&sp).copied())
        .collect()
}

struct StackOffsets {
    sp: RegisterIndex,
    offsets: Vec<Vec<Option<i64>>>,
    /// Whether a statement is reached with the stack pointer at no known place, or leaves
    /// it at none.
    lost: bool,
}

impl StackOffsets {
    fn of(
        blocks: &[Block],
        sp: RegisterIndex,
        landing_pads: &[(u64, Vec<(u64, u64)>)],
    ) -> (Self, Vec<Option<Option<FrameBases>>>) {
        let mut found = Self {
            sp,
            offsets: blocks
                .iter()
                .map(|block| vec![None; block.stmts.len()])
                .collect(),
            lost: false,
        };
        let index = cfg::index(blocks);
        let graph = Graph {
            blocks,
            landing_pads,
            index: &index,
        };
        let start = Some(FrameBases::from([(sp, 0)]));
        let Ok(entries) = walk(&mut found, graph, (0, 0), start);
        (found, entries)
    }
}

impl Walk for StackOffsets {
    /// None where the stack pointer is lost.
    type State = Option<FrameBases>;
    type Stop = Infallible;

    fn step(
        &mut self,
        state: &mut Self::State,
        (block, position): (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Infallible> {
        if let Some(bases) = state {
            self.offsets[block][position] = bases.get(&self.sp).copied();
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => assign_frame_base(bases, *dest, value),
                _ => visit::for_each_write(stmt, |register| {
                    bases.remove(&register);
                }),
            }
        }
        state.take_if(|bases| !bases.contains_key(&self.sp));
        self.lost |= state.is_none();
        Ok(Way::On)
    }

    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Infallible> {
        let (Some(known), Some(other)) = (known, other) else {
            return Ok(None);
        };
        if known.get(&self.sp) != other.get(&self.sp) {
            return Ok(None);
        }
        Ok(Some(
            known
                .iter()
                .filter(|(register, at)| other.get(register) == Some(at))
                .map(|(register, at)| (*register, *at))
                .collect(),
        ))
    }

    fn unwind(&self, _: &Self::State, after: &Self::State, call: &Stmt) -> Self::State {
        let mut bases = after.clone()?;
        if let Some(call) = call.call()
            && let Some(at) = bases.get_mut(&self.sp)
        {
            *at = at.wrapping_add_unsigned(call.pushed_args);
        }
        Some(bases)
    }
}

#[cfg(test)]
mod tests;
