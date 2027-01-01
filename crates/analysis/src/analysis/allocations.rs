//! Stack memory whose size is known only as the function runs, as `alloca` and arrays of
//! variable length take it.
//!
//! Such code lowers the stack pointer by what it computes and works on from there. Read as
//! it stands, nothing after that is a known place of the frame. The stack pointer here stays
//! where it was instead, and the memory is what [`MachineInstruction::Allocate`] gives. What
//! the code counts from the lowered stack pointer is one of two things: the arguments that
//! calls take on the stack, which lie lowest, and the memory, which starts past the room for
//! them.

use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::{RegisterIndex, pointer_bytes, stack_pointer};
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, JumpEnds, Place};
use vlk_ir::ir::frame::{Address, Base, Frame, State};
use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::visit::{
    children, children_mut, for_each_read, for_each_write, loads, reads_register,
    statement_reads_register, statement_registers, statement_writes_register, substitute_values,
    unmasked,
};
use vlk_ir::ir::{
    BinOp, Block, Cond, Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind, semantics,
};

pub(super) fn recover(ir: &mut FunctionIr) {
    let sp = stack_pointer(ir.isa);
    let lowers = lowers_by_unknown(&ir.code.blocks, sp);
    if !lowers && (!loaded(&ir.code.blocks, sp) || known(ir, sp)) {
        return;
    }
    let before = ir.clone();
    set_at_once(&mut ir.code.blocks, sp);
    join_probes(ir, sp);
    let ends = join_probe_loops(ir, sp);
    let edits = Finder::new(ir, sp, ends).edits(&Frame::of(ir), ir);
    let Some(edits) = edits else {
        *ir = before;
        return;
    };
    for (place, stmts) in edits.into_iter().rev() {
        let block = &mut ir.code.blocks[place.block].stmts;
        block.splice(place.position..=place.position, stmts);
    }
    if restore_saved(ir, sp) && known(ir, sp) {
        join_ways(&mut ir.code.blocks);
        // The loops that were joined.
        let entered = Cfg::of(ir);
        let mut index = 0;
        ir.code.blocks.retain(|block| {
            let left = index == 0
                || !entered.predecessors[index].is_empty()
                || !matches!(
                    &block.stmts[..],
                    [Stmt {
                        kind: StmtKind::Br { .. },
                        ..
                    }]
                );
            index += 1;
            left
        });
    } else {
        *ir = before;
    }
}

/// Whether each statement that reads the stack pointer is known to find it at one place.
fn known(ir: &FunctionIr, sp: RegisterIndex) -> bool {
    let mut known = true;
    Frame::of(ir).visit(&ir.code.blocks, |state, _, stmt| {
        known &= state.displacement().is_some() || !statement_reads_register(stmt, sp);
    });
    known
}

/// Whether the code loads the stack pointer from somewhere.
fn loaded(blocks: &[Block], sp: RegisterIndex) -> bool {
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    stmts.any(
        |stmt| matches!(set_register(stmt), Some((register, Expr::Load { .. })) if register == sp),
    )
}

/// Without the statements that only touched the memory, both ways of a branch may lead to the
/// same place.
fn join_ways(blocks: &mut [Block]) {
    let ends = JumpEnds::new(blocks, &vlk_ir::ir::cfg::index(blocks));
    for index in 1..blocks.len() {
        let next = ends.of(blocks[index].start);
        if let Some(last) = blocks[index - 1].stmts.last_mut()
            && matches!(last.kind, StmtKind::Brif { target, .. } if ends.of(target) == next)
        {
            last.kind = Stmt::branch(next).kind;
        }
    }
}

/// Has each statement that reads the stack pointer back from the slot it was saved in move it
/// by what it is away from there; tells whether every one is known.
fn restore_saved(ir: &mut FunctionIr, sp: RegisterIndex) -> bool {
    let bytes = pointer_bytes(ir.isa);
    let mut restored = Vec::new();
    Frame::of(ir).visit(&ir.code.blocks, |state, place, stmt| {
        if let StmtKind::Assign {
            dest,
            value: Expr::Load { addr, width, .. },
            ..
        } = &stmt.kind
            && dest.index == sp
            && *width == bytes
        {
            restored.push((place, state.value(addr).stack()));
        }
    });
    if restored.is_empty() {
        return true;
    }
    // Where a slot is told may depend on what was restored before: the code ends at those not
    // told yet. What all are told in the end has to hold for the whole code.
    let mut moves = vec![None; restored.len()];
    loop {
        let mut told_so_far = ir.clone();
        for ((place, _), by) in restored.iter().zip(&moves).rev() {
            let stmts = &mut told_so_far.code.blocks[place.block].stmts;
            match by {
                Some(by) => {
                    let by = Expr::number(*by as u64);
                    let moved = Expr::op(BinOp::Add, bytes * 8, Expr::reg(sp, bytes * 8), by);
                    stmts[place.position].kind = Stmt::assign(RegRef::new(sp, 64), moved).kind;
                }
                None => {
                    stmts.truncate(place.position);
                    stmts.push(Stmt::ret(Expr::number(0)));
                }
            }
        }
        let told = moves_told(&told_so_far, &restored);
        if moves.iter().all(Option::is_some) {
            *ir = told_so_far;
            drop_saves(ir, &restored);
            return told == moves;
        }
        let known = |moves: &[Option<i64>]| moves.iter().flatten().count();
        let next: Vec<_> = moves
            .iter()
            .zip(told)
            .map(|(old, new)| old.or(new))
            .collect();
        if known(&next) == known(&moves) {
            return false;
        }
        moves = next;
    }
}

/// Takes out what stored the stack pointer in the slots that `restored` loaded it from, where
/// nothing else loads from them but into a register that is not read.
fn drop_saves(ir: &mut FunctionIr, restored: &[(Place, Option<i64>)]) {
    let bytes = i64::from(pointer_bytes(ir.isa));
    let mut slots: BTreeSet<i64> = restored.iter().filter_map(|(_, slot)| *slot).collect();
    let cfg = Cfg::of(ir);
    let blocks = &ir.code.blocks;
    let mut touched = Vec::new();
    Frame::of(ir).visit(blocks, |state, place, stmt| {
        if let Some((register, Expr::Load { addr, width, .. })) = set_register(stmt)
            && let Some(slot) = state.value(addr).stack()
            && slots.contains(&slot)
            && i64::from(*width) == bytes
            && !read_after(blocks, &cfg, place, register, true)
        {
            touched.push((place, slot));
            return;
        }
        for (addr, width) in stmt.operands().into_iter().flat_map(loads) {
            if let Some(at) = state.value(addr).stack() {
                slots.retain(|slot| at + i64::from(width) <= *slot || slot + bytes <= at);
            }
        }
        if let StmtKind::Store { addr, value, .. } = &stmt.kind
            && state.value(value).stack().is_some()
        {
            touched.extend(state.value(addr).stack().map(|slot| (place, slot)));
        }
    });
    for (place, slot) in touched.into_iter().rev() {
        if slots.contains(&slot) {
            ir.code.blocks[place.block].stmts.remove(place.position);
        }
    }
}

/// By how much each of the statements at `restored` has to move the stack pointer for it to be
/// where the slot beside it has it saved.
fn moves_told(ir: &FunctionIr, restored: &[(Place, Option<i64>)]) -> Vec<Option<i64>> {
    // By slot and block: where in the block something is stored there, and what.
    type Stores = Vec<(usize, Option<i64>)>;
    let mut saved: FxHashMap<(i64, usize), Stores> = FxHashMap::default();
    let mut at = BTreeMap::new();
    let wanted: BTreeSet<Place> = restored.iter().map(|(place, _)| *place).collect();
    let blocks = &ir.code.blocks;
    Frame::of(ir).visit(blocks, |state, place, stmt| {
        if let StmtKind::Store { addr, value, .. } = &stmt.kind
            && let Some(slot) = state.value(addr).stack()
        {
            let stores = saved.entry((slot, place.block)).or_default();
            stores.push((place.position, state.value(value).stack()));
        }
        if wanted.contains(&place) {
            at.insert(place, state.displacement());
        }
    });
    let predecessors = &Cfg::of(ir).predecessors;
    // What the slot holds at `place`: what every way there stored to it last.
    let held = |place: Place, slot: i64| {
        let mut seen = vec![false; blocks.len()];
        let mut ways = vec![(place.block, place.position)];
        let mut held = None;
        while let Some((block, before)) = ways.pop() {
            let stores = saved.get(&(slot, block)).map_or(&[][..], Vec::as_slice);
            if let Some((_, value)) = stores.iter().rfind(|(position, _)| *position < before) {
                let value = (*value)?;
                if held.is_some_and(|held| held != value) {
                    return None;
                }
                held = Some(value);
                continue;
            }
            if block == 0 {
                return None;
            }
            for from in &predecessors[block] {
                if !std::mem::replace(&mut seen[*from], true) {
                    ways.push((*from, usize::MAX));
                }
            }
        }
        held
    };
    let told = restored.iter().map(|(place, slot)| {
        let to = held(*place, (*slot)?)?;
        Some(to - at.get(place).copied()??)
    });
    told.collect()
}

/// A page of the stack may be touched by an instruction that changes nothing of it, which reads
/// into a register of its own. Has the store read what it stores.
fn join_probes(ir: &mut FunctionIr, sp: RegisterIndex) {
    let cfg = Cfg::of(ir);
    let blocks = &mut ir.code.blocks;
    for block in 0..blocks.len() {
        for position in (1..blocks[block].stmts.len()).rev() {
            // Fewer statements follow where some were removed.
            let Some((before, [stored, ..])) = blocks[block].stmts.split_at_checked(position)
            else {
                continue;
            };
            let StmtKind::Store {
                addr,
                value: Expr::Reg { index, .. },
                width,
                ..
            } = &stored.kind
            else {
                continue;
            };
            // What else is set in between is what the instruction tells of its result.
            let mut sets = (before.iter().rev())
                .map_while(set_register)
                .take_while(|(register, _)| !reads_register(addr, *register))
                .enumerate();
            let Some((between, (_, held))) = sets.find(|(_, (register, _))| register == index)
            else {
                continue;
            };
            let joined = Stmt::store(addr.clone(), held.clone(), *width);
            if !probes(&joined, sp) {
                continue;
            }
            blocks[block].stmts[position].kind = joined.kind;
            for position in (position - between - 1..position).rev() {
                let place = Place { block, position };
                if let Some((register, _)) = set_register(&blocks[block].stmts[position])
                    && !read_after(blocks, &cfg, place, register, true)
                {
                    blocks[block].stmts.remove(position);
                }
            }
        }
    }
}

/// The register `stmt` sets, and to what.
fn set_register(stmt: &Stmt) -> Option<(RegisterIndex, &Expr)> {
    match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => Some((dest.index, value)),
        _ => None,
    }
}

/// Memory of more than a page may be taken page by page, touching each, until the stack
/// pointer is at a register: `while (sp != end) sp -= page`. Takes it at once, and tells these
/// registers.
fn join_probe_loops(ir: &mut FunctionIr, sp: RegisterIndex) -> FxHashSet<RegisterIndex> {
    let cfg = Cfg::of(ir);
    let blocks = &mut ir.code.blocks;
    let mut entered: FxHashMap<u64, usize> = FxHashMap::default();
    for to in blocks.iter().flat_map(|block| &block.stmts) {
        for to in to.targets() {
            *entered.entry(*to).or_default() += 1;
        }
    }
    let only_lowers = |body: &[Stmt], end| {
        body.iter().all(|stmt| match set_register(stmt) {
            Some((register, value)) => {
                register == sp && moves_on(sp, value) && !reads_register(value, end)
            }
            None => probes(stmt, sp) || clears(stmt, sp).is_some(),
        })
    };
    let mut joined = Vec::new();
    let mut ends = FxHashSet::default();
    for index in (1..blocks.len()).rev() {
        let (first, body) = (&blocks[index - 1], &blocks[index]);
        let (Some(before), Some((last, lowers))) = (first.stmts.last(), body.stmts.split_last())
        else {
            continue;
        };
        let Some((end, past)) = reaches(before, Cond::Eq, sp) else {
            continue;
        };
        // The loop starts with the comparison or repeats it at its end.
        let repeats = reaches(last, Cond::Ne, sp) == Some((end, body.start))
            && entered.get(&body.start) == Some(&1);
        let starts = first.stmts.len() == 1
            && !entered.contains_key(&body.start)
            && matches!(&last.kind, StmtKind::Br { target, .. } if *target == first.start);
        if !only_lowers(lowers, end) || !(repeats || starts) {
            continue;
        }
        let at = before.at;
        // Nothing leads to the body any more.
        blocks[index].stmts = vec![Stmt::branch(past)];
        let taken = Stmt::assign(RegRef::new(sp, 64), Expr::reg(end, 64));
        let taken = Stmt { at, ..taken };
        blocks[index - 1].stmts.pop();
        // A comparison that only the loop led back to goes with the code before it.
        let into = match index.checked_sub(2) {
            Some(before)
                if starts
                    && entered.get(&blocks[index - 1].start) == Some(&1)
                    && cfg.branches(before) == [index - 1] =>
            {
                before
            }
            _ => index - 1,
        };
        blocks[into].stmts.push(taken);
        blocks[index - 1].stmts.push(Stmt::branch(past));
        joined.push(past);
        ends.insert(end);
    }
    for past in joined {
        drop_last_clears(blocks, past, sp);
    }
    ends
}

/// How far past the stack pointer `stmt` stores zero.
fn clears(stmt: &Stmt, sp: RegisterIndex) -> Option<i64> {
    match &stmt.kind {
        StmtKind::Store {
            addr,
            value: Expr::Const(0, _),
            ..
        } if moves_on(sp, addr) => Some(split_offset(addr).1),
        _ => None,
    }
}

/// What a loop leaves of the memory, less than a page, is touched by storing zero at its start
/// and, if it reaches as far as `(rest >= far)`, at `far` as well. Takes the stores out of
/// the block at `past`, which follows such a loop.
fn drop_last_clears(blocks: &mut [Block], past: u64, sp: RegisterIndex) {
    let Some(index) = blocks.iter().position(|block| block.start == past) else {
        return;
    };
    let [.., lowered, clear, last] = &blocks[index].stmts[..] else {
        return;
    };
    let (Some((to, _)), Some(0), StmtKind::Brif { rhs, target, .. }) =
        (set_register(lowered), clears(clear, sp), &last.kind)
    else {
        return;
    };
    let next = blocks.get(index + 1).map(|block| block.start);
    let far = blocks.iter().position(|block| {
        (block.start == *target || Some(block.start) == next)
            && block.stmts.first().and_then(|stmt| clears(stmt, sp))
                == rhs.known_bits().map(|far| far as i64)
            && matches!(
                &block.stmts[1..],
                [] | [Stmt {
                    kind: StmtKind::Br { .. },
                    ..
                }]
            )
    });
    let Some(far) = far.filter(|_| to == sp) else {
        return;
    };
    let position = blocks[index].stmts.len() - 2;
    blocks[index].stmts.remove(position);
    blocks[far].stmts.remove(0);
}

/// Has the stack pointer set where the register it is set to is, or to what that register was
/// read from.
fn set_at_once(blocks: &mut [Block], sp: RegisterIndex) {
    for block in blocks {
        for position in 1..block.stmts.len() {
            let Some((register, Expr::Reg { index: from, .. })) =
                set_register(&block.stmts[position])
            else {
                continue;
            };
            let from = *from;
            if register != sp || from == sp {
                continue;
            }
            let Some(set) = (block.stmts[..position].iter())
                .rposition(|stmt| statement_writes_register(stmt, from))
            else {
                continue;
            };
            let Some((_, value)) = set_register(&block.stmts[set]) else {
                continue;
            };
            let value = value.clone();
            let between = &block.stmts[set + 1..position];
            if let Expr::Load { .. } = value {
                let changes = |stmt: &Stmt| {
                    set_register(stmt).is_none_or(|(to, _)| to == sp || reads_register(&value, to))
                };
                if !between.iter().any(changes) && !reads_register(&value, from) {
                    let kind = Stmt::assign(RegRef::new(sp, 64), value).kind;
                    block.stmts[position].kind = kind;
                }
            } else if !(between.iter()).any(|stmt| {
                statement_reads_register(stmt, sp) || statement_writes_register(stmt, sp)
            }) {
                block.stmts[set + 1..=position].rotate_right(1);
            }
        }
    }
}

/// The register that `stmt` compares the stack pointer with, and where it goes if `wanted`
/// holds of them.
fn reaches(stmt: &Stmt, wanted: Cond, sp: RegisterIndex) -> Option<(RegisterIndex, u64)> {
    match &stmt.kind {
        StmtKind::Brif {
            cond,
            lhs: Expr::Reg { index: lhs, .. },
            rhs: Expr::Reg { index: rhs, .. },
            target,
            ..
        } if *cond == wanted && (*lhs == sp) != (*rhs == sp) => {
            Some((if *lhs == sp { *rhs } else { *lhs }, *target))
        }
        _ => None,
    }
}

/// Whether `value` is the stack pointer and a constant.
fn moves_on(sp: RegisterIndex, value: &Expr) -> bool {
    let is_stack_pointer =
        |expr: &Expr| matches!(unmasked(expr, 32), Expr::Reg { index, .. } if *index == sp);
    match unmasked(value, 32) {
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } => is_stack_pointer(lhs) && matches!(**rhs, Expr::Const(..)),
        value => is_stack_pointer(value),
    }
}

/// Whether `stmt` touches a page of the stack and changes nothing: it stores what is there.
fn probes(stmt: &Stmt, sp: RegisterIndex) -> bool {
    match &stmt.kind {
        StmtKind::Store {
            addr,
            value:
                Expr::Load {
                    addr: from,
                    width: read,
                    ..
                },
            width,
            ..
        } => addr == from.as_ref() && width == read && reads_register(addr, sp),
        _ => false,
    }
}

/// Whether a statement may lower the stack pointer by an amount that is not a constant.
fn lowers_by_unknown(blocks: &[Block], sp: RegisterIndex) -> bool {
    let assigned = |wanted: RegisterIndex| {
        let stmts = blocks.iter().flat_map(|block| &block.stmts);
        stmts.filter_map(move |stmt| match &stmt.kind {
            StmtKind::Assign { dest, value, .. } if dest.index == wanted => Some(value),
            _ => None,
        })
    };
    let mut ends = (blocks.iter().filter_map(|block| block.stmts.last()))
        .filter_map(|last| reaches(last, Cond::Eq, sp));
    ends.any(|(end, _)| assigned(end).any(subtracts))
        || assigned(sp).any(|value| match value {
            Expr::Reg { index, .. } => *index != sp && assigned(*index).any(subtracts),
            value => subtracts(value),
        })
}

/// Whether `expr` takes something that is not a constant from something else.
pub(super) fn subtracts(expr: &Expr) -> bool {
    match expr {
        Expr::Bin {
            op: BinOp::Sub,
            rhs,
            ..
        } if !matches!(rhs.as_ref(), Expr::Const(..)) => true,
        Expr::Bin { lhs, rhs, .. } => subtracts(lhs) || subtracts(rhs),
        _ => false,
    }
}

/// What `value` of `width` bits rounds down, and to which multiple.
fn rounds_down(value: &Expr, width: u8) -> Option<(&Expr, u64)> {
    let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    let unused = 64 - u32::from(width);
    let multiple = (rhs.known_bits()? << unused).wrapping_neg() >> unused;
    (multiple > 1 && multiple.is_power_of_two()).then_some((lhs, multiple))
}

/// What is counted from the stack pointer that one statement lowered.
#[derive(Default)]
struct Uses {
    /// How far past it the values are that the code takes, but as the stack pointer.
    values: BTreeSet<i64>,
    /// Whether memory past it is accessed by its name.
    accessed: bool,
    /// The sites that lower it further, and how far past it.
    continued: BTreeSet<(Place, i64)>,
    /// The multiples that addresses counted from it are rounded down to.
    multiples: BTreeSet<i64>,
}

/// How many bytes of arguments lie below the memory of each site, and the sites that only
/// take a part of what the one they are listed at takes.
struct Sites {
    rooms: BTreeMap<Place, i64>,
    parts: BTreeMap<Place, Place>,
}

/// A statement that lowers the stack pointer by what is not known.
struct Site {
    place: Place,
    /// The register with the new stack pointer, where one goes on being used.
    from: Option<RegisterIndex>,
    memory: RegisterIndex,
    /// By how much it lowers it, where the code computes just that.
    amount: Option<Expr>,
}

/// What a register holds that has a place in the frame less what is not known.
struct Lowered {
    /// Whether another value was made from it.
    shared: bool,
    /// How it is less than the stack pointer, where the code computes just that.
    set: Option<Set>,
    /// The statements that computed it.
    made: Vec<Place>,
}

/// The statement that computed the stack pointer less a value, and the multiple that was
/// rounded down to.
#[derive(Clone, Copy)]
struct Set {
    place: Place,
    multiple: u64,
}

struct Finder {
    sp: RegisterIndex,
    width: u8,
    /// The multiple compilers keep the stack pointer at.
    multiple: i64,
    fresh: std::vec::IntoIter<RegisterIndex>,
    sites: BTreeMap<Place, Site>,
    uses: BTreeMap<Place, Uses>,
    /// Registers that only served to compare the stack pointer with.
    ends: FxHashSet<RegisterIndex>,
    /// The values that statements take from the stack pointer, and the registers for them.
    amounts: BTreeMap<Place, (RegisterIndex, Expr)>,
    /// The statements that computed a new stack pointer in another register, which only then
    /// told how much was taken.
    replaced: BTreeSet<Place>,
    /// Whether each block may be entered with the stack pointer where no site lowered it.
    /// What is counted from it then, though it is not known, is no memory of a site.
    unlowered: Vec<bool>,
}

impl Finder {
    fn new(ir: &FunctionIr, sp: RegisterIndex, ends: FxHashSet<RegisterIndex>) -> Self {
        let mut used = FxHashSet::default();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            let (written, read) = statement_registers(stmt);
            used.extend(written.iter());
            used.extend(read);
        }
        let fresh = (vlk_ir::ir::VARIABLE_BASE..vlk_ir::ir::VALUE_BASE)
            .filter(|register| !used.contains(register))
            .take(64)
            .collect::<Vec<_>>();
        Self {
            sp,
            width: pointer_bytes(ir.isa) * 8,
            multiple: if ir.isa == Isa::Arm32 { 8 } else { 16 },
            fresh: fresh.into_iter(),
            sites: BTreeMap::new(),
            uses: BTreeMap::new(),
            ends,
            amounts: BTreeMap::new(),
            replaced: BTreeSet::new(),
            unlowered: vec![false; ir.code.blocks.len()],
        }
    }

    /// Whether the stack pointer may be where no site lowered it after `stmt`, if it may
    /// `before`.
    fn stays_unlowered(&self, before: bool, place: Place, stmt: &Stmt) -> bool {
        match &stmt.kind {
            _ if self.sites.contains_key(&place) => false,
            StmtKind::Assign { dest, value, .. } if dest.index == self.sp => {
                before || !moves_on(self.sp, value)
            }
            _ => before,
        }
    }

    fn find_unlowered(&mut self, blocks: &[Block], cfg: &Cfg) {
        let mut entered = vec![0];
        while let Some(block) = entered.pop() {
            if std::mem::replace(&mut self.unlowered[block], true) {
                continue;
            }
            self.leave_unlowered(blocks, cfg, block, true, &mut entered);
        }
        // One restored counts too where every way to it lowered it.
        for block in 0..blocks.len() {
            self.leave_unlowered(blocks, cfg, block, false, &mut entered);
        }
        while let Some(block) = entered.pop() {
            if std::mem::replace(&mut self.unlowered[block], true) {
                continue;
            }
            self.leave_unlowered(blocks, cfg, block, true, &mut entered);
        }
    }

    fn leave_unlowered(
        &self,
        blocks: &[Block],
        cfg: &Cfg,
        block: usize,
        mut unlowered: bool,
        entered: &mut Vec<usize>,
    ) {
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            unlowered = self.stays_unlowered(unlowered, Place { block, position }, stmt);
        }
        if unlowered {
            entered.extend(cfg.branches(block).iter().chain(cfg.landing_pads(block)));
        }
    }

    /// What to put in place of the statements that lower the stack pointer and of those that
    /// use it afterwards; none where one of them is not understood.
    fn edits(mut self, frame: &Frame, ir: &FunctionIr) -> Option<Vec<(Place, Vec<Stmt>)>> {
        let blocks = &ir.code.blocks;
        self.find_sites(frame, blocks)?;
        if self.sites.is_empty() {
            return Some(Vec::new());
        }
        let cfg = Cfg::of(ir);
        for site in self.sites.values_mut() {
            let end = |from| self.ends.contains(&from);
            site.from = site
                .from
                .filter(|from| read_after(blocks, &cfg, site.place, *from, !end(*from)));
        }
        self.find_unlowered(blocks, &cfg);
        let mut understood = true;
        let mut unlowered = false;
        frame.visit(blocks, |state, place, stmt| {
            if place.position == 0 {
                unlowered = self.unlowered[place.block];
            }
            understood = understood && self.note_uses(state, unlowered, place, stmt).is_some();
            unlowered = self.stays_unlowered(unlowered, place, stmt);
        });
        if !understood {
            return None;
        }
        // Memory taken in two steps, whole pages first, is one.
        let mut parts = BTreeMap::new();
        for (place, uses) in &self.uses {
            if uses.values.is_empty() {
                let mut continued = uses.continued.iter();
                let (Some((next, 0)), None, false) =
                    (continued.next(), continued.next(), uses.accessed)
                else {
                    return None;
                };
                parts.insert(*next, *place);
            }
        }
        let mut rooms = BTreeMap::new();
        for (place, uses) in &self.uses {
            let part = uses.values.is_empty();
            rooms.insert(*place, if part { 0 } else { self.room(uses)? });
        }
        let sites = Sites { rooms, parts };
        let mut edits = Vec::new();
        frame.visit(blocks, |state, place, stmt| {
            let mut edited = if self.replaced.contains(&place) {
                Some(Vec::new())
            } else {
                self.edited(&sites, state, place, stmt)
            };
            if let Some((register, amount)) = self.amounts.get(&place) {
                let kept = Stmt::assign(RegRef::new(*register, 64), amount.clone());
                let stmts = edited.get_or_insert_with(|| vec![stmt.clone()]);
                stmts.insert(
                    0,
                    Stmt {
                        at: stmt.at,
                        ..kept
                    },
                );
            }
            edits.extend(edited.map(|stmts| (place, stmts)));
        });
        Some(edits)
    }

    /// How many bytes the arguments of calls take below the memory; none where the code does
    /// not tell.
    fn room(&self, uses: &Uses) -> Option<i64> {
        let multiple = uses.multiples.last().map_or(self.multiple, |most| *most);
        let mut starts = uses.values.iter().map(|offset| offset & -multiple);
        let start = starts.next()?;
        starts.all(|other| other == start).then_some(start)
    }

    fn find_sites(&mut self, frame: &Frame, blocks: &[Block]) -> Option<()> {
        // The registers of the block that hold a place in the frame less what is not known.
        let mut lowered: FxHashMap<RegisterIndex, Lowered> = FxHashMap::default();
        let mut understood = true;
        frame.visit(blocks, |state, place, stmt| {
            if place.position == 0 {
                lowered.clear();
            }
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                for_each_read(stmt, |register| {
                    if let Some(lowered) = lowered.get_mut(&register) {
                        lowered.shared = true;
                    }
                });
                for_each_write(stmt, |register| {
                    lowered.remove(&register);
                });
                return;
            };
            let lower = self.lowers(state, &lowered, value);
            if dest.index == self.sp {
                if state.value(value).in_frame().is_some() {
                    for lowered in lowered.values_mut() {
                        lowered.set = None;
                    }
                    return;
                }
                let from = match value {
                    Expr::Reg { index, .. } => Some(*index),
                    _ => None,
                };
                // Another register with the new stack pointer would need to be found too.
                let mut others = lowered
                    .iter()
                    .filter(|(register, _)| Some(**register) != from);
                let held = from.and_then(|from| lowered.get(&from));
                let shared = held.is_some_and(|held| held.shared);
                let amount = match held.and_then(|held| held.set) {
                    Some(set) => self.kept_amount(blocks, set),
                    None => self.amount(state, value),
                };
                let memory = self.fresh.next();
                match memory {
                    Some(memory) if lower && !shared && others.next().is_none() => {
                        if amount.is_some() {
                            let made = held.map(|held| held.made.clone());
                            self.replaced.extend(made.into_iter().flatten());
                        }
                        self.sites.insert(
                            place,
                            Site {
                                place,
                                from,
                                memory,
                                amount,
                            },
                        );
                    }
                    // One moved back; whether to where it was, the edited code tells.
                    _ => understood &= !lower,
                }
                lowered.clear();
                return;
            }
            // A value computed from one may be it again.
            for (register, lowered) in &mut lowered {
                lowered.shared |= reads_register(value, *register) && *register != dest.index;
            }
            if lower && dest.width >= self.width {
                let (inner, multiple) = self.rounded(state, value);
                let set = match inner {
                    Expr::Reg { index, .. } => lowered.get(index).and_then(|from| from.set),
                    _ => self.taken(state, inner).map(|_| Set { place, multiple }),
                };
                let set = set.map(|set| Set {
                    multiple: set.multiple.max(multiple),
                    ..set
                });
                let before = lowered
                    .remove(&dest.index)
                    .filter(|_| reads_register(value, dest.index));
                let mut made = before.map_or_else(Vec::new, |before| before.made);
                made.push(place);
                let shared = false;
                lowered.insert(dest.index, Lowered { shared, set, made });
            } else {
                lowered.remove(&dest.index);
            }
        });
        understood.then_some(())
    }

    /// What `value` is less than the stack pointer.
    fn amount(&self, state: &State, value: &Expr) -> Option<Expr> {
        let (value, multiple) = self.rounded(state, value);
        let taken = self.taken(state, value)?.clone();
        Some(self.up_to(taken, multiple))
    }

    /// The operand of `value` that is taken from the stack pointer.
    fn taken<'e>(&self, state: &State, value: &'e Expr) -> Option<&'e Expr> {
        let Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } = unmasked(value, 32)
        else {
            return None;
        };
        let from = state.value(lhs).in_frame();
        let whole = self.is_stack_pointer(lhs) || from.is_some() && from == state.stack_pointer();
        (whole && !reads_register(rhs, self.sp)).then_some(rhs)
    }

    /// What `value` rounds down, and to which multiple, where the stack pointer is at one:
    /// what is taken from it is then rounded up.
    fn rounded<'e>(&self, state: &State, mut value: &'e Expr) -> (&'e Expr, u64) {
        let mut most = 1;
        while let Some((inner, multiple)) = rounds_down(value, self.width) {
            let sp = Expr::reg(self.sp, self.width);
            let mask = Expr::number(multiple.wrapping_neg());
            let down = Expr::op(BinOp::And, self.width, sp, mask);
            let at = state.displacement();
            if at.is_none() || state.value(&down).stack() != at {
                break;
            }
            most = multiple.max(most);
            value = inner;
        }
        (value, most)
    }

    /// `amount` rounded up to `multiple`.
    fn up_to(&self, amount: Expr, multiple: u64) -> Expr {
        let amount = amount.low(self.width);
        if multiple == 1 {
            return amount;
        }
        let over = Expr::op(BinOp::Add, self.width, amount, Expr::number(multiple - 1));
        let mask = Expr::number(multiple.wrapping_neg());
        Expr::op(BinOp::And, self.width, over, mask)
    }

    /// The register that keeps what the statement at `set` takes from the stack pointer.
    fn kept_amount(&mut self, blocks: &[Block], set: Set) -> Option<Expr> {
        let Place { block, position } = set.place;
        let (_, mut value) = set_register(&blocks[block].stmts[position])?;
        while let Some((inner, _)) = rounds_down(value, self.width) {
            value = inner;
        }
        let Expr::Bin { rhs, .. } = unmasked(value, 32) else {
            return None;
        };
        let register = self.fresh.next()?;
        let amount = rhs.as_ref().clone().low(self.width);
        self.amounts.insert(set.place, (register, amount));
        Some(self.up_to(Expr::reg(register, self.width), set.multiple))
    }

    /// Whether `expr` is a place in the frame less something that is not known.
    fn lowers(
        &self,
        state: &State,
        lowered: &FxHashMap<RegisterIndex, Lowered>,
        expr: &Expr,
    ) -> bool {
        match expr {
            Expr::Reg { index, .. } => lowered.contains_key(index),
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } => {
                let place =
                    |expr| self.is_stack_pointer(expr) || state.value(expr).in_frame().is_some();
                state.value(rhs).in_frame().is_none()
                    && (self.lowers(state, lowered, lhs) || place(lhs))
                    && !matches!(**rhs, Expr::Const(..))
                    && state.value(expr).in_frame().is_none()
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => matches!(**rhs, Expr::Const(..)) && self.lowers(state, lowered, lhs),
            _ => false,
        }
    }

    fn is_stack_pointer(&self, expr: &Expr) -> bool {
        matches!(expr, Expr::Reg { index, .. } if *index == self.sp)
    }

    /// The site that `address` is counted from, and how far past it.
    fn site(&self, address: Address) -> Option<(Place, i64)> {
        match address.base {
            Base::Moved { at, .. } if self.sites.contains_key(&at) => Some((at, address.offset)),
            _ => None,
        }
    }

    /// Notes what `stmt` counts from a stack pointer a site lowered; none where it is not
    /// known from which.
    fn note_uses(
        &mut self,
        state: &State,
        unlowered: bool,
        place: Place,
        stmt: &Stmt,
    ) -> Option<()> {
        if let Some(site) = self.sites.get(&place) {
            // A register with the new stack pointer goes on as where the memory starts.
            let start = site.from.map(|_| 0);
            self.uses.entry(place).or_default().values.extend(start);
            if let Some((before, offset)) = self.current(state) {
                let uses = self.uses.entry(before).or_default();
                uses.continued.insert((place, offset));
            }
            return Some(());
        }
        if probes(stmt, self.sp) {
            return Some(());
        }
        match &stmt.kind {
            StmtKind::Assign { dest, .. } if dest.index == self.sp => return Some(()),
            StmtKind::Store { addr, value, .. } => {
                self.note_address(state, unlowered, addr)?;
                return self.note_values(state, unlowered, value);
            }
            _ => {}
        }
        for operand in stmt.operands() {
            self.note_values(state, unlowered, operand)?;
        }
        Some(())
    }

    fn current(&self, state: &State) -> Option<(Place, i64)> {
        self.site(state.stack_pointer()?)
    }

    fn note_address(&mut self, state: &State, unlowered: bool, addr: &Expr) -> Option<()> {
        if !moves_on(self.sp, addr) {
            return self.note_values(state, unlowered, addr);
        }
        let Some(address) = state.value(addr).in_frame() else {
            return unlowered.then_some(());
        };
        // Arguments, or the memory: which, the other uses tell.
        if let Some((site, 0..)) = self.site(address) {
            self.uses.entry(site).or_default().accessed = true;
        }
        Some(())
    }

    fn note_values(&mut self, state: &State, unlowered: bool, expr: &Expr) -> Option<()> {
        match expr {
            Expr::Load { addr, .. } => return self.note_address(state, unlowered, addr),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if let Expr::Const(mask, _) = **rhs
                && let Some((site, offset)) =
                    state.value(lhs).in_frame().and_then(|at| self.site(at)) =>
            {
                let multiple = semantics::sign_extend(mask, self.width.into()).wrapping_neg();
                if multiple > 1 && multiple & (multiple - 1) == 0 {
                    self.uses
                        .entry(site)
                        .or_default()
                        .multiples
                        .insert(multiple);
                }
                if moves_on(self.sp, lhs) && offset >= 0 {
                    self.uses.entry(site).or_default().values.insert(offset);
                }
                return Some(());
            }
            _ => {}
        }
        if moves_on(self.sp, expr) {
            let Some(address) = state.value(expr).in_frame() else {
                return unlowered.then_some(());
            };
            if let Some((site, offset @ 0..)) = self.site(address) {
                self.uses.entry(site).or_default().values.insert(offset);
            }
            return Some(());
        }
        for child in children(expr) {
            self.note_values(state, unlowered, child)?;
        }
        Some(())
    }

    fn edited(&self, sites: &Sites, state: &State, place: Place, stmt: &Stmt) -> Option<Vec<Stmt>> {
        let at = |kind: Stmt| Stmt {
            at: stmt.at,
            ..kind
        };
        if probes(stmt, self.sp) && self.current(state).is_some() {
            return Some(Vec::new());
        }
        let StmtKind::Assign { value: lowered, .. } = &stmt.kind else {
            let mut edited = stmt.clone();
            let mut changed = false;
            match &mut edited.kind {
                StmtKind::Store { addr, value, .. } => {
                    changed |= self.count_address(sites, state, addr);
                    changed |= self.count(sites, state, value);
                }
                _ => {
                    for operand in edited.operands_mut() {
                        changed |= self.count(sites, state, operand);
                    }
                }
            }
            return changed.then(|| vec![edited]);
        };
        let mut value = lowered.clone();
        let changed = self.count(sites, state, &mut value);
        let Some(site) = self.sites.get(&place) else {
            let StmtKind::Assign { dest, .. } = &stmt.kind else {
                return None;
            };
            let kept = !changed || dest.index == self.sp;
            return (!kept).then(|| vec![at(Stmt::assign(*dest, value))]);
        };
        let memory = RegRef::new(site.memory, self.width);
        if sites.parts.values().any(|part| *part == place) {
            // How much it takes, or where the next part starts from.
            let taken = site.amount.clone().unwrap_or_else(|| lowered.clone());
            return Some(vec![at(Stmt::assign(memory, taken))]);
        }
        let part = sites.parts.get(&place).map(|part| &self.sites[part]);
        let size = match (&site.amount, part) {
            (Some(amount), None) => amount.clone(),
            (Some(amount), Some(part)) if part.amount.is_some() => {
                let before = Expr::reg(part.memory, self.width);
                Expr::op(BinOp::Add, self.width, before, amount.clone())
            }
            (_, part) => {
                // What was taken in the part before counts from the stack pointer as it is
                // still, and is only read as what the size is taken from.
                let from = part.map_or(self.sp, |part| part.memory);
                let sp = Expr::reg(self.sp, self.width);
                let start = match part {
                    Some(Site {
                        amount: Some(_), ..
                    }) => Expr::op(
                        BinOp::Sub,
                        self.width,
                        sp.clone(),
                        Expr::reg(from, self.width),
                    ),
                    _ => Expr::reg(from, self.width),
                };
                let value = substitute_values(lowered.clone(), &[(self.sp, start)]);
                Expr::op(BinOp::Sub, self.width, sp, value)
            }
        };
        let mut stmts = vec![at(Stmt::machine(
            MachineInstruction::Allocate,
            vec![size],
            vec![memory],
        ))];
        if let Some(from) = site.from {
            let start = self.past(site, -sites.rooms[&place]);
            stmts.push(at(Stmt::assign(RegRef::new(from, 64), start)));
        }
        Some(stmts)
    }

    /// `offset` bytes past the memory of `site`.
    fn past(&self, site: &Site, offset: i64) -> Expr {
        let memory = Expr::reg(site.memory, self.width);
        if offset == 0 {
            return memory;
        }
        let by = offset as u64 & semantics::mask(self.width.into());
        Expr::op(BinOp::Add, self.width, memory, Expr::number(by))
    }

    /// Counts an address that is accessed from the memory, where it is no argument of a call.
    fn count_address(&self, sites: &Sites, state: &State, addr: &mut Expr) -> bool {
        if !moves_on(self.sp, addr) {
            return self.count(sites, state, addr);
        }
        match state.value(addr).in_frame().and_then(|at| self.site(at)) {
            Some((site, offset)) if offset >= sites.rooms[&site] => self.count(sites, state, addr),
            _ => false,
        }
    }

    /// Counts the places in `expr` that are past a stack pointer a site lowered from the
    /// memory there, and tells whether there were any.
    fn count(&self, sites: &Sites, state: &State, expr: &mut Expr) -> bool {
        if let Expr::Load { addr, .. } = expr {
            return self.count_address(sites, state, addr);
        }
        if moves_on(self.sp, expr) {
            let Some((site, offset)) = state.value(expr).in_frame().and_then(|at| self.site(at))
            else {
                return false;
            };
            // What is pushed since lies below, where the stack pointer is counted from still.
            if offset < 0 {
                return false;
            }
            *expr = self.past(&self.sites[&site], offset - sites.rooms[&site]);
            return true;
        }
        let mut changed = false;
        for child in children_mut(expr) {
            changed |= self.count(sites, state, child);
        }
        changed
    }
}

/// Whether something reads `register` after the statement at `place` and before it is set. A
/// call whose arguments are not known does, if `by_calls`.
fn read_after(
    blocks: &[Block],
    cfg: &Cfg,
    place: Place,
    register: RegisterIndex,
    by_calls: bool,
) -> bool {
    let mut seen = vec![false; blocks.len()];
    let mut ways = vec![(place.block, place.position + 1)];
    while let Some((block, from)) = ways.pop() {
        let mut ends = false;
        for stmt in &blocks[block].stmts[from..] {
            let open = stmt.call().is_some_and(|call| call.args.is_none());
            if (by_calls || !open) && statement_reads_register(stmt, register) {
                return true;
            }
            if statement_writes_register(stmt, register) {
                ends = true;
                break;
            }
        }
        if !ends {
            let next = cfg.branches(block).iter().chain(cfg.landing_pads(block));
            for next in next.filter(|next| !std::mem::replace(&mut seen[**next], true)) {
                ways.push((*next, 0));
            }
        }
    }
    false
}

#[cfg(test)]
mod tests;
