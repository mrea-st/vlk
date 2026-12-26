use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use super::FrameAccess;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{self, Cfg, Place};
use vlk_ir::ir::frame::{Displacements, displacements, frame_slot};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Select, Stmt, StmtKind};

/// The registers that hold an address in the frame, each with the declared object it is
/// the start of or was computed from.
type Pointers = FxHashMap<RegisterIndex, Option<i64>>;

/// An offset from an escaped frame pointer can cross any inferred slot boundary. One from
/// where the debug information declares an array or structure, `declared` with its size,
/// stays in that, unless its range is known to leave it. Also the declared objects offset so.
pub(super) fn offsets_frame_pointer(
    ir: &FunctionIr,
    declared: &FxHashMap<i64, i64>,
    sp: RegisterIndex,
    frames: &Displacements,
) -> (bool, FxHashSet<i64>) {
    fn based(expr: &Expr, pointers: &Pointers) -> Option<Option<i64>> {
        match expr {
            Expr::Reg { index, .. } => pointers.get(index).copied(),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
                ..
            } => based(lhs, pointers).or_else(|| based(rhs, pointers)),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => based(lhs, pointers),
            _ => None,
        }
    }
    let slot = |at: Place, value: &Expr| {
        let frame = frames[at.block].get(at.position).copied().flatten()?;
        frame_slot(value, frame, sp).filter(|slot| *slot < 0)
    };
    let pointed = ir.code.blocks.iter().enumerate().any(|(block, body)| {
        (body.stmts.iter().enumerate()).any(|(position, stmt)| {
            matches!(&stmt.kind, StmtKind::Assign { dest, value }
                if dest.index != sp && slot(Place { block, position }, value).is_some())
        })
    });
    if !pointed {
        return Default::default();
    }
    let cfg = Cfg::of(ir);
    let mut analysis = cfg::analysis(
        |pointers: &mut Pointers, at: Place, stmt| {
            let assigned = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } if dest.index != sp => based(value, pointers)
                    .or(slot(at, value).map(|slot| declared.contains_key(&slot).then_some(slot)))
                    .map(|object| (dest.index, object)),
                _ => None,
            };
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                pointers.remove(&register);
            });
            pointers.extend(assigned);
        },
        |known, other| {
            let mut changed = false;
            for (register, object) in other {
                let held = known.entry(*register).or_insert_with(|| {
                    changed = true;
                    *object
                });
                if held.is_some() && held != object {
                    *held = None;
                    changed = true;
                }
            }
            changed
        },
    );
    let start = [(0, Pointers::default())];
    let entries = cfg::forward(&mut analysis, &ir.code.blocks, &cfg, start);
    let ssa = if declared.is_empty() {
        None
    } else {
        crate::ssa::build(ir)
    };
    let ranges = ssa.as_ref().map(crate::ssa::ranges::Ranges::solve);
    let compared = Compared::of(ir, sp, frames);
    let mut unbounded = false;
    let mut objects = FxHashSet::default();
    cfg::visit(
        &mut analysis,
        &ir.code.blocks,
        &entries,
        |pointers, at, stmt| {
            unbounded |= cfg.leaves(at.block) && pointers.values().any(Option::is_none);
            unbounded |= pointers.iter().any(|(register, object)| {
                object.is_some_and(|object| {
                    let end = object.saturating_add(declared[&object]);
                    compared.slots.get(register).is_some_and(|slot| *slot > end)
                })
            });
            let mut pending = super::frame_operands(stmt);
            while let Some(value) = pending.pop() {
                pending.extend(vlk_ir::ir::visit::children(value));
                match based(value, pointers).filter(|_| is_sum(value)) {
                    Some(Some(object)) => {
                        objects.insert(object);
                        let mut terms = Vec::new();
                        vlk_ir::ir::visit::address_terms(value, false, 4, &mut terms);
                        unbounded |= terms
                            .iter()
                            .filter_map(|(term, _)| compared.reach(term))
                            .any(|reach| reach > declared[&object]);
                    }
                    Some(None) => unbounded = true,
                    None => {}
                }
            }
            let (Some(ssa), Some(ranges)) = (&ssa, &ranges) else {
                return;
            };
            let range = |term: &Expr| {
                let fact = ranges.eval(term, at.block, 32)?;
                Some((
                    i64::from(i32::try_from(fact.lo).ok()?),
                    i64::from(i32::try_from(fact.hi).ok()?),
                ))
            };
            let renamed = &ssa.ir.code.blocks[at.block].stmts[at.position];
            let mut pending: Vec<_> = stmt
                .operands()
                .into_iter()
                .zip(renamed.operands())
                .collect();
            while let Some((value, renamed)) = pending.pop() {
                if let Some(Some(object)) = based(value, pointers).filter(|_| is_sum(value))
                    && let Some((least, most)) = added(value, renamed, pointers, &range)
                {
                    unbounded |= least >= declared[&object] || most < 0;
                }
                pending.extend(
                    vlk_ir::ir::visit::children(value)
                        .into_iter()
                        .zip(vlk_ir::ir::visit::children(renamed)),
                );
            }
        },
    );
    (unbounded, objects)
}

fn is_sum(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            ..
        }
    )
}

/// The least and the most the sum `value` adds to the pointer in it, where that is known.
/// `renamed` is the same sum, for whose terms `range` gives the values.
fn added(
    value: &Expr,
    renamed: &Expr,
    pointers: &Pointers,
    range: &dyn Fn(&Expr) -> Option<(i64, i64)>,
) -> Option<(i64, i64)> {
    match (value, renamed) {
        (Expr::Reg { index, .. }, _) if pointers.contains_key(index) => Some((0, 0)),
        (Expr::Const(number, _), _) => Some((*number as i64, *number as i64)),
        (
            Expr::Bin { op, lhs, rhs, .. },
            Expr::Bin {
                lhs: first,
                rhs: second,
                ..
            },
        ) if is_sum(value) => {
            let (least, most) = added(lhs, first, pointers, range)?;
            let (low, high) = added(rhs, second, pointers, range)?;
            if *op == BinOp::Sub {
                Some((least.checked_sub(high)?, most.checked_sub(low)?))
            } else {
                Some((least.checked_add(low)?, most.checked_add(high)?))
            }
        }
        (_, term) => range(term),
    }
}

/// The largest number and the highest address in the frame each register is compared with,
/// or one that differs from it by a constant. Code that counts an index up to more than the
/// elements of an object does not count in that object.
struct Compared {
    numbers: FxHashMap<RegisterIndex, i64>,
    slots: FxHashMap<RegisterIndex, i64>,
}

impl Compared {
    fn of(ir: &FunctionIr, sp: RegisterIndex, frames: &Displacements) -> Self {
        let mut found = Self {
            numbers: FxHashMap::default(),
            slots: FxHashMap::default(),
        };
        let mut related = Vec::new();
        let positions = ir.code.blocks.iter().zip(frames);
        for (stmt, frame) in positions.flat_map(|(block, frames)| block.stmts.iter().zip(frames)) {
            match &stmt.kind {
                StmtKind::Brif {
                    width, lhs, rhs, ..
                } => {
                    found.compare(lhs, rhs, *width);
                    for (register, end) in [(lhs, rhs), (rhs, lhs)] {
                        if let Some(register) = index_register(register)
                            && let Some(slot) = frame.and_then(|frame| frame_slot(end, frame, sp))
                        {
                            raise(&mut found.slots, register, slot);
                        }
                    }
                }
                StmtKind::Assign { dest, value, .. } => {
                    if let Some(source) = counted_from(value) {
                        related.push((dest.index, source));
                    }
                }
                _ => {}
            }
            let mut pending: Vec<&Expr> = stmt.operands().into_iter().collect();
            while let Some(value) = pending.pop() {
                if let Some(Select {
                    width, lhs, rhs, ..
                }) = value.as_select()
                {
                    found.compare(lhs, rhs, *width);
                }
                pending.extend(vlk_ir::ir::visit::children(value));
            }
        }
        for known in [&mut found.numbers, &mut found.slots] {
            let mut changed = !known.is_empty();
            while changed {
                changed = false;
                for (one, other) in &related {
                    for (from, to) in [(one, other), (other, one)] {
                        if let Some(most) = known.get(from).copied() {
                            changed |= raise(known, *to, most);
                        }
                    }
                }
            }
        }
        found
    }

    fn compare(&mut self, lhs: &Expr, rhs: &Expr, width: u8) {
        if let (Some(register), Expr::Const(number, _)) = (index_register(lhs), rhs) {
            let number = vlk_ir::ir::semantics::sign_extend(*number, u32::from(width));
            raise(&mut self.numbers, register, number);
        }
    }

    /// The bytes `term`, an index times the size of an element, is compared as one to lead to.
    fn reach(&self, term: &Expr) -> Option<i64> {
        let (index, scale) = vlk_ir::ir::visit::scaled(vlk_ir::ir::visit::low_word(term));
        let most = self.numbers.get(&index_register(index)?)?;
        Some(most.saturating_mul(i64::try_from(scale).unwrap_or(i64::MAX)))
    }
}

/// Raises what is known of `register` to `most`, and says whether that changed it.
fn raise(known: &mut FxHashMap<RegisterIndex, i64>, register: RegisterIndex, most: i64) -> bool {
    let held = known.get(&register).copied();
    if held.is_some_and(|held| held >= most) {
        return false;
    }
    known.insert(register, most);
    true
}

/// The register `value` is, or differs from by a constant.
fn counted_from(value: &Expr) -> Option<RegisterIndex> {
    match vlk_ir::ir::visit::low_word(value) {
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => index_register(lhs),
        value => index_register(value),
    }
}

fn index_register(expr: &Expr) -> Option<RegisterIndex> {
    match vlk_ir::ir::visit::low_word(expr) {
        Expr::Reg { index, .. } => Some(*index),
        Expr::SignExtend { value, .. } => index_register(value),
        _ => None,
    }
}

/// The slots with an index that is compared as one past the end of the object there, which
/// `object_end` gives, each with the address it is compared as one to lead to.
pub(super) fn outgrown(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
    object_end: &dyn Fn(i64) -> i64,
) -> BTreeSet<(i64, i64)> {
    let compared = Compared::of(ir, sp, frames);
    let mut found = BTreeSet::new();
    for (block, frames) in ir.code.blocks.iter().zip(frames) {
        for (stmt, frame) in block.stmts.iter().zip(frames) {
            let Some(frame) = *frame else {
                continue;
            };
            let limit = match &stmt.kind {
                StmtKind::Assign { dest, .. } => compared.slots.get(&dest.index).copied(),
                _ => None,
            };
            let mut pending = super::frame_operands(stmt);
            while let Some(value) = pending.pop() {
                pending.extend(vlk_ir::ir::visit::children(value));
                if let Some((base, terms)) = super::offset_local(value, sp)
                    && let Some(slot) = frame_slot(&base, frame, sp)
                    && let Some(reach) = terms
                        .iter()
                        .filter_map(|term| Some(slot.saturating_add(compared.reach(term)?)))
                        .chain(limit)
                        .max()
                    && reach > object_end(slot)
                {
                    found.insert((slot, reach));
                }
            }
        }
    }
    found
}

/// The bytes below the top of the frame that unsigned tests like `p - &local < size` ask
/// whether a pointer is into.
pub(super) fn tested(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
) -> BTreeSet<(i64, i64)> {
    let mut found = BTreeSet::new();
    let mut test = |cond: Cond, lhs: &Expr, rhs: &Expr, frame: i64| {
        let size = match (cond, rhs) {
            (Cond::Cc | Cond::Cs, Expr::Const(size, _)) => Some(*size),
            (Cond::Hi | Cond::Ls, Expr::Const(last, _)) => last.checked_add(1),
            _ => None,
        };
        if let Expr::Bin {
            op: BinOp::Sub,
            rhs: start,
            ..
        } = lhs
            && let Some(start) = frame_slot(start, frame, sp)
            && let Some(size) = size.and_then(|size| i64::try_from(size).ok())
            && let Some(end) = start.checked_add(size)
            && start < 0
            && size > 0
        {
            found.insert((start, end.min(0)));
        }
    };
    for (block, frames) in ir.code.blocks.iter().zip(frames) {
        for (stmt, frame) in block.stmts.iter().zip(frames) {
            let Some(frame) = *frame else {
                continue;
            };
            if let StmtKind::Brif { cond, lhs, rhs, .. } = &stmt.kind {
                test(*cond, lhs, rhs, frame);
            }
            let mut pending = super::frame_operands(stmt);
            while let Some(value) = pending.pop() {
                if let Some(Select { cond, lhs, rhs, .. }) = value.as_select() {
                    test(*cond, lhs, rhs, frame);
                }
                pending.extend(vlk_ir::ir::visit::children(value));
            }
        }
    }
    found
}

/// The slots where the constants of an indexed address add up, each with the address in the
/// frame the code adds the index to before the last of them. A compiler counts so from the
/// start of the object the index is in, but also from an end of the frame. An address past
/// the top of the frame is no place in it.
pub(super) fn anchors(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
) -> BTreeSet<(i64, i64)> {
    fn anchor(expr: &Expr, frame: i64, sp: RegisterIndex) -> Option<i64> {
        frame_slot(expr, frame, sp).or_else(|| match vlk_ir::ir::visit::low_word(expr) {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => anchor(lhs, frame, sp).or_else(|| anchor(rhs, frame, sp)),
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                ..
            } => anchor(lhs, frame, sp),
            _ => None,
        })
    }
    fn visit(expr: &Expr, frame: i64, sp: RegisterIndex, found: &mut BTreeSet<(i64, i64)>) {
        let Some((base, rest)) = super::offset_local(expr, sp) else {
            for child in vlk_ir::ir::visit::children(expr) {
                visit(child, frame, sp, found);
            }
            return;
        };
        if let Some(slot) = frame_slot(&base, frame, sp)
            && let Some(anchor) = anchor(expr, frame, sp)
            && slot <= 0
            && anchor != slot
        {
            found.insert((slot, anchor));
        }
        for term in &rest {
            visit(term, frame, sp, found);
        }
    }
    let mut found = BTreeSet::new();
    // An x86 instruction adds the base, the index and the constant at once.
    if matches!(ir.isa, Isa::I386 | Isa::X86_64) {
        return found;
    }
    for (block, frames) in ir.code.blocks.iter().zip(frames) {
        for (stmt, frame) in block.stmts.iter().zip(frames) {
            if let Some(frame) = *frame {
                for value in super::frame_operands(stmt) {
                    visit(value, frame, sp, &mut found);
                }
            }
        }
    }
    found
}

/// A pointer that starts at one address in the frame and is moved by constants.
struct Walk {
    /// Where it starts.
    start: i64,
    /// The lowest address from it the function accesses, or its start where that is lower.
    lowest: i64,
    advances: bool,
    /// Whether it only moves down and every access from it lies below its start.
    descends: bool,
}

fn walks(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
) -> BTreeMap<RegisterIndex, Walk> {
    let mut walks = BTreeMap::new();
    let mut moved = FxHashSet::default();
    let mut invalid = FxHashSet::default();
    let mut others = Vec::new();
    for (block, frame) in ir.code.blocks.iter().zip(frames) {
        for (stmt, frame) in block.stmts.iter().zip(frame) {
            let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
                others.push(stmt);
                continue;
            };
            if dest.width != 64 || dest.index == sp {
                invalid.insert(dest.index);
                continue;
            }
            let from = |start| Walk {
                start,
                lowest: start,
                advances: false,
                descends: true,
            };
            if let Some(slot) = frame.and_then(|frame| frame_slot(value, frame, sp))
                && slot <= 0
            {
                let walk = walks.entry(dest.index).or_insert_with(|| from(slot));
                if walk.start != slot {
                    invalid.insert(dest.index);
                }
            } else if let Some(step) = frame_slot(value, 0, dest.index) {
                moved.insert((dest.index, step < 0));
            } else {
                invalid.insert(dest.index);
            }
        }
    }
    walks.retain(|index, walk| {
        walk.advances = moved.contains(&(*index, false));
        walk.descends = !walk.advances;
        (walk.advances || moved.contains(&(*index, true)))
            && !invalid.contains(index)
            && !(others.iter())
                .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *index))
    });
    if walks.is_empty() {
        return walks;
    }
    let mut inspect = |addr: &Expr, width: u8| {
        vlk_ir::ir::visit::for_each_expr_read(addr, &mut |index| {
            if let Some(walk) = walks.get_mut(&index)
                && let Some(delta) = frame_slot(addr, 0, index)
                && let Some(slot) = walk.start.checked_add(delta)
            {
                walk.lowest = walk.lowest.min(slot);
                walk.descends &= delta <= -i64::from(width);
            }
        });
    };
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Store { addr, width, .. } = &stmt.kind {
            inspect(addr, *width);
        }
        let mut pending = super::frame_operands(stmt);
        while let Some(expr) = pending.pop() {
            if let Expr::Load { addr, width, .. } = expr {
                inspect(addr, *width);
            }
            pending.extend(vlk_ir::ir::visit::children(expr));
        }
    }
    for walk in walks.values_mut() {
        walk.descends &= walk.lowest < walk.start;
    }
    walks
}

/// The registers that start past the end of an object in the frame and only move down
/// into it, with where they start.
pub(super) fn descending(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
) -> BTreeMap<RegisterIndex, i64> {
    let walks = walks(ir, sp, frames).into_iter();
    walks
        .filter(|(_, walk)| walk.descends)
        .map(|(register, walk)| (register, walk.start))
        .collect()
}

/// A pointer advanced in a loop can also address slots below its initial
/// value. Those slots must share its C object even at different access widths. At the top
/// of the frame no object starts: a pointer from there is into the one below, where it
/// only moves down.
pub(super) fn extend(
    ir: &FunctionIr,
    sp: RegisterIndex,
    frames: &Displacements,
    accesses: &mut Vec<FrameAccess>,
) {
    for walk in walks(ir, sp, frames).into_values() {
        let slots = match walk.start {
            0 if walk.descends => vec![walk.lowest],
            start if start < 0 && walk.advances && walk.lowest < start => vec![walk.lowest, start],
            _ => continue,
        };
        for slot in slots {
            accesses.push((
                Some(slot),
                Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(slot as u64)),
                0,
                Some(false),
            ));
        }
    }
}

/// Where the accesses at an index into each slot end, as far as the range of the index is
/// proved, and the slots where it is for every access.
pub(super) fn extents(ir: &FunctionIr, sp: RegisterIndex) -> (FxHashMap<i64, i64>, FxHashSet<i64>) {
    let mut extents = FxHashMap::default();
    let mut unproved = FxHashSet::default();
    let mut indexed = false;
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Store { addr, .. } = &stmt.kind {
            indexed |= super::offset_local(addr, sp).is_some();
        }
        let mut pending = super::frame_operands(stmt);
        while let Some(value) = pending.pop() {
            if let Expr::Load { addr, .. } = value {
                indexed |= super::offset_local(addr, sp).is_some();
            }
            pending.extend(vlk_ir::ir::visit::children(value));
        }
    }
    if !indexed
        || ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, sp))
    {
        return Default::default();
    }
    let Some(ssa) = crate::ssa::build(ir) else {
        return Default::default();
    };
    let Some(&renamed_sp) = ssa.entry.get(&sp) else {
        return Default::default();
    };
    let ranges = crate::ssa::ranges::Ranges::solve(&ssa);
    let frames = displacements(ir);
    let block_pairs = ir.code.blocks.iter().zip(&ssa.ir.code.blocks).enumerate();
    for (index, (block, renamed)) in block_pairs {
        for ((stmt, renamed), frame) in block.stmts.iter().zip(&renamed.stmts).zip(&frames[index]) {
            let Some(frame) = *frame else {
                continue;
            };
            let mut inspect = |addr: &Expr, renamed: &Expr, width: u8| {
                let Some((base, _)) = super::offset_local(addr, sp) else {
                    return;
                };
                let Some(slot) = frame_slot(&base, frame, sp).filter(|slot| *slot < 0) else {
                    return;
                };
                let end = super::offset_local(renamed, renamed_sp).and_then(|(_, terms)| {
                    let high = terms.iter().try_fold(0u64, |high, term| {
                        high.checked_add(ranges.eval(term, index, 32)?.hi)
                    })?;
                    slot.checked_add(i64::try_from(high).ok()?)?
                        .checked_add(i64::from(width))
                        .filter(|end| *end <= 0 && *end > slot)
                });
                if let Some(end) = end {
                    extents
                        .entry(slot)
                        .and_modify(|known: &mut i64| *known = (*known).max(end))
                        .or_insert(end);
                } else {
                    unproved.insert(slot);
                }
            };
            if let (
                Stmt {
                    kind: StmtKind::Store { addr, width, .. },
                    ..
                },
                Stmt {
                    kind: StmtKind::Store { addr: renamed, .. },
                    ..
                },
            ) = (stmt, renamed)
            {
                inspect(addr, renamed, *width);
            }
            let mut pending: Vec<_> = stmt
                .operands()
                .into_iter()
                .zip(renamed.operands())
                .collect();
            while let Some((value, renamed)) = pending.pop() {
                if let (Expr::Load { addr, width, .. }, Expr::Load { addr: renamed, .. }) =
                    (value, renamed)
                {
                    inspect(addr, renamed, *width);
                }
                pending.extend(
                    vlk_ir::ir::visit::children(value)
                        .into_iter()
                        .zip(vlk_ir::ir::visit::children(renamed)),
                );
            }
        }
    }
    let proved = extents
        .keys()
        .copied()
        .filter(|slot| !unproved.contains(slot))
        .collect();
    (extents, proved)
}
