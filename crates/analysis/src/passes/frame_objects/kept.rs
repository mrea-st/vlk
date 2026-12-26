//! What the function reaches through frame addresses it keeps in registers and frame
//! slots: a pointer into an object may reach all of it, so the slots reached from one
//! address are one object.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use super::buffers::Bounded;
use vlk_ir::ir::cfg::{Liveness, Place};
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};

/// The frame addresses a value may point from, with how far past each it points,
/// or `None` where that is not one constant.
pub(super) type Held = BTreeMap<i64, Option<i64>>;

/// Merges `from` into `into`; whether that changed it.
fn merge(into: &mut Held, from: &Held) -> bool {
    let mut changed = false;
    for (start, offset) in from {
        match into.get_mut(start) {
            None => {
                into.insert(*start, *offset);
                changed = true;
            }
            Some(known) if known.is_some() && known != offset => {
                *known = None;
                changed = true;
            }
            Some(_) => {}
        }
    }
    changed
}

pub(super) struct Kept<'a> {
    ir: &'a FunctionIr,
    sp: RegisterIndex,
    /// The bytes of an address.
    pointer: u8,
    frame: &'a Frame,
    /// What each slot may hold, wherever in the function it is read.
    slots: BTreeMap<i64, Held>,
}

impl<'a> Kept<'a> {
    pub fn of(ir: &'a FunctionIr, frame: &'a Frame) -> Self {
        Self {
            ir,
            sp: vlk_arch::arch::stack_pointer(ir.isa),
            pointer: vlk_arch::arch::pointer_bytes(ir.isa),
            frame,
            slots: BTreeMap::new(),
        }
    }

    pub fn held(
        &self,
        value: &Expr,
        state: &State,
        registers: &BTreeMap<RegisterIndex, Held>,
    ) -> Held {
        let past = |value: &Expr, delta: Option<i64>| -> Held {
            self.held(value, state, registers)
                .into_iter()
                .map(|(start, offset)| {
                    let offset = offset
                        .zip(delta)
                        .and_then(|(offset, delta)| offset.checked_add(delta));
                    (start, offset)
                })
                .collect()
        };
        match value {
            Expr::Reg { index, width } if *width >= self.pointer * 8 => {
                registers.get(index).cloned().unwrap_or_default()
            }
            Expr::Load { addr, width, .. } if *width == self.pointer => state
                .stack(addr)
                .and_then(|slot| self.slots.get(&slot).cloned())
                .unwrap_or_default(),
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (value, Expr::Const(delta, _)) | (Expr::Const(delta, _), value) => {
                    past(value, Some(*delta as i64))
                }
                _ => {
                    let mut held = past(lhs, None);
                    merge(&mut held, &past(rhs, None));
                    held
                }
            },
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } => match rhs.as_ref() {
                Expr::Const(delta, _) => past(lhs, (*delta as i64).checked_neg()),
                _ => past(lhs, None),
            },
            // A 32-bit address keeps its value under a mask of its bits.
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if self.pointer == 4 && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
                self.held(lhs, state, registers)
            }
            Expr::Select { then, els, .. } => {
                let mut held = self.held(then, state, registers);
                merge(&mut held, &self.held(els, state, registers));
                held
            }
            _ => Held::new(),
        }
    }

    /// What `value` points from, itself a frame address or computed from a kept one.
    fn addresses(
        &self,
        value: &Expr,
        state: &State,
        registers: &BTreeMap<RegisterIndex, Held>,
    ) -> Held {
        let held = self.held(value, state, registers);
        match state.stack(value) {
            Some(address) if held.is_empty() && address < 0 => Held::from([(address, Some(0))]),
            _ => held,
        }
    }

    /// The addresses in `value` that its result no longer tells, but may still point from.
    fn lost(
        &self,
        value: &Expr,
        state: &State,
        registers: &BTreeMap<RegisterIndex, Held>,
        found: &mut Held,
    ) {
        if matches!(value, Expr::Load { .. }) || !self.addresses(value, state, registers).is_empty()
        {
            return;
        }
        let sum = matches!(
            value,
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub,
                ..
            }
        );
        for child in vlk_ir::ir::visit::children(value) {
            let mut held = self.addresses(child, state, registers);
            if sum {
                for offset in held.values_mut() {
                    *offset = None;
                }
            }
            merge(found, &held);
            self.lost(child, state, registers, found);
        }
    }

    /// Calls `visit` on each statement reached with what the registers hold before it.
    pub fn walk(
        &self,
        registers: &[BTreeMap<RegisterIndex, Held>],
        visit: impl FnMut(Place, &Stmt, &State, &BTreeMap<RegisterIndex, Held>),
    ) {
        self.walk_blocks(0..registers.len(), registers, visit, |_, _| {});
    }

    /// [`Self::walk`] over `blocks` alone, with what the registers hold at the end of each
    /// given to `leave`.
    fn walk_blocks(
        &self,
        blocks: impl IntoIterator<Item = usize>,
        registers: &[BTreeMap<RegisterIndex, Held>],
        mut visit: impl FnMut(Place, &Stmt, &State, &BTreeMap<RegisterIndex, Held>),
        mut leave: impl FnMut(usize, BTreeMap<RegisterIndex, Held>),
    ) {
        for block in blocks {
            let code = &self.ir.code.blocks[block];
            let Some(mut state) = self.frame.entry(block).cloned() else {
                continue;
            };
            let mut registers = registers[block].clone();
            for (position, stmt) in code.stmts.iter().enumerate() {
                let at = Place { block, position };
                visit(at, stmt, &state, &registers);
                let assigned = match &stmt.kind {
                    StmtKind::Assign { dest, value, .. }
                        if dest.width >= self.pointer * 8 && dest.index != self.sp =>
                    {
                        Some((dest.index, self.addresses(value, &state, &registers)))
                    }
                    _ => None,
                };
                if !registers.is_empty() {
                    vlk_ir::ir::visit::for_each_write(stmt, |register| {
                        registers.remove(&register);
                    });
                }
                if let Some((dest, held)) = assigned.filter(|(_, held)| !held.is_empty()) {
                    registers.insert(dest, held);
                }
                state.step(at, stmt);
            }
            leave(block, registers);
        }
    }

    /// What the registers may hold on entry to each block, `slots` growing by what
    /// is stored back.
    pub fn solve(&mut self) -> Vec<BTreeMap<RegisterIndex, Held>> {
        let successors = vlk_ir::ir::cfg::Cfg::of(self.ir).successors;
        let count = self.ir.code.blocks.len();
        let mut entries = vec![BTreeMap::new(); count];
        let live = std::cell::OnceCell::new();
        // A block adds nothing new unless what it starts with or a slot it reads changed.
        let readers = self.readers();
        let mut pending: BTreeSet<usize> = (0..count).collect();
        while !pending.is_empty() {
            let mut stored: Vec<(i64, Held)> = Vec::new();
            let mut left = Vec::new();
            self.walk_blocks(
                std::mem::take(&mut pending),
                &entries,
                |_, stmt, state, registers| {
                    if let StmtKind::Store {
                        addr, value, width, ..
                    } = &stmt.kind
                        && *width == self.pointer
                        && let Some(slot) = state.stack(addr)
                    {
                        stored.push((slot, self.addresses(value, state, registers)));
                    }
                },
                |position, registers| left.push((position, registers)),
            );
            for (slot, held) in stored {
                if !held.is_empty() && merge(self.slots.entry(slot).or_default(), &held) {
                    pending.extend(readers.get(&slot).into_iter().flatten());
                }
            }
            for (position, registers) in left {
                for &next in &successors[position] {
                    for (register, held) in &registers {
                        let live = live.get_or_init(|| Liveness::of(self.ir));
                        if live.enters(next, *register)
                            && merge(entries[next].entry(*register).or_default(), held)
                        {
                            pending.insert(next);
                        }
                    }
                }
            }
        }
        entries
    }

    /// The blocks that load an address from each slot.
    fn readers(&self) -> BTreeMap<i64, BTreeSet<usize>> {
        let mut readers: BTreeMap<i64, BTreeSet<usize>> = BTreeMap::new();
        self.frame.visit(&self.ir.code.blocks, |state, at, stmt| {
            let mut pending: Vec<&Expr> = stmt.operands().into_iter().collect();
            while let Some(value) = pending.pop() {
                if let Expr::Load { addr, width, .. } = value
                    && *width == self.pointer
                    && let Some(slot) = state.stack(addr)
                {
                    readers.entry(slot).or_default().insert(at.block);
                }
                pending.extend(vlk_ir::ir::visit::children(value));
            }
        });
        readers
    }
}

/// [`Kept`] with what the registers hold on entry to each block.
pub(super) struct Solved<'a> {
    kept: Kept<'a>,
    registers: Vec<BTreeMap<RegisterIndex, Held>>,
}

impl<'a> Solved<'a> {
    pub fn of(ir: &'a FunctionIr, frame: &'a Frame) -> Self {
        let mut kept = Kept::of(ir, frame);
        let registers = kept.solve();
        Self { kept, registers }
    }

    /// The addresses passed to a call or stored outside the frame that are one place alone.
    pub fn handed(&self) -> BTreeSet<i64> {
        let mut handed = BTreeSet::new();
        self.kept
            .walk(&self.registers, |_, stmt, state, registers| {
                let values = match &stmt.kind {
                    StmtKind::Call(Call {
                        args: Some(args), ..
                    }) => args.as_slice(),
                    StmtKind::Store { addr, value, .. } if state.stack(addr).is_none() => {
                        std::slice::from_ref(value)
                    }
                    _ => &[],
                };
                for value in values {
                    let mut held = self.kept.addresses(value, state, registers).into_iter();
                    if let (Some((start, Some(offset))), None) = (held.next(), held.next()) {
                        handed.extend(start.checked_add(offset));
                    }
                }
            });
        handed
    }

    /// The ranges of the frame that accesses through kept addresses make one object, each
    /// from the lowest byte reached or the address kept to the highest. `end_of` gives
    /// where an object starting at a slot ends when nothing says how far it is reached, and
    /// `handed_end` where one does whose address leaves the function, `indexed_end` where one
    /// does with an index added to it. `saves` is where a variadic function saves registers.
    pub fn ranges(
        &self,
        end_of: &dyn Fn(i64) -> i64,
        [handed_end, indexed_end]: [&dyn Fn(i64) -> i64; 2],
        bounded: &Bounded,
        saves: &[(i64, i64)],
    ) -> Vec<(i64, i64)> {
        let Self { kept, registers } = self;
        // What is added to the end of the saved registers may be negative.
        let lowest = |start: i64| {
            let area = saves.iter().find(|(_, end)| *end == start);
            area.map_or(start, |(saved, _)| *saved)
        };
        let mut ranges = Vec::new();
        let mut reach = |held: Held, width: Option<u8>| {
            for (start, offset) in held {
                let (low, high) = match offset.map(|offset| start.saturating_add(offset)) {
                    Some(at) => (
                        at,
                        width.map_or_else(
                            || end_of(at),
                            |width| at.saturating_add(i64::from(width)),
                        ),
                    ),
                    None => (lowest(start), end_of(start)),
                };
                if high <= 0 && (width.is_some() || low != start) {
                    ranges.push((low.min(start), high.max(start.saturating_add(1))));
                }
            }
        };
        let mut escaped = Held::new();
        kept.walk(registers, |at, stmt, state, registers| {
            match &stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    reach(kept.held(addr, state, registers), Some(*width));
                    if state.stack(addr).is_none() {
                        merge(&mut escaped, &kept.addresses(value, state, registers));
                    }
                    kept.lost(value, state, registers, &mut escaped);
                }
                StmtKind::Assign { value, .. } => {
                    kept.lost(value, state, registers, &mut escaped);
                }
                _ => {}
            }
            if let StmtKind::Call(Call {
                args: Some(args), ..
            }) = &stmt.kind
            {
                for (argument, arg) in args.iter().enumerate() {
                    let held = kept.held(arg, state, registers);
                    if !bounded.contains(&(at, argument)) {
                        merge(&mut escaped, &kept.addresses(arg, state, registers));
                    }
                    reach(held, None);
                }
            }
            let mut pending = super::frame_operands(stmt);
            while let Some(value) = pending.pop() {
                if let Expr::Load { addr, width, .. } = value {
                    reach(kept.held(addr, state, registers), Some(*width));
                }
                pending.extend(vlk_ir::ir::visit::children(value));
            }
        });
        // Whoever has such an address may reach all of the object it points into, and through
        // the addresses kept there.
        let mut pending: Vec<_> = escaped.into_iter().collect();
        let mut handed = BTreeSet::new();
        while let Some((start, offset)) = pending.pop() {
            let start = start.min(start.saturating_add(offset.unwrap_or(0)));
            if start >= 0 || !handed.insert((start, offset.is_none())) {
                continue;
            }
            let end = match offset {
                Some(_) => handed_end(start),
                None => indexed_end(start),
            };
            ranges.push((start, end));
            let inside = kept.slots.range(start..end.max(start));
            pending.extend(inside.flat_map(|(_, held)| held.clone()));
        }
        ranges.sort_unstable();
        ranges.dedup();
        ranges
    }
}
