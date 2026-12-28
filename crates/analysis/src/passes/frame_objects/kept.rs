//! What the function reaches through frame addresses it keeps in registers and frame
//! slots: a pointer into an object may reach all of it, so the slots reached from one
//! address are one object.

use std::collections::BTreeSet;
use std::collections::btree_map::{BTreeMap, Entry};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use super::buffers::Bounded;
use vlk_ir::ir::cfg::{Liveness, Place};
use vlk_ir::ir::frame::{Frame, State};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, RegRef, Stmt, StmtKind};

/// The frame addresses a value may point from, with how far past each it points,
/// or `None` where that is not one constant.
pub(super) type Held = BTreeMap<i64, Option<i64>>;

/// Adds an address with how far past it a value points. Gives what is known of that now, where
/// it changed.
fn add(held: &mut Held, start: i64, offset: Option<i64>) -> Option<Option<i64>> {
    match held.entry(start) {
        Entry::Vacant(entry) => {
            entry.insert(offset);
            Some(offset)
        }
        Entry::Occupied(mut entry) if entry.get().is_some() && *entry.get() != offset => {
            entry.insert(None);
            Some(None)
        }
        Entry::Occupied(_) => None,
    }
}

fn merge(into: &mut Held, from: &Held) {
    for (start, offset) in from {
        add(into, *start, *offset);
    }
}

fn past(offset: Option<i64>, delta: Option<i64>) -> Option<i64> {
    offset?.checked_add(delta?)
}

/// What a value may take an address from.
enum Source {
    Register(RegisterIndex),
    Slot(i64),
}

/// What holds addresses while [`Kept::solve`] finds them.
#[derive(Clone, Copy)]
enum Holder {
    /// The register on entry to the block.
    Entry(usize, RegisterIndex),
    /// What an assignment gives its register, by the number of the assignment.
    Assigned(usize),
    Slot(i64),
}

/// Who takes over what a holder holds, each with how much it adds.
type Uses = Vec<(Holder, Option<i64>)>;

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
        let mut found = Held::new();
        self.sources(value, state, Some(0), &mut |source, delta| {
            let held = match source {
                Source::Register(index) => registers.get(&index),
                Source::Slot(slot) => self.slots.get(&slot),
            };
            for (start, offset) in held.into_iter().flatten() {
                add(&mut found, *start, past(*offset, delta));
            }
        });
        found
    }

    /// Calls `see` with each source of the addresses `value` may point from and how much is
    /// added to them, beside `delta`.
    fn sources(
        &self,
        value: &Expr,
        state: &State,
        delta: Option<i64>,
        see: &mut dyn FnMut(Source, Option<i64>),
    ) {
        match value {
            Expr::Reg { index, width } if *width >= self.pointer * 8 => {
                see(Source::Register(*index), delta);
            }
            Expr::Load { addr, width, .. } if *width == self.pointer => {
                if let Some(slot) = state.stack(addr) {
                    see(Source::Slot(slot), delta);
                }
            }
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (value, Expr::Const(by, _)) | (Expr::Const(by, _), value) => {
                    self.sources(value, state, past(delta, Some(*by as i64)), see);
                }
                _ => {
                    self.sources(lhs, state, None, see);
                    self.sources(rhs, state, None, see);
                }
            },
            Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } => {
                let by = match rhs.as_ref() {
                    Expr::Const(by, _) => (*by as i64).checked_neg(),
                    _ => None,
                };
                self.sources(lhs, state, past(delta, by), see);
            }
            // A 32-bit address keeps its value under a mask of its bits.
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if self.pointer == 4 && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
                self.sources(lhs, state, delta, see);
            }
            Expr::Select(select) => {
                self.sources(&select.then, state, delta, see);
                self.sources(&select.els, state, delta, see);
            }
            _ => {}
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
        mut visit: impl FnMut(Place, &Stmt, &State, &BTreeMap<RegisterIndex, Held>),
    ) {
        for (block, registers) in registers.iter().enumerate() {
            let code = &self.ir.code.blocks[block];
            let Some(mut state) = self.frame.entry(block).cloned() else {
                continue;
            };
            let mut registers = registers.clone();
            for (position, stmt) in code.stmts.iter().enumerate() {
                let at = Place { block, position };
                visit(at, stmt, &state, &registers);
                let assigned = match &stmt.kind {
                    StmtKind::Assign { dest, value, .. } if self.takes_address(dest) => {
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
        }
    }

    fn takes_address(&self, dest: &RegRef) -> bool {
        dest.width >= self.pointer * 8 && dest.index != self.sp
    }

    /// What the registers may hold on entry to each block, `slots` growing by what is stored
    /// back. Each address is followed on its own from where the frame shows it to all that
    /// take it over.
    pub fn solve(&mut self) -> Vec<BTreeMap<RegisterIndex, Held>> {
        let cfg = vlk_ir::ir::cfg::Cfg::of(self.ir);
        let count = self.ir.code.blocks.len();
        let mut entries: Vec<BTreeMap<RegisterIndex, Held>> = vec![BTreeMap::new(); count];
        let mut flow = Flow::default();
        for block in 0..count {
            flow.read(self, block);
        }
        let Flow {
            entered,
            assigned,
            slots,
            mut news,
            left,
        } = flow;
        let live = std::cell::OnceCell::new();
        let mut held = vec![Held::new(); assigned.len()];
        while let Some((holder, start, offset)) = news.pop() {
            let into = match holder {
                Holder::Entry(block, register) => entries[block].entry(register).or_default(),
                Holder::Assigned(number) => &mut held[number],
                Holder::Slot(slot) => self.slots.entry(slot).or_default(),
            };
            let Some(offset) = add(into, start, offset) else {
                continue;
            };
            let (uses, leaves) = match holder {
                Holder::Entry(block, register) => {
                    let stays = left[block]
                        .as_ref()
                        .is_some_and(|written| !written.contains_key(&register));
                    let uses = entered.get(&(block, register));
                    (uses, stays.then_some((block, register)))
                }
                Holder::Assigned(number) => {
                    let (block, register, uses) = &assigned[number];
                    let stays = left[*block]
                        .as_ref()
                        .is_some_and(|written| written.get(register) == Some(&Some(number)));
                    (Some(uses), stays.then_some((*block, *register)))
                }
                Holder::Slot(slot) => (slots.get(&slot), None),
            };
            for (holder, delta) in uses.into_iter().flatten() {
                news.push((*holder, start, past(offset, *delta)));
            }
            if let Some((block, register)) = leaves {
                let live = live.get_or_init(|| Liveness::of(self.ir));
                let next = cfg.successors[block].iter();
                let next = next.filter(|next| live.enters(**next, register));
                news.extend(next.map(|next| (Holder::Entry(*next, register), start, offset)));
            }
        }
        entries
    }
}

/// The registers a block writes, each with the assignment that may give it an address.
type Written = FxHashMap<RegisterIndex, Option<usize>>;

/// How addresses go from one holder to the others.
#[derive(Default)]
struct Flow {
    entered: FxHashMap<(usize, RegisterIndex), Uses>,
    /// Each assignment that may give its register an address, with its block.
    assigned: Vec<(usize, RegisterIndex, Uses)>,
    slots: FxHashMap<i64, Uses>,
    /// The registers each block that is reached writes, with the assignment left at its end.
    left: Vec<Option<Written>>,
    /// The addresses to give to a holder.
    news: Vec<(Holder, i64, Option<i64>)>,
}

impl Flow {
    fn read(&mut self, kept: &Kept, block: usize) {
        let Some(mut state) = kept.frame.entry(block).cloned() else {
            self.left.push(None);
            return;
        };
        let mut written = Written::default();
        // The assignments whose value is known to come from the frame by this block alone.
        let mut framed = FxHashSet::default();
        for (position, stmt) in kept.ir.code.blocks[block].stmts.iter().enumerate() {
            let taken = match &stmt.kind {
                StmtKind::Assign { dest, value, .. } if kept.takes_address(dest) => {
                    Some((Holder::Assigned(self.assigned.len()), value))
                }
                StmtKind::Store {
                    addr, value, width, ..
                } if *width == kept.pointer => {
                    state.stack(addr).map(|slot| (Holder::Slot(slot), value))
                }
                _ => None,
            };
            let mut assigned = None;
            if let Some((holder, value)) = taken {
                let mut found = false;
                let mut from_frame = false;
                kept.sources(value, &state, Some(0), &mut |source, delta| {
                    let uses = match source {
                        Source::Slot(slot) => self.slots.entry(slot).or_default(),
                        Source::Register(register) => match written.get(&register) {
                            None => self.entered.entry((block, register)).or_default(),
                            Some(Some(number)) => {
                                from_frame |= framed.contains(number);
                                &mut self.assigned[*number].2
                            }
                            Some(None) => return,
                        },
                    };
                    found = true;
                    uses.push((holder, delta));
                });
                if !from_frame
                    && let Some(address) = state.stack(value).filter(|address| *address < 0)
                {
                    self.news.push((holder, address, Some(0)));
                    found = true;
                    from_frame = true;
                }
                if let (true, Holder::Assigned(number), StmtKind::Assign { dest, .. }) =
                    (found, holder, &stmt.kind)
                {
                    self.assigned.push((block, dest.index, Uses::new()));
                    assigned = Some((dest.index, number));
                    if from_frame {
                        framed.insert(number);
                    }
                }
            }
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                written.insert(register, None);
            });
            if let Some((register, number)) = assigned {
                written.insert(register, Some(number));
            }
            state.step(Place { block, position }, stmt);
        }
        self.left.push(Some(written));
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
                    StmtKind::Call(call) if let Some(args) = &call.args => args.as_slice(),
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
            if let Some(Call {
                args: Some(args), ..
            }) = stmt.call()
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
