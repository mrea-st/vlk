//! Slots of the frame that hold one value at a time, turned into variables.

use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg::{Cfg, Forward, Place, common, forward, opaque, visit};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State, VolatileSlots};
use vlk_ir::ir::visit::{children_mut, statement_loads};
use vlk_ir::ir::{Expr, FunctionIr, RegRef, Stmt, StmtKind};

use super::forward::{below, part};
use super::writes::Writes;

/// Turns each slot of the function's own frame that is stored whole before it or a part of
/// it is loaded, on every path, into variables, but for those read after an exception.
/// Settles the frame first.
pub fn promote_frame_slots(ir: &mut FunctionIr) {
    crate::passes::checked("passes::memory::promote_frame_slots", ir, |ir| {
        let ends_here =
            |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Trap(_) | StmtKind::ExceptionReturn);
        if ir.blocks.iter().any(opaque)
            || ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(ends_here)
        {
            return;
        }
        crate::passes::frame_slots::settle(ir);
        promote(ir);
    });
}

type Slot = (Address, u8);

/// The one of `slots` that holds the `bytes` at `at`, and how far into it they start.
fn holding<T>(slots: &BTreeMap<Slot, T>, at: Address, bytes: u8) -> Option<(Slot, &T, u8)> {
    let ((start, size), found) = slots.range(..=(at, u8::MAX)).next_back()?;
    let within = u8::try_from(at.offset.checked_sub(start.offset)?).ok()?;
    (start.base == at.base && within.checked_add(bytes)? <= *size).then_some((
        (*start, *size),
        found,
        within,
    ))
}

/// The slots that nothing but stores of them whole and loads inside them touches, in order.
fn slots(ir: &FunctionIr, frame: &Frame) -> Vec<Slot> {
    let spills = super::spill_range(ir);
    let volatile = VolatileSlots::of(ir);
    let mut stored: FxHashSet<Slot> = FxHashSet::default();
    let mut loaded: FxHashSet<Slot> = FxHashSet::default();
    let mut machine: Vec<Slot> = Vec::new();
    let mut known = true;
    frame.visit(&ir.blocks, |state, place, stmt| {
        let mut access = |addr: &Expr, bytes: u8, slots: &mut FxHashSet<Slot>| {
            let at = state.value(addr);
            known &= !at.may_point() || at.stack().is_some();
            slots.extend(at.in_frame().map(|at| (at, bytes)));
        };
        for (addr, bytes) in statement_loads(stmt) {
            access(addr, bytes, &mut loaded);
        }
        if let StmtKind::Store { addr, width, .. } = &stmt.kind {
            access(addr, *width, &mut stored);
        }
        if let Some((addr, reached)) = stmt.machine_memory() {
            let at = state.value(addr);
            known &= !at.may_point() || at.stack().is_some();
            machine.extend(at.in_frame().map(|at| (at, reached.bytes)));
        }
        let mut after = state.clone();
        after.step(place, stmt);
        known &= !after.escaped();
    });
    if !known {
        return Vec::new();
    }
    // The parts of an object the function has a pointer to stay together.
    let pointed = |at: Address| {
        at.base == Base::Stack
            && ir
                .pointed_ranges
                .iter()
                .any(|(start, end)| (*start..*end).contains(&at.offset))
    };
    let inside = |(part, width): Slot, (at, bytes): Slot| {
        part.base == at.base
            && part.offset >= at.offset
            && part.offset + i64::from(width) <= at.offset + i64::from(bytes)
    };
    // A structure the debug information declares keeps its members.
    let one_value = |(at, bytes): Slot| {
        at.base != Base::Stack
            || ir.debug_locals.iter().all(|local| {
                let end = i128::from(local.slot) + i128::from(local.size);
                end <= i128::from(at.offset)
                    || i128::from(at.offset) + i128::from(bytes) <= i128::from(local.slot)
                    || local.ty.integer().is_some()
                    || local.ty.is_pointer()
            })
    };
    let mut slots: Vec<Slot> = stored
        .iter()
        .copied()
        .filter(|&(at, bytes)| {
            matches!(bytes, 1 | 2 | 4 | 8)
                && super::private_slot(at.offset, bytes, spills)
                && !pointed(at)
                && !volatile.hold(at, bytes)
                && machine
                    .iter()
                    .all(|&(other, width)| other.apart(width, at, bytes))
                && stored.iter().all(|&(other, width)| {
                    (other, width) == (at, bytes) || other.apart(width, at, bytes)
                })
                && loaded.iter().all(|&(other, width)| {
                    (other, width) == (at, bytes)
                        || other.apart(width, at, bytes)
                        || inside((other, width), (at, bytes)) && one_value((at, bytes))
                })
        })
        .collect();
    slots.sort_unstable();
    frame.visit(&ir.blocks, |state, place, stmt| {
        if matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Machine { .. }) {
            let writes = Writes::of(stmt, place, state, ir.convention);
            slots.retain(|(at, bytes)| writes.leaves(*at, *bytes));
        }
    });
    slots
}

/// The slots stored on every path to a place.
struct Initialized<'a> {
    frame: &'a Frame,
    state: Option<State>,
}

impl Initialized<'_> {
    fn state(&mut self, at: Place) -> &mut State {
        if at.position == 0 {
            self.state = self.frame.entry(at.block).cloned();
        }
        self.state
            .as_mut()
            .expect("a block that is entered has a frame")
    }
}

impl Forward for Initialized<'_> {
    type State = FxHashSet<Slot>;

    fn step(&mut self, stored: &mut FxHashSet<Slot>, at: Place, stmt: &Stmt) {
        let state = self.state(at);
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(slot) = state.value(addr).in_frame()
        {
            stored.insert((slot, *width));
        }
        state.step(at, stmt);
    }

    fn join(&self, stored: &mut FxHashSet<Slot>, other: &FxHashSet<Slot>, _: usize) -> bool {
        common(stored, other)
    }

    fn unwind(&mut self, _: &mut FxHashSet<Slot>, _: Place, _: &Stmt) {}
}

fn promote(ir: &mut FunctionIr) {
    let cfg = Cfg::of(ir);
    // Code an exception leads to reads what the slot held at the call, which a variable set
    // again in the same block does not keep.
    let pads: FxHashSet<usize> = (0..ir.blocks.len())
        .flat_map(|block| cfg.landing_pads(block))
        .copied()
        .collect();
    let after_pads = cfg.after(pads.iter().copied());
    let frame = Frame::new(&ir.blocks, &cfg, Rules::of(ir));
    let slots = slots(ir, &frame);
    if slots.is_empty() {
        return;
    }
    let mut initialized = Initialized {
        frame: &frame,
        state: None,
    };
    let entries = forward(
        &mut initialized,
        &ir.blocks,
        &cfg,
        [(0, FxHashSet::default())],
    );
    // Whether each slot is stored before every load of it.
    let mut set: BTreeMap<Slot, bool> = slots.into_iter().map(|slot| (slot, true)).collect();
    let mut states: Vec<Vec<State>> = vec![Vec::new(); ir.blocks.len()];
    frame.visit(&ir.blocks, |state, place, _| {
        states[place.block].push(state.clone())
    });
    visit(
        &mut initialized,
        &ir.blocks,
        &entries,
        |stored, place, stmt| {
            let state = &states[place.block][place.position];
            let unwound = pads.contains(&place.block) || after_pads[place.block];
            for (addr, bytes) in statement_loads(stmt) {
                if let Some(at) = state.value(addr).in_frame()
                    && let Some((slot, ..)) = holding(&set, at, bytes)
                    && (unwound || !stored.contains(&slot))
                {
                    set.insert(slot, false);
                }
            }
        },
    );
    let registers: BTreeMap<Slot, u16> = set
        .into_iter()
        .filter_map(|(slot, set)| set.then_some(slot))
        .zip(vlk_ir::ir::visit::unused_temporaries(ir))
        .collect();
    if registers.is_empty() {
        return;
    }
    let calls = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)));
    let big_endian = ir.big_endian;
    for (block, states) in ir.blocks.iter_mut().zip(states) {
        for (stmt, state) in block.stmts.iter_mut().zip(states) {
            let stored = match &stmt.kind {
                StmtKind::Store { addr, width, .. } => state
                    .value(addr)
                    .in_frame()
                    .and_then(|slot| registers.get(&(slot, *width))),
                _ => None,
            };
            for operand in stmt.operands_mut() {
                read(operand, &state, &registers, big_endian);
            }
            if let Stmt {
                at,
                kind: StmtKind::Store { value, width, .. },
            } = stmt
                && let Some(&index) = stored
            {
                let width = width.saturating_mul(8);
                *stmt = Stmt {
                    at: *at,
                    kind: StmtKind::Assign {
                        dest: RegRef { index, width },
                        value: crate::passes::copies::truncated(value, width),
                    },
                };
            }
        }
    }
    let mut split: Vec<u16> = registers.values().copied().collect();
    split.sort_unstable();
    crate::ssa::split_variables(ir, &split);
    if calls {
        let bytes: FxHashMap<u16, u8> = registers
            .iter()
            .map(|((_, bytes), register)| (*register, *bytes))
            .collect();
        for (variable, source) in &ir.variable_registers {
            if let Some(&bytes) = bytes.get(source) {
                let ty = vlk_types::types::CType::Int {
                    bytes,
                    signed: false,
                };
                ir.value_types.insert(*variable, ty);
            }
        }
    }
}

fn read(expr: &mut Expr, state: &State, registers: &BTreeMap<Slot, u16>, big_endian: bool) {
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(at) = state.value(addr).in_frame()
        && let Some(((_, size), &register, within)) = holding(registers, at, *width)
    {
        let whole = Expr::reg(register, size.saturating_mul(8));
        let below = below((size, within), *width, big_endian);
        *expr = part(&whole, below, *width, *signed);
        return;
    }
    for child in children_mut(expr) {
        read(child, state, registers, big_endian);
    }
}
