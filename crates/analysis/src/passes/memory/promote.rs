//! Slots of the frame that hold one value at a time, turned into variables.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg::{Cfg, Forward, Place, common, forward, opaque, visit};
use vlk_ir::ir::frame::{Address, Base, Cursor, Frame, State, VolatileSlots};
use vlk_ir::ir::visit::{children_mut, statement_loads};
use vlk_ir::ir::{Expr, FunctionIr, RegRef, Stmt, StmtKind};

use super::forward::{below, part};
use super::writes::Writes;

/// Turns each slot of the function's own frame that is stored whole before it or a part of
/// it is loaded, on every path, into variables, but for those read after an exception.
/// Settles the frame first.
pub fn promote_frame_slots(ir: &mut FunctionIr) {
    crate::observer::checked("passes::memory::promote_frame_slots", ir, |ir| {
        let ends_here = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::ExceptionReturn);
        if ir.code.blocks.iter().any(opaque)
            || ir
                .code
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(ends_here)
        {
            return;
        }
        crate::passes::frame_slots::settle(ir);
        while promote(ir) {}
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
    frame.visit(&ir.code.blocks, |state, _, stmt| {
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
        known &= !state.escaped_after(stmt);
    });
    if !known {
        return Vec::new();
    }
    // A system may go on after a trap, in code no path shows to run.
    let unreached =
        (ir.code.blocks.iter().enumerate()).filter(|(at, _)| frame.entry(*at).is_none());
    for (block, code) in unreached {
        let mut state = frame.start().clone();
        for (position, stmt) in code.stmts.iter().enumerate() {
            let stored = match &stmt.kind {
                StmtKind::Store { addr, width, .. } => Some((addr, *width)),
                _ => None,
            };
            let touched = statement_loads(stmt).into_iter().chain(stored);
            machine.extend(
                touched.filter_map(|(addr, bytes)| Some((state.value(addr).in_frame()?, bytes))),
            );
            state.step(Place { block, position }, stmt);
        }
    }
    // The parts of an object the function has a pointer to stay together.
    let pointed = |at: Address| {
        at.base == Base::Stack
            && ir
                .frame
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
            || ir.frame.debug_locals.iter().all(|local| {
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
                && super::private_place(at, bytes, spills)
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
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        if matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Machine { .. }) {
            let writes = Writes::of(stmt, state, ir.declaration.convention);
            slots.retain(|(at, bytes)| writes.leaves(*at, *bytes));
        }
    });
    slots
}

/// The slots stored on every path to a place.
struct Initialized<'a> {
    frame: Cursor<'a>,
}

impl Forward for Initialized<'_> {
    type State = FxHashSet<Slot>;

    fn step(&mut self, stored: &mut FxHashSet<Slot>, at: Place, stmt: &Stmt) {
        let state = self.frame.before(at);
        if let StmtKind::Store { addr, width, .. } = &stmt.kind
            && let Some(slot) = state.value(addr).in_frame()
        {
            stored.insert((slot, *width));
        }
        self.frame.step(at, stmt);
    }

    fn join(&self, stored: &mut FxHashSet<Slot>, other: &FxHashSet<Slot>, _: usize) -> bool {
        common(stored, other)
    }

    fn unwind(&mut self, _: &mut FxHashSet<Slot>, _: Place, _: &Stmt) {}
}

/// Whether slots are left that found no register free: those of this round are variables of
/// their own now, which frees theirs.
fn promote(ir: &mut FunctionIr) -> bool {
    let cfg = Cfg::of(ir);
    // Code an exception leads to reads what the slot held at the call, which a variable set
    // again in the same block does not keep.
    let pads: FxHashSet<usize> = (0..ir.code.blocks.len())
        .flat_map(|block| cfg.landing_pads(block))
        .copied()
        .collect();
    let after_pads = cfg.after(pads.iter().copied());
    let frame = Frame::of(ir);
    let slots = slots(ir, &frame);
    if slots.is_empty() {
        return false;
    }
    let mut initialized = Initialized {
        frame: frame.cursor(),
    };
    let entries = forward(
        &mut initialized,
        &ir.code.blocks,
        &cfg,
        [(0, FxHashSet::default())],
    );
    // Whether each slot is stored before every load of it.
    let mut set: BTreeMap<Slot, bool> = slots.into_iter().map(|slot| (slot, true)).collect();
    let mut cursor = frame.cursor();
    visit(
        &mut initialized,
        &ir.code.blocks,
        &entries,
        |stored, place, stmt| {
            let state = cursor.before(place);
            let unwound = pads.contains(&place.block) || after_pads[place.block];
            for (addr, bytes) in statement_loads(stmt) {
                if let Some(at) = state.value(addr).in_frame()
                    && let Some((slot, ..)) = holding(&set, at, bytes)
                    && (unwound || !stored.contains(&slot))
                {
                    set.insert(slot, false);
                }
            }
            cursor.step(place, stmt);
        },
    );
    set.retain(|_, set| *set);
    let registers: BTreeMap<Slot, RegisterIndex> = set
        .keys()
        .copied()
        .zip(vlk_ir::ir::visit::unused_temporaries(ir))
        .collect();
    if registers.is_empty() {
        return false;
    }
    let left = registers.len() < set.len();
    let calls = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::Call(_)));
    let big_endian = ir.big_endian;
    for (block, code) in ir.code.blocks.iter_mut().enumerate() {
        if frame.entry(block).is_none() {
            continue;
        }
        for (position, stmt) in code.stmts.iter_mut().enumerate() {
            let place = Place { block, position };
            let original = stmt.clone();
            let state = cursor.before(place);
            let stored = match &stmt.kind {
                StmtKind::Store { addr, width, .. } => state
                    .value(addr)
                    .in_frame()
                    .and_then(|slot| registers.get(&(slot, *width))),
                _ => None,
            };
            for operand in stmt.operands_mut() {
                read(operand, state, &registers, big_endian);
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
            cursor.step(place, &original);
        }
    }
    let mut split: Vec<RegisterIndex> = registers.values().copied().collect();
    split.sort_unstable();
    crate::ssa::split_variables(ir, &split);
    if calls {
        let bytes: FxHashMap<RegisterIndex, u8> = registers
            .iter()
            .map(|((_, bytes), register)| (*register, *bytes))
            .collect();
        for (variable, source) in &ir.code.variable_registers {
            if let Some(&bytes) = bytes.get(source) {
                let ty = vlk_types::types::CType::Int {
                    bytes,
                    signed: false,
                };
                ir.types.value_types.insert(*variable, ty);
            }
        }
    }
    // The first variable of a slot stands for the slot, which leaves the register free.
    let mut first: FxHashMap<RegisterIndex, RegisterIndex> = FxHashMap::default();
    for (variable, source) in &mut ir.code.variable_registers {
        if split.binary_search(source).is_ok() {
            *source = *first.entry(*source).or_insert(*variable);
        }
    }
    left
}

fn read(
    expr: &mut Expr,
    state: &State,
    registers: &BTreeMap<Slot, RegisterIndex>,
    big_endian: bool,
) {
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
