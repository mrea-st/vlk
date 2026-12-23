//! Slots of the frame that hold one value at a time, turned into variables.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg::{Cfg, Forward, Place, common, forward, opaque, visit};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State};
use vlk_ir::ir::visit::{children_mut, statement_loads};
use vlk_ir::ir::{Expr, FunctionIr, RegRef, Stmt, StmtKind};

use super::forward::loaded;
use super::writes::Writes;

/// Turns each slot of the function's own frame that is stored before it is loaded on every
/// path, each time whole, into variables, but for those read after an exception. Settles the frame
/// first.
pub fn promote_frame_slots(ir: &mut FunctionIr) {
    crate::passes::checked("passes::memory::promote_frame_slots", ir, |ir| {
        let ends_here =
            |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Trap(_) | StmtKind::ExceptionReturn);
        if ir.keeps_further_arguments
            || ir.blocks.iter().any(opaque)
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

/// The slots that nothing but whole loads and stores of them touches, in order.
fn slots(ir: &FunctionIr, frame: &Frame) -> Vec<Slot> {
    let spills = super::spill_range(ir);
    let mut accessed: FxHashSet<Slot> = FxHashSet::default();
    let mut machine: Vec<Slot> = Vec::new();
    let mut known = true;
    frame.visit(&ir.blocks, |state, place, stmt| {
        let store = match &stmt.kind {
            StmtKind::Store { addr, width, .. } => Some((addr, *width)),
            _ => None,
        };
        for (addr, bytes) in statement_loads(stmt).into_iter().chain(store) {
            let at = state.value(addr);
            known &= !at.may_point() || at.stack().is_some();
            accessed.extend(at.in_frame().map(|at| (at, bytes)));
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
    let mut slots: Vec<Slot> = accessed
        .iter()
        .copied()
        .filter(|&(at, bytes)| {
            matches!(bytes, 1 | 2 | 4 | 8)
                && super::private_slot(at.offset, bytes, spills)
                && !pointed(at)
                && machine
                    .iter()
                    .all(|&(other, width)| other.apart(width, at, bytes))
                && accessed.iter().all(|&(other, width)| {
                    (other, width) == (at, bytes) || other.apart(width, at, bytes)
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
    let mut slots = slots(ir, &frame);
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
    let mut unset: FxHashSet<Slot> = FxHashSet::default();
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
                    && (unwound || !stored.contains(&(at, bytes)))
                {
                    unset.insert((at, bytes));
                }
            }
        },
    );
    slots.retain(|slot| !unset.contains(slot));
    let registers: FxHashMap<Slot, u16> = slots
        .into_iter()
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
    for (block, states) in ir.blocks.iter_mut().zip(states) {
        for (stmt, state) in block.stmts.iter_mut().zip(states) {
            for operand in stmt.operands_mut() {
                read(operand, &state, &registers);
            }
            if let Stmt {
                at,
                kind: StmtKind::Store { addr, value, width },
            } = stmt
                && let Some(slot) = state.value(addr).in_frame()
                && let Some(&index) = registers.get(&(slot, *width))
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

fn read(expr: &mut Expr, state: &State, registers: &FxHashMap<Slot, u16>) {
    if let Expr::Load {
        addr,
        width,
        signed,
    } = expr
        && let Some(at) = state.value(addr).in_frame()
        && let Some(&register) = registers.get(&(at, *width))
    {
        *expr = loaded(
            &Expr::reg(register, width.saturating_mul(8)),
            *width,
            *signed,
        );
        return;
    }
    for child in children_mut(expr) {
        read(child, state, registers);
    }
}
