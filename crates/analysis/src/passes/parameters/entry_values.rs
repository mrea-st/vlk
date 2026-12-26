//! Which registers and slots of the frame hold what a parameter was on entry.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, Forward, Place, forward};
use vlk_ir::ir::frame::{Address, Base, Cursor, Frame, Rules, State as FrameState, VolatileSlots};
use vlk_ir::ir::visit::statement_writes_register;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;

use crate::passes::memory::writes::Writes;

/// The low `bits` of what the parameter in the register `param` was on entry, and
/// zeros above them, or on some ways what the parameter has there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Held {
    pub param: RegisterIndex,
    pub bits: u8,
}

impl Held {
    fn low(self, bits: u8) -> Self {
        Self {
            bits: self.bits.min(bits),
            ..self
        }
    }

    /// What holds where one way leaves `self` and another `other`.
    fn join(self, other: Self) -> Option<Self> {
        (self.param == other.param).then(|| self.low(other.bits))
    }
}

/// Where a value can be copied to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Copy {
    Register(RegisterIndex),
    Slot(Address),
}

/// What is known at a place of the function.
#[derive(Clone)]
pub(super) struct State {
    pub frame: FrameState,
    held: Known,
}

#[derive(Clone, Default)]
struct Known {
    registers: FxHashMap<RegisterIndex, Held>,
    /// Each with the bytes stored there.
    slots: FxHashMap<Address, (u8, Held)>,
}

impl State {
    pub fn register(&self, register: RegisterIndex) -> Option<Held> {
        self.held.registers.get(&register).copied()
    }

    /// The register or slot `expr` reads, with what it holds where `expr` reads no more
    /// than was put there.
    pub fn read(&self, expr: &Expr) -> Option<(Copy, Option<Held>)> {
        self.held.read(expr, &self.frame)
    }

    /// What `expr` is of a parameter.
    pub fn value(&self, expr: &Expr) -> Option<Held> {
        self.held.value(expr, &self.frame)
    }

    fn step(&mut self, at: Place, stmt: &Stmt, values: &EntryValues) {
        let (convention, volatile) = (values.convention, &values.volatile);
        self.held.step(at, stmt, &self.frame, convention, volatile);
        self.frame.step(at, stmt);
    }
}

impl Known {
    fn read(&self, expr: &Expr, frame: &FrameState) -> Option<(Copy, Option<Held>)> {
        match expr {
            Expr::Reg { index, .. } => {
                Some((Copy::Register(*index), self.registers.get(index).copied()))
            }
            Expr::Load { addr, width, .. } => {
                let at = frame.value(addr).in_frame()?;
                let held = self.slots.get(&at).filter(|(bytes, _)| width <= bytes);
                Some((Copy::Slot(at), held.map(|(_, held)| *held)))
            }
            _ => None,
        }
    }

    fn value(&self, expr: &Expr, frame: &FrameState) -> Option<Held> {
        match expr {
            Expr::Reg { width, .. } => Some(self.read(expr, frame)?.1?.low(*width)),
            Expr::Load { width, signed, .. } if !signed || *width == 8 => {
                Some(self.read(expr, frame)?.1?.low(width * 8))
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => match rhs.as_ref() {
                Expr::Const(mask @ (0xff | 0xffff | 0xffff_ffff), _) => {
                    Some(self.value(lhs, frame)?.low(mask.count_ones() as u8))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn step(
        &mut self,
        at: Place,
        stmt: &Stmt,
        frame: &FrameState,
        convention: Convention,
        volatile: &VolatileSlots,
    ) {
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value } => self
                .value(value, frame)
                .map(|held| (dest.index, held.low(dest.width))),
            _ => None,
        };
        let stored = match &stmt.kind {
            StmtKind::Store { addr, value, width } => frame
                .value(addr)
                .in_frame()
                .filter(|slot| !volatile.hold(*slot, *width))
                .zip(self.value(value, frame))
                .map(|(slot, held)| (slot, (*width, held.low(width.saturating_mul(8))))),
            _ => None,
        };
        if !self.slots.is_empty() {
            let writes = Writes::of(stmt, frame, convention);
            // An address counted from where this statement set the stack pointer before, in a
            // loop, is counted from elsewhere now.
            self.slots.retain(|slot, (bytes, _)| {
                writes.leaves(*slot, *bytes)
                    && !matches!(slot.base, Base::Moved { at: moved, .. } if moved == at)
            });
        }
        let registers = &mut self.registers;
        registers.retain(|register, _| !statement_writes_register(stmt, *register));
        self.registers.extend(assigned);
        self.slots.extend(stored);
    }
}

/// What holds as each block is entered.
pub(super) struct EntryValues {
    frame: Frame,
    volatile: VolatileSlots,
    convention: Convention,
    entries: Vec<Option<Known>>,
}

struct Follow<'a> {
    frame: Cursor<'a>,
    volatile: &'a VolatileSlots,
    convention: Convention,
}

impl Forward for Follow<'_> {
    type State = Known;

    fn step(&mut self, known: &mut Known, at: Place, stmt: &Stmt) {
        let state = self.frame.before(at);
        known.step(at, stmt, state, self.convention, self.volatile);
        self.frame.step(at, stmt);
    }

    fn join(&self, known: &mut Known, other: &Known, _: usize) -> bool {
        let registers = join(&mut known.registers, &other.registers, |held, other| {
            held.join(*other)
        });
        let slots = join(&mut known.slots, &other.slots, |(bytes, held), other| {
            (*bytes == other.0).then_some((*bytes, held.join(other.1)?))
        });
        registers || slots
    }

    fn unwind(&mut self, known: &mut Known, at: Place, call: &Stmt) {
        let state = self.frame.before(at);
        known.step(at, call, state, self.convention, self.volatile);
        for register in call.lost_unwinding() {
            known.registers.remove(&register);
        }
    }
}

/// Keeps in `known` what `of` finds for the places `other` holds too, and says whether
/// anything changed.
fn join<K: Eq + std::hash::Hash, V: PartialEq>(
    known: &mut FxHashMap<K, V>,
    other: &FxHashMap<K, V>,
    of: impl Fn(&V, &V) -> Option<V>,
) -> bool {
    let mut changed = false;
    known.retain(|place, held| {
        let joined = other.get(place).and_then(|other| of(held, other));
        changed |= joined.as_ref() != Some(held);
        joined.map(|joined| *held = joined).is_some()
    });
    changed
}

impl EntryValues {
    pub fn of(ir: &FunctionIr) -> Self {
        let cfg = Cfg::of(ir);
        let frame = Frame::new(&ir.code.blocks, &cfg, Rules::of(ir));
        let volatile = VolatileSlots::of(ir);
        let known = Known {
            registers: ir
                .declaration
                .params
                .iter()
                .map(|param| {
                    let param = param.index;
                    (param, Held { param, bits: 64 })
                })
                .collect(),
            slots: FxHashMap::default(),
        };
        let mut follow = Follow {
            frame: frame.cursor(),
            volatile: &volatile,
            convention: ir.declaration.convention,
        };
        let entries = forward(&mut follow, &ir.code.blocks, &cfg, [(0, known)]);
        Self {
            frame,
            volatile,
            convention: ir.declaration.convention,
            entries,
        }
    }

    fn entry(&self, block: usize) -> Option<State> {
        Some(State {
            frame: self.frame.entry(block)?.clone(),
            held: self.entries[block].clone()?,
        })
    }

    /// Gives `see` each statement a path from the entry leads to and what is known
    /// before it.
    pub fn visit(&self, blocks: &[Block], mut see: impl FnMut(&State, &Stmt)) {
        for (block, body) in blocks.iter().enumerate() {
            let Some(mut state) = self.entry(block) else {
                continue;
            };
            for (position, stmt) in body.stmts.iter().enumerate() {
                see(&state, stmt);
                state.step(Place { block, position }, stmt, self);
            }
        }
    }

    /// Lets `edit` change each statement [`Self::visit`] shows.
    pub fn edit(&self, blocks: &mut [Block], mut edit: impl FnMut(&State, &mut Stmt)) {
        for (block, body) in blocks.iter_mut().enumerate() {
            let Some(mut state) = self.entry(block) else {
                continue;
            };
            for (position, stmt) in body.stmts.iter_mut().enumerate() {
                let before = stmt.clone();
                edit(&state, stmt);
                state.step(Place { block, position }, &before, self);
            }
        }
    }
}
