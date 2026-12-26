//! The objects of the frame that a function reaches through its pointers.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use vlk_ir::ir::cfg::{Cfg, Forward, Place, agree, forward};
use vlk_ir::ir::def_use::Definitions;
use vlk_ir::ir::frame::{Cursor, Frame};
use vlk_ir::ir::visit::{for_each_write, statement_loads};
use vlk_ir::ir::{Expr, FunctionIr, MachineAccess, Stmt, StmtKind, VARIABLE_BASE};

/// Where the pointer in a register pointed when it was first given an address.
type Held = FxHashMap<RegisterIndex, i64>;

/// Finds the pointers into the frame: variables set once, and what is read back from a slot
/// that keeps an address. An address computed into any other register may be only a base
/// from which the compiler reaches several objects.
struct Pointers<'a> {
    frame: Cursor<'a>,
    definitions: &'a dyn Fn(RegisterIndex) -> usize,
    sp: RegisterIndex,
}

impl Pointers<'_> {
    /// Where the pointer that `expr` is counted from started.
    fn start(&mut self, held: &Held, at: Place, expr: &Expr) -> Option<i64> {
        match vlk_ir::ir::memory::split_offset(expr).0 {
            Expr::Reg { index, .. } => held.get(index).copied(),
            slot @ Expr::Load { .. } => {
                self.frame.before(at).stack(slot).filter(|start| *start < 0)
            }
            _ => None,
        }
    }

    /// The register `stmt` makes a pointer and where that starts.
    fn pointer(&mut self, held: &Held, at: Place, stmt: &Stmt) -> Option<(RegisterIndex, i64)> {
        let StmtKind::Assign { dest, value } = &stmt.kind else {
            return None;
        };
        let variable = dest.index >= VARIABLE_BASE;
        if dest.index == self.sp {
            return None;
        }
        let address = self.frame.before(at).stack(value)?;
        if variable && (self.definitions)(dest.index) != 1 {
            return None;
        }
        let start = self
            .start(held, at, value)
            .or((variable && address < 0).then_some(address))?;
        Some((dest.index, start))
    }
}

impl Forward for Pointers<'_> {
    type State = Held;

    fn step(&mut self, held: &mut Held, at: Place, stmt: &Stmt) {
        let pointer = self.pointer(held, at, stmt);
        if !held.is_empty() {
            for_each_write(stmt, |register| {
                held.remove(&register);
            });
        }
        held.extend(pointer);
        self.frame.step(at, stmt);
    }

    fn join(&self, held: &mut Held, other: &Held, _: usize) -> bool {
        agree(held, other)
    }
}

/// The ranges of the frame, counted from the stack pointer on entry, that accesses through
/// one pointer make one object: from where the pointer starts to the end of the last
/// access. The accesses to one, by whatever address, are several and share no byte.
pub(super) fn ranges(ir: &FunctionIr, frame: &Frame) -> Vec<(i64, i64)> {
    let definitions = std::cell::OnceCell::new();
    let definitions = |register| {
        let definitions = definitions.get_or_init(|| Definitions::new(&ir.code.blocks));
        definitions.of(register).len()
    };
    let mut pointers = Pointers {
        frame: frame.cursor(),
        definitions: &definitions,
        sp: vlk_arch::arch::stack_pointer(ir.isa),
    };
    let entries = forward(
        &mut pointers,
        &ir.code.blocks,
        &Cfg::of(ir),
        [(0, Held::default())],
    );
    let mut accesses: BTreeSet<(i64, i64)> = BTreeSet::new();
    let mut ends: BTreeMap<i64, i64> = BTreeMap::new();
    for (block, entry) in entries.into_iter().enumerate() {
        let Some(mut held) = entry else {
            continue;
        };
        for (position, stmt) in ir.code.blocks[block].stmts.iter().enumerate() {
            let at = Place { block, position };
            if stmt.machine_access() == MachineAccess::Unknown {
                return Vec::new();
            }
            let store = match &stmt.kind {
                StmtKind::Store { addr, width, .. } => Some((addr, *width)),
                _ => stmt
                    .machine_memory()
                    .map(|(addr, accessed)| (addr, accessed.bytes)),
            };
            for (addr, bytes) in statement_loads(stmt).into_iter().chain(store) {
                let Some(slot) = pointers.frame.before(at).stack(addr) else {
                    continue;
                };
                let Some(end) = slot.checked_add(i64::from(bytes)) else {
                    continue;
                };
                accesses.insert((slot, end));
                if let Some(start) = pointers.start(&held, at, addr)
                    && start <= slot
                    && end <= 0
                {
                    let last = ends.entry(start).or_insert(end);
                    *last = end.max(*last);
                }
            }
            pointers.step(&mut held, at, stmt);
        }
    }
    ends.into_iter()
        .filter(|&(start, end)| {
            let within: Vec<(i64, i64)> = accesses
                .iter()
                .copied()
                .filter(|(slot, after)| *slot < end && *after > start)
                .collect();
            within.len() >= 2
                && within
                    .iter()
                    .all(|(slot, after)| *slot >= start && *after <= end)
                && within.is_sorted_by(|(_, after), (slot, _)| after <= slot)
        })
        .collect()
}
