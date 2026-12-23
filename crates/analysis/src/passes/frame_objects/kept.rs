//! What the function reaches through frame addresses it keeps in frame slots and
//! loads back: a pointer into an object may reach all of it, so the slots reached
//! from one address are one object.

use std::collections::BTreeMap;

use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};

use crate::passes::stack_origins::{Origins, origin, transfer};

/// The frame addresses a value may point from, with how far past each it points,
/// or `None` where that is not one constant.
type Held = BTreeMap<i64, Option<i64>>;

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

struct Kept<'a> {
    ir: &'a FunctionIr,
    /// The bytes of an address.
    pointer: u8,
    entries: &'a [Option<Origins>],
    /// What each slot may hold, wherever in the function it is read.
    slots: BTreeMap<i64, Held>,
}

impl Kept<'_> {
    fn held(&self, value: &Expr, state: &Origins, registers: &BTreeMap<u16, Held>) -> Held {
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
            Expr::Load { addr, width, .. } if *width == self.pointer => origin(addr, state)
                .flatten()
                .and_then(|slot| self.slots.get(&slot).cloned())
                .unwrap_or_default(),
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (value, Expr::Const(delta)) | (Expr::Const(delta), value) => {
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
            } => match rhs.as_ref() {
                Expr::Const(delta) => past(lhs, (*delta as i64).checked_neg()),
                _ => past(lhs, None),
            },
            // A 32-bit address keeps its value under a mask of its bits.
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if self.pointer == 4 && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => {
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

    /// Calls `visit` on each statement reached with what the registers hold before it.
    fn walk(
        &self,
        registers: &[BTreeMap<u16, Held>],
        mut visit: impl FnMut(&Stmt, &Origins, &BTreeMap<u16, Held>),
        mut leave: impl FnMut(usize, BTreeMap<u16, Held>),
    ) {
        for (position, block) in self.ir.blocks.iter().enumerate() {
            let Some(mut state) = self.entries.get(position).cloned().flatten() else {
                continue;
            };
            let mut registers = registers[position].clone();
            for stmt in &block.stmts {
                visit(stmt, &state, &registers);
                let assigned = match &stmt.kind {
                    StmtKind::Assign { dest, value, .. } if dest.width >= self.pointer * 8 => {
                        Some((dest.index, self.held(value, &state, &registers)))
                    }
                    _ => None,
                };
                vlk_ir::ir::visit::for_each_write(stmt, |register| {
                    registers.remove(&register);
                });
                if let Some((dest, held)) = assigned.filter(|(_, held)| !held.is_empty()) {
                    registers.insert(dest, held);
                }
                transfer(stmt, &mut state);
            }
            leave(position, registers);
        }
    }

    /// What the registers may hold on entry to each block, `slots` growing by what
    /// is stored back.
    fn solve(&mut self) -> Vec<BTreeMap<u16, Held>> {
        let successors = vlk_ir::ir::cfg::Cfg::of(self.ir).successors;
        let mut entries = vec![BTreeMap::new(); self.ir.blocks.len()];
        loop {
            let mut stored: Vec<(i64, Held)> = Vec::new();
            let mut left = Vec::new();
            self.walk(
                &entries,
                |stmt, state, registers| {
                    if let StmtKind::Store {
                        addr, value, width, ..
                    } = &stmt.kind
                        && *width == self.pointer
                        && let Some(Some(slot)) = origin(addr, state)
                    {
                        stored.push((slot, self.held(value, state, registers)));
                    }
                },
                |position, registers| left.push((position, registers)),
            );
            let mut changed = false;
            for (slot, held) in stored {
                if !held.is_empty() {
                    changed |= merge(self.slots.entry(slot).or_default(), &held);
                }
            }
            for (position, registers) in left {
                for &next in &successors[position] {
                    for (register, held) in &registers {
                        changed |= merge(entries[next].entry(*register).or_default(), held);
                    }
                }
            }
            if !changed {
                return entries;
            }
        }
    }
}

/// The ranges of the frame that accesses through kept addresses make one object, each
/// from the lowest byte reached or the address kept to the highest. `end_of` gives
/// where an object starting at a slot ends when nothing says how far it is reached.
pub(super) fn ranges(
    ir: &FunctionIr,
    entries: &[Option<Origins>],
    end_of: &dyn Fn(i64) -> i64,
) -> Vec<(i64, i64)> {
    let mut kept = Kept {
        ir,
        pointer: vlk_arch::arch::pointer_bytes(ir.isa),
        entries,
        slots: BTreeMap::new(),
    };
    for (block, entry) in ir.blocks.iter().zip(entries) {
        let Some(mut state) = entry.clone() else {
            continue;
        };
        for stmt in &block.stmts {
            if let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
                && *width == kept.pointer
                && let Some(Some(slot)) = origin(addr, &state)
                && let Some(Some(address)) = origin(value, &state)
                && address < 0
            {
                merge(
                    kept.slots.entry(slot).or_default(),
                    &Held::from([(address, Some(0))]),
                );
            }
            transfer(stmt, &mut state);
        }
    }
    if kept.slots.is_empty() {
        return Vec::new();
    }
    let registers = kept.solve();
    let mut ranges = Vec::new();
    let mut reach = |held: Held, width: Option<u8>| {
        for (start, offset) in held {
            let (low, high) = match offset.map(|offset| start.saturating_add(offset)) {
                Some(at) => (
                    at,
                    width.map_or_else(|| end_of(at), |width| at.saturating_add(i64::from(width))),
                ),
                None => (start, end_of(start)),
            };
            if high <= 0 && (width.is_some() || low != start) {
                ranges.push((low.min(start), high.max(start.saturating_add(1))));
            }
        }
    };
    kept.walk(
        &registers,
        |stmt, state, registers| {
            if let StmtKind::Store { addr, width, .. } = &stmt.kind {
                reach(kept.held(addr, state, registers), Some(*width));
            }
            if let StmtKind::Call(Call {
                args: Some(args), ..
            }) = &stmt.kind
            {
                for arg in args {
                    reach(kept.held(arg, state, registers), None);
                }
            }
            let mut pending = super::frame_operands(stmt);
            while let Some(value) = pending.pop() {
                if let Expr::Load { addr, width, .. } = value {
                    reach(kept.held(addr, state, registers), Some(*width));
                }
                pending.extend(vlk_ir::ir::visit::children(value));
            }
        },
        |_, _| {},
    );
    ranges.sort_unstable();
    ranges.dedup();
    ranges
}
