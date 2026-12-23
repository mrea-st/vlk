use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;

pub(super) type Known = FxHashMap<u16, u64>;

type Slot = (u16, u64);

#[derive(Clone, Default, PartialEq)]
pub(super) struct Facts {
    pub registers: Known,
    slots: FxHashMap<Slot, u64>,
    /// For each frame register, the lowest offset from it whose address
    /// the code has taken: what lies from there on may be written through
    /// the address.
    taken: FxHashMap<u16, u64>,
}

impl Facts {
    pub(super) fn of(registers: &Known) -> Self {
        Self {
            registers: registers.clone(),
            ..Self::default()
        }
    }

    fn is_empty(&self) -> bool {
        self.registers.is_empty() && self.slots.is_empty()
    }

    fn meet(&mut self, other: &Self) {
        self.registers
            .retain(|register, value| other.registers.get(register) == Some(value));
        self.slots
            .retain(|slot, value| other.slots.get(slot) == Some(value));
        for (register, offset) in &other.taken {
            let lowest = self.taken.entry(*register).or_insert(*offset);
            if (*offset as i64) < (*lowest as i64) {
                *lowest = *offset;
            }
        }
    }

    fn forget_taken(&mut self) {
        let taken = &self.taken;
        self.slots.retain(|(register, offset), _| {
            taken
                .get(register)
                .is_none_or(|lowest| (*offset as i64) < (*lowest as i64))
        });
    }
}

/// The frame slot `addr` names. A 32-bit address kept to its width names
/// the slot it would without the mask.
fn slot(frame: &[u16], addr: &Expr, image: &Image) -> Option<Slot> {
    let addr = if vlk_arch::arch::pointer_bytes(image.isa) == 4 {
        word(addr)
    } else {
        addr
    };
    match addr {
        Expr::Reg { index, width: 64 } if frame.contains(index) => Some((*index, 0)),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width: 64 }, Expr::Const(offset)) if frame.contains(index) => {
                Some((*index, *offset))
            }
            _ => None,
        },
        _ => None,
    }
}

#[derive(Clone, Default)]
pub(super) struct Rules {
    pub at_entry: Known,
    /// Registers that hold one value through a function once its entry code
    /// has set it: a read of one is written as the value, which its reload
    /// from the frame keeps.
    pub fixed: &'static [u16],
    pub frame: &'static [u16],
    /// Registers a function saves in its frame and reads back: one read
    /// back from the frame is taken to hold what it held before, as a
    /// `fixed` one is.
    pub saved: &'static [u16],
    /// Whether what is known is written into the statements: a known value
    /// assigned as the constant, a load of a word the image fixes as the
    /// word.
    pub folds: bool,
    /// Whether the convention makes its calls through a register, so that
    /// one resolved to its function is no more notable than a direct call.
    pub calls_through_registers: bool,
}

/// `expr` without the mask that keeps a 32-bit register's value to its
/// width.
pub(super) fn word(expr: &Expr) -> &Expr {
    match expr {
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => lhs,
        expr => expr,
    }
}

pub(super) fn frame_load(frame: &[u16], expr: &Expr) -> bool {
    let expr = word(expr);
    let based = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if frame.contains(index));
    matches!(expr, Expr::Load { addr, .. }
        if based(addr) || matches!(addr.as_ref(), Expr::Bin { lhs, .. } if based(lhs)))
}

/// The constant `expr` computes, where its registers are known. Under
/// rules that fold, a word the image fixes is known too.
pub(super) fn value(known: &Facts, expr: &Expr, image: &Image, rules: &Rules) -> Option<u64> {
    match expr {
        Expr::Const(value) => Some(*value),
        Expr::Reg { index, width } => known.registers.get(index).map(|value| {
            if *width < 64 {
                value & vlk_ir::ir::semantics::mask(u32::from(*width))
            } else {
                *value
            }
        }),
        Expr::Bin { op, lhs, rhs } => match (
            value(known, lhs, image, rules),
            value(known, rhs, image, rules),
        ) {
            (Some(lhs), Some(rhs)) => vlk_ir::ir::semantics::scalar(*op, lhs, rhs, 64),
            _ => None,
        },
        Expr::Load { addr, width, .. }
            if rules.folds && *width == vlk_arch::arch::pointer_bytes(image.isa) =>
        {
            match slot(rules.frame, addr, image) {
                Some(slot) => known.slots.get(&slot).copied(),
                None => value(known, addr, image, rules)
                    .and_then(|address| image.fixed_table_entry(address)),
            }
        }
        _ => None,
    }
}

/// A call keeps known what its convention or callee's summary says it does not change.
/// Under rules that fold, a word stored to a frame slot is known until something may
/// write the slot.
pub(super) fn apply(known: &mut Facts, stmt: &Stmt, image: &Image, rules: &Rules) {
    match stmt {
        Stmt {
            kind: StmtKind::Assign {
                dest, value: read, ..
            },
            ..
        } if (rules.saved.contains(&dest.index) || rules.fixed.contains(&dest.index))
            && frame_load(rules.frame, read)
            && value(known, read, image, rules).is_none() => {}
        Stmt {
            kind:
                StmtKind::Assign {
                    dest,
                    value: assigned,
                    ..
                },
            ..
        } => {
            if rules.folds
                && !rules.frame.contains(&dest.index)
                && let Some((register, offset)) = slot(rules.frame, word(assigned), image)
            {
                let lowest = known.taken.entry(register).or_insert(offset);
                if (offset as i64) < (*lowest as i64) {
                    *lowest = offset;
                }
            }
            match value(known, assigned, image, rules).filter(|_| dest.width == 64) {
                Some(value) => known.registers.insert(dest.index, value),
                None => known.registers.remove(&dest.index),
            };
            // The slots are named from the register as it was.
            if rules.frame.contains(&dest.index) {
                known
                    .slots
                    .retain(|(register, _), _| *register != dest.index);
                known.taken.remove(&dest.index);
            }
        }
        Stmt {
            kind:
                StmtKind::Store {
                    addr,
                    value: stored,
                    width,
                    ..
                },
            ..
        } if rules.folds => match slot(rules.frame, addr, image) {
            Some(slot) => {
                let bytes = vlk_arch::arch::pointer_bytes(image.isa);
                match value(known, stored, image, rules).filter(|_| *width == bytes) {
                    Some(value) => known.slots.insert(
                        slot,
                        value & vlk_ir::ir::semantics::mask(u32::from(bytes) * 8),
                    ),
                    None => known.slots.remove(&slot),
                };
            }
            None if value(known, addr, image, rules).is_none() => known.forget_taken(),
            None => {}
        },
        Stmt {
            kind:
                StmtKind::Call(Call {
                    convention,
                    clobbers,
                    outputs,
                    ..
                }),
            ..
        } => {
            known.registers.retain(|register, _| {
                rules.fixed.contains(register)
                    || !(convention.clobbers_register(*clobbers, *register)
                        || outputs.iter().any(|output| output.dest.index == *register))
            });
            known.forget_taken();
        }
        stmt => {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                known.registers.remove(&register);
            });
        }
    }
}

/// What is known where each block begins and ends, with `kept` in every
/// block that lacks it. None for a block no branch was followed into.
type Reached = Vec<Option<Facts>>;

fn solve(
    image: &Image,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
    rules: &Rules,
    kept: &Facts,
) -> (Reached, Reached) {
    let predecessors = super::flag_predecessors(blocks);
    let mut begins: Reached = vec![None; blocks.len()];
    let mut ends: Reached = vec![None; blocks.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (index, block) in blocks.iter().enumerate() {
            let begin = if index == 0 {
                Some(Facts::of(&rules.at_entry))
            } else if extra_targets.contains(&block.start) {
                Some(kept.clone())
            } else {
                let mut reached = predecessors[index]
                    .iter()
                    .filter_map(|before| ends[*before].as_ref());
                reached.next().map(|first| {
                    let mut common = first.clone();
                    for other in reached {
                        common.meet(other);
                    }
                    for (register, value) in &kept.registers {
                        common.registers.entry(*register).or_insert(*value);
                    }
                    for (slot, value) in &kept.slots {
                        common.slots.entry(*slot).or_insert(*value);
                    }
                    common
                })
            };
            let Some(begin) = begin else {
                continue;
            };
            if begins[index].as_ref() == Some(&begin) {
                continue;
            }
            let mut end = begin.clone();
            for stmt in &block.stmts {
                apply(&mut end, stmt, image, rules);
            }
            begins[index] = Some(begin);
            ends[index] = Some(end);
            changed = true;
        }
    }
    (begins, ends)
}

/// A register that keeps one value through the function, where the blocks setting it
/// agree, has it in every block, including jump-table cases and unreachable blocks. One
/// the convention does not give on entry needs every block that runs and writes it to
/// leave it known: a callee-saved register may hold a variable instead.
pub(super) fn entries(
    image: &Image,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
    rules: &Rules,
) -> FxHashMap<u64, Facts> {
    let (begins, ends) = solve(image, blocks, extra_targets, rules, &Facts::default());
    let mut kept = Facts::default();
    for register in rules.fixed {
        let mut values = ends
            .iter()
            .flatten()
            .filter_map(|known| known.registers.get(register));
        let left_unknown = !rules.at_entry.contains_key(register)
            && blocks.iter().zip(&ends).any(|(block, end)| {
                end.as_ref()
                    .is_some_and(|known| !known.registers.contains_key(register))
                    && block
                        .stmts
                        .iter()
                        .any(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *register))
            });
        if !left_unknown
            && let Some(first) = values.next()
            && values.all(|value| value == first)
        {
            kept.registers.insert(*register, *first);
        }
    }
    // A word the first block stores in the frame stays there where no
    // later block stores to its slot, moves the register that addresses
    // it, or may write it through an address the code took.
    let later = || blocks.iter().skip(1).flat_map(|block| &block.stmts);
    if let Some(Some(first)) = ends.first() {
        for (&(register, offset), value) in &first.slots {
            let moved = later().any(|stmt| {
                matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
                    if dest.index == register && !frame_load(rules.frame, value))
            });
            let stored = later().any(|stmt| {
                matches!(&stmt.kind, StmtKind::Store { addr, .. }
                    if slot(rules.frame, addr, image) == Some((register, offset)))
            });
            let reached = ends.iter().flatten().any(|known| {
                known
                    .taken
                    .get(&register)
                    .is_some_and(|lowest| (offset as i64) >= (*lowest as i64))
            });
            if !moved && !stored && !reached {
                kept.slots.insert((register, offset), *value);
            }
        }
    }
    let begins = if kept.is_empty() {
        begins
    } else {
        solve(image, blocks, extra_targets, rules, &kept).0
    };
    blocks
        .iter()
        .zip(begins)
        .filter_map(|(block, begin)| {
            Some(begin.unwrap_or_else(|| kept.clone()))
                .filter(|known| !known.is_empty())
                .map(|known| (block.start, known))
        })
        .collect()
}

#[cfg(test)]
mod tests;
