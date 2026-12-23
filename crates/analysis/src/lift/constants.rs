use rustc_hash::{FxHashMap, FxHashSet};

use crate::analysis::constant_data::table_entry;
use vlk_ir::ir::cfg::{Cfg, Forward, Place, forward, leaving};
use vlk_ir::ir::semantics::{Constant, constant};
use vlk_ir::ir::visit::low_word;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;

pub(super) type Known = FxHashMap<u16, Constant>;

type Slot = (u16, u64);

#[derive(Clone, Default, PartialEq)]
pub(super) struct Facts {
    pub registers: Known,
    slots: FxHashMap<Slot, Constant>,
    /// For each frame register, the lowest offset from it whose address
    /// the code has taken: what lies from there on may be written through
    /// the address.
    taken: FxHashMap<u16, u64>,
    /// The registers of `Rules::saved` written since entry, and the slots that hold what
    /// one held on entry.
    written: FxHashSet<u16>,
    saves: FxHashMap<Slot, u16>,
}

impl Facts {
    pub(super) fn of(registers: &Known) -> Self {
        Self {
            registers: registers.clone(),
            ..Self::default()
        }
    }

    /// What is known in code that is not reached from the entry.
    fn inside(rules: &Rules) -> Self {
        Self {
            written: rules.saved.iter().copied().collect(),
            ..Self::default()
        }
    }

    fn is_empty(&self) -> bool {
        self.registers.is_empty() && self.slots.is_empty()
    }

    fn meet(&mut self, other: &Self) {
        let agree = |(value, origin): &mut Constant, other: Option<&Constant>| {
            other.is_some_and(|(other, from)| {
                *origin = origin.either(*from);
                value == other
            })
        };
        self.registers
            .retain(|register, held| agree(held, other.registers.get(register)));
        self.slots
            .retain(|slot, held| agree(held, other.slots.get(slot)));
        self.written.extend(&other.written);
        self.saves
            .retain(|slot, register| other.saves.get(slot) == Some(register));
        for (register, offset) in &other.taken {
            let lowest = self.taken.entry(*register).or_insert(*offset);
            if (*offset as i64) < (*lowest as i64) {
                *lowest = *offset;
            }
        }
    }

    /// Adds what `kept` knows where nothing is known.
    fn supply(&mut self, kept: &Self) {
        for (register, value) in &kept.registers {
            self.registers.entry(*register).or_insert(*value);
        }
        for (slot, value) in &kept.slots {
            self.slots.entry(*slot).or_insert(*value);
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
        low_word(addr)
    } else {
        addr
    };
    match addr {
        Expr::Reg { index, width: 64 } if frame.contains(index) => Some((*index, 0)),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Reg { index, width: 64 }, Expr::Const(offset, _)) if frame.contains(index) => {
                Some((*index, *offset))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Whether a store of `width` bytes at `stored` writes some of the word of `bytes` bytes
/// at `slot`.
fn overlaps(stored: Slot, width: u8, slot: Slot, bytes: u8) -> bool {
    let distance = stored.1.wrapping_sub(slot.1) as i64;
    stored.0 == slot.0 && -i64::from(width) < distance && distance < i64::from(bytes)
}

#[derive(Clone, Default)]
pub(super) struct Rules {
    pub at_entry: Known,
    /// Registers that hold one value through a function once its entry code
    /// has set it: a read of one is written as the value, which its reload
    /// from the frame keeps.
    pub fixed: &'static [u16],
    pub frame: &'static [u16],
    /// The `fixed` registers a function may use for anything else and then
    /// saves: only a reload of what one held on entry keeps the value, as
    /// nothing after it reads the register.
    pub saved: &'static [u16],
    /// Whether what is known is written into the statements: a known value
    /// assigned as the constant, a load of a word the image fixes as the
    /// word.
    pub folds: bool,
    /// Whether the convention makes its calls through a register, so that
    /// one resolved to its function is no more notable than a direct call.
    pub calls_through_registers: bool,
}

pub(super) fn frame_load(frame: &[u16], expr: &Expr) -> bool {
    let expr = low_word(expr);
    let based = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if frame.contains(index));
    matches!(expr, Expr::Load { addr, .. }
        if based(addr) || matches!(addr.as_ref(), Expr::Bin { lhs, .. } if based(lhs)))
}

/// The constant `expr` computes, where its registers are known. Under
/// rules that fold, a word the image fixes is known too.
pub(super) fn value(known: &Facts, expr: &Expr, image: &Image, rules: &Rules) -> Option<Constant> {
    constant(
        expr,
        &|register| known.registers.get(&register).copied(),
        &|load| {
            let Expr::Load { addr, width, .. } = load else {
                return None;
            };
            if !rules.folds || *width != vlk_arch::arch::pointer_bytes(image.isa) {
                return None;
            }
            match slot(rules.frame, addr, image) {
                Some(slot) => known.slots.get(&slot).copied(),
                None => value(known, addr, image, rules)
                    .and_then(|(address, _)| table_entry(image, address))
                    .and_then(|entry| constant(&entry, &|_| None, &|_| None)),
            }
        },
    )
}

/// Whether `read` loads what `register` held on entry.
fn restores(known: &Facts, register: u16, read: &Expr, image: &Image, rules: &Rules) -> bool {
    matches!(low_word(read), Expr::Load { addr, width, .. }
        if *width == vlk_arch::arch::pointer_bytes(image.isa)
            && slot(rules.frame, addr, image)
                .is_some_and(|slot| known.saves.get(&slot) == Some(&register)))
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
        } if rules.fixed.contains(&dest.index)
            && frame_load(rules.frame, read)
            && value(known, read, image, rules).is_none()
            && (!rules.saved.contains(&dest.index)
                || restores(known, dest.index, read, image, rules)) => {}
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
                && let Some((register, offset)) = slot(rules.frame, low_word(assigned), image)
            {
                let lowest = known.taken.entry(register).or_insert(offset);
                if (offset as i64) < (*lowest as i64) {
                    *lowest = offset;
                }
            }
            if rules.saved.contains(&dest.index) {
                known.written.insert(dest.index);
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
                let moved = slot(rules.frame, low_word(assigned), image);
                known.saves = std::mem::take(&mut known.saves)
                    .into_iter()
                    .flat_map(|((base, offset), register)| {
                        let kept = (base != dest.index).then_some((base, offset));
                        let new = moved
                            .filter(|moved| moved.0 == base)
                            .map(|(_, by)| (dest.index, offset.wrapping_sub(by)));
                        [kept, new]
                            .into_iter()
                            .flatten()
                            .map(move |slot| (slot, register))
                    })
                    .collect();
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
                known
                    .saves
                    .retain(|saved, _| !overlaps(slot, *width, *saved, bytes));
                if let Expr::Reg { index, .. } = low_word(stored)
                    && *width == bytes
                    && rules.saved.contains(index)
                    && !known.written.contains(index)
                {
                    known.saves.insert(slot, *index);
                }
                let stored = value(known, stored, image, rules).filter(|_| *width == bytes);
                known
                    .slots
                    .retain(|known, _| !overlaps(slot, *width, *known, bytes));
                if let Some((value, origin)) = stored {
                    let value = value & vlk_ir::ir::semantics::mask(u32::from(bytes) * 8);
                    known.slots.insert(slot, (value, origin));
                }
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

struct Solve<'a> {
    image: &'a Image,
    rules: &'a Rules,
    kept: &'a Facts,
}

impl Forward for Solve<'_> {
    type State = Facts;

    fn step(&mut self, known: &mut Facts, at: Place, stmt: &Stmt) {
        if at.position == 0 && at.block != 0 {
            known.supply(self.kept);
        }
        apply(known, stmt, self.image, self.rules);
    }

    fn join(&self, known: &mut Facts, other: &Facts, _: usize) -> bool {
        let before = known.clone();
        known.meet(other);
        *known != before
    }
}

fn solve(
    image: &Image,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
    rules: &Rules,
    kept: &Facts,
) -> (Reached, Reached) {
    let mut analysis = Solve { image, rules, kept };
    let starts = blocks.iter().enumerate().filter_map(|(index, block)| {
        if index == 0 {
            Some((index, Facts::of(&rules.at_entry)))
        } else {
            extra_targets
                .contains(&block.start)
                .then(|| (index, kept.clone()))
        }
    });
    let mut begins = forward(&mut analysis, blocks, &Cfg::normal(blocks), starts);
    for begin in begins.iter_mut().skip(1).flatten() {
        begin.supply(kept);
    }
    let ends = leaving(&mut analysis, blocks, begins.clone());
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
    let mut kept = Facts::inside(rules);
    let (begins, ends) = solve(image, blocks, extra_targets, rules, &kept);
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
            && values.all(|value| value.0 == first.0)
        {
            kept.registers.insert(*register, *first);
        }
    }
    // A word the first block stores in the frame stays there where no
    // later block stores to its slot, moves the register that addresses
    // it, or may write it through an address the code took.
    let bytes = vlk_arch::arch::pointer_bytes(image.isa);
    let later = || blocks.iter().skip(1).flat_map(|block| &block.stmts);
    if let Some(Some(first)) = ends.first() {
        for (&(register, offset), value) in &first.slots {
            let moved = later().any(|stmt| {
                matches!(&stmt.kind, StmtKind::Assign { dest, value, .. }
                    if dest.index == register && !frame_load(rules.frame, value))
            });
            let stored = later().any(|stmt| {
                matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
                if slot(rules.frame, addr, image).is_some_and(|stored| {
                    overlaps(stored, *width, (register, offset), bytes)
                }))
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
