use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use crate::lift::constant_data::fixed_load;
use vlk_ir::ir::cfg::{Cfg, Forward, Place, forward, leaving};
use vlk_ir::ir::semantics::{Constant, constant};
use vlk_ir::ir::visit::low_word;
use vlk_ir::ir::{Block, Call, Expr, MachineAccess, Stmt, StmtKind};
use vlk_loader::loader::Image;

pub(super) type Known = FxHashMap<RegisterIndex, Constant>;

type Slot = (RegisterIndex, u64);

#[derive(Clone, Default, PartialEq)]
pub(super) struct Facts {
    pub registers: Known,
    slots: FxHashMap<Slot, Constant>,
    /// For each frame register, the lowest offset from it whose address
    /// the code has taken: what lies from there on may be written through
    /// the address.
    taken: FxHashMap<RegisterIndex, u64>,
    /// The registers of `Rules::saved` written since entry, and the slots that hold what
    /// one held on entry.
    written: FxHashSet<RegisterIndex>,
    saves: FxHashMap<Slot, RegisterIndex>,
    /// The other `Rules::fixed` registers, with the offsets from a frame register at which
    /// the function stores each.
    stored: FxHashSet<(RegisterIndex, u64)>,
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

    /// How many facts are held of the kinds that joins only drop, and of those they add.
    fn sizes(&self) -> [usize; 2] {
        [
            self.registers.len() + self.slots.len() + self.saves.len(),
            self.written.len() + self.stored.len() + self.taken.len(),
        ]
    }

    /// Keeps what `other` knows alike, and tells whether that changed anything.
    fn meet(&mut self, other: &Self) -> bool {
        let before = self.sizes();
        let mut changed = false;
        let mut agree = |(value, origin): &mut Constant, other: Option<&Constant>| {
            other.is_some_and(|(other, from)| {
                changed |= vlk_ir::ir::cfg::replace(origin, origin.either(*from));
                value == other
            })
        };
        self.registers
            .retain(|register, held| agree(held, other.registers.get(register)));
        self.slots
            .retain(|slot, held| agree(held, other.slots.get(slot)));
        self.written.extend(&other.written);
        self.stored.extend(&other.stored);
        self.saves
            .retain(|slot, register| other.saves.get(slot) == Some(register));
        for (register, offset) in &other.taken {
            let lowest = self.taken.entry(*register).or_insert(*offset);
            if (*offset as i64) < (*lowest as i64) {
                *lowest = *offset;
                changed = true;
            }
        }
        changed || self.sizes() != before
    }

    /// Adds what `kept` knows where nothing is known.
    fn supply(&mut self, kept: &Self) {
        self.stored.extend(&kept.stored);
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
fn slot(frame: &[RegisterIndex], addr: &Expr, image: &Image) -> Option<Slot> {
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
    stored.0 == slot.0 && !vlk_ir::ir::memory::apart(64, (stored.1, width), (slot.1, bytes))
}

#[derive(Clone, Default)]
pub(super) struct Rules {
    pub at_entry: Known,
    /// Registers that hold one value through a function once its entry code
    /// has set it: a read of one is written as the value, which its reload
    /// from the frame keeps.
    pub fixed: &'static [RegisterIndex],
    pub frame: &'static [RegisterIndex],
    /// The `fixed` registers a function may use for anything else and then
    /// saves: only a reload of what one held on entry keeps the value, as
    /// nothing after it reads the register.
    pub saved: &'static [RegisterIndex],
    /// Where, from the stack pointer, the code a call goes through may store the other
    /// `fixed` registers for the function to reload.
    pub stored_by_calls: Option<u64>,
    /// Whether what is known is written into the statements: a known value
    /// assigned as the constant, a load of a word the image fixes as the
    /// word.
    pub folds: bool,
    /// Whether the convention makes its calls through a register, so that
    /// one resolved to its function is no more notable than a direct call.
    pub calls_through_registers: bool,
}

pub(super) fn frame_load(frame: &[RegisterIndex], expr: &Expr) -> bool {
    let expr = low_word(expr);
    let based = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if frame.contains(index));
    matches!(expr, Expr::Load { addr, .. }
        if based(addr) || matches!(addr.as_ref(), Expr::Bin { lhs, .. } if based(lhs)))
}

/// The constant `expr` computes, where its registers are known. Under
/// rules that fold, a word the image fixes is known too, and under any the pointer to a
/// guard routine.
pub(super) fn value(known: &Facts, expr: &Expr, image: &Image, rules: &Rules) -> Option<Constant> {
    constant(
        expr,
        &|register| known.registers.get(&register).copied(),
        &|load| {
            let Expr::Load {
                addr,
                width,
                signed,
            } = load
            else {
                return None;
            };
            if *width != vlk_arch::arch::pointer_bytes(image.isa) {
                return None;
            }
            if !image.guards.is_empty()
                && let Some((slot, _)) = value(known, addr, image, rules)
                && let Some(routine) = image.guard_at(slot)
            {
                return Some((routine, vlk_ir::ir::Origin::Address));
            }
            if !rules.folds {
                return None;
            }
            match slot(rules.frame, addr, image) {
                Some(slot) => known.slots.get(&slot).copied(),
                None => value(known, addr, image, rules)
                    .and_then(|(address, _)| {
                        fixed_load(image, &Expr::address(address), *width, *signed)
                    })
                    .and_then(|fixed| constant(&fixed, &|_| None, &|_| None)),
            }
        },
    )
}

/// Whether `read` loads what `register` held before: on entry where the function may use
/// it for anything else, or else where it was stored.
fn restores(
    known: &Facts,
    register: RegisterIndex,
    read: &Expr,
    image: &Image,
    rules: &Rules,
) -> bool {
    let Expr::Load { addr, width, .. } = low_word(read) else {
        return false;
    };
    if *width != vlk_arch::arch::pointer_bytes(image.isa) {
        return false;
    }
    slot(rules.frame, addr, image).is_some_and(|slot| {
        if rules.saved.contains(&register) {
            known.saves.get(&slot) == Some(&register)
        } else {
            known.stored.contains(&(register, slot.1)) || rules.stored_by_calls == Some(slot.1)
        }
    })
}

/// The register of `Rules::fixed` a statement stores in the frame, and the offset.
pub(super) fn stores_fixed(
    stmt: &Stmt,
    image: &Image,
    rules: &Rules,
) -> Option<(RegisterIndex, u64)> {
    let StmtKind::Store {
        addr, value, width, ..
    } = &stmt.kind
    else {
        return None;
    };
    let Expr::Reg { index, .. } = low_word(value) else {
        return None;
    };
    (*width == vlk_arch::arch::pointer_bytes(image.isa) && rules.fixed.contains(index))
        .then(|| slot(rules.frame, addr, image))
        .flatten()
        .map(|(_, offset)| (*index, offset))
}

/// A call keeps known what its convention or callee's summary says it does not change.
/// Under rules that fold, a word stored to a frame slot is known until something may
/// write the slot.
pub(super) fn apply(known: &mut Facts, stmt: &Stmt, image: &Image, rules: &Rules) {
    known.stored.extend(stores_fixed(stmt, image, rules));
    match stmt {
        Stmt {
            kind: StmtKind::Assign {
                dest, value: read, ..
            },
            ..
        } if rules.fixed.contains(&dest.index)
            && value(known, read, image, rules).is_none()
            && restores(known, dest.index, read, image, rules) => {}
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
            kind: StmtKind::Call(call),
            ..
        } => {
            let Call {
                convention,
                clobbers,
                outputs,
                ..
            } = &**call;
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
            let writes = match (&stmt.kind, stmt.machine_access()) {
                (StmtKind::Unsupported { .. }, _) | (_, MachineAccess::Unknown) => true,
                (_, MachineAccess::Known(accessed)) => accessed.writes,
                (_, MachineAccess::None) => false,
            };
            if writes {
                known.forget_taken();
            }
        }
    }
}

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
        known.meet(other)
    }
}

/// What is known where each block begins, with `kept` in every block that lacks it. None
/// for a block no branch was followed into. With `cases`, those at `extra_targets` that are
/// no landing pads begin with what every jump to an address the code computes leaves.
fn solve(
    analysis: &mut Solve<'_>,
    blocks: &[Block],
    cfg: &Cfg,
    extra_targets: &FxHashSet<u64>,
    cases: bool,
) -> Vec<Option<Facts>> {
    let Solve { image, rules, kept } = *analysis;
    let mut entered = Facts::of(&rules.at_entry);
    entered.stored.clone_from(&kept.stored);
    let jumps = |block: &Block| {
        let last = block.stmts.last().map(|stmt| &stmt.kind);
        matches!(last, Some(StmtKind::BrIndirect { .. }))
    };
    let cases = cases && blocks.iter().any(jumps);
    let mut jumped = None;
    let mut begins = loop {
        let start = |(index, block): (usize, &Block)| {
            if index == 0 {
                return Some((index, entered.clone()));
            }
            let case = cases && !image.landing_pads.contains_key(&block.start);
            let begin = if case { jumped.as_ref() } else { Some(kept) };
            let begin = begin.filter(|_| extra_targets.contains(&block.start))?;
            Some((index, begin.clone()))
        };
        let begins = forward(
            analysis,
            blocks,
            cfg,
            blocks.iter().enumerate().filter_map(start),
        );
        let left = (blocks.iter().zip(&begins).enumerate())
            .filter(|(_, (block, _))| cases && jumps(block))
            .filter_map(|(index, (block, begin))| {
                let mut known = begin.clone()?;
                for (position, stmt) in block.stmts.iter().enumerate() {
                    let at = Place {
                        block: index,
                        position,
                    };
                    analysis.step(&mut known, at, stmt);
                }
                Some(known)
            })
            .reduce(|mut known, other| {
                known.meet(&other);
                known
            });
        if left == jumped {
            break begins;
        }
        jumped = left;
    };
    for begin in begins.iter_mut().skip(1).flatten() {
        begin.supply(kept);
    }
    begins
}

/// A register that keeps one value through the function, where the blocks setting it
/// agree, has it in every block, including jump-table cases and unreachable blocks. Every
/// block that runs and writes it, but for a call or a reload of what it held, has to leave it
/// known: it may hold a variable instead.
pub(super) fn entries(
    image: &Image,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
    rules: &Rules,
) -> FxHashMap<u64, Facts> {
    entries_with(image, blocks, extra_targets, rules, false)
}

/// The same once all blocks are built, where the cases of a switch begin with what the jumps
/// through its table leave.
pub(super) fn entries_with_cases(
    image: &Image,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
    rules: &Rules,
) -> FxHashMap<u64, Facts> {
    entries_with(image, blocks, extra_targets, rules, true)
}

fn entries_with(
    image: &Image,
    blocks: &[Block],
    extra_targets: &FxHashSet<u64>,
    rules: &Rules,
    cases: bool,
) -> FxHashMap<u64, Facts> {
    let mut kept = Facts::inside(rules);
    kept.stored = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| stores_fixed(stmt, image, rules))
        .collect();
    let cfg = Cfg::normal(blocks);
    let mut analysis = Solve {
        image,
        rules,
        kept: &kept,
    };
    let begins = solve(&mut analysis, blocks, &cfg, extra_targets, cases);
    if rules.fixed.is_empty() && !rules.folds {
        return by_start(blocks, begins, &kept);
    }
    let ends = leaving(&mut analysis, blocks, begins.clone());
    for register in rules.fixed {
        let mut values = ends
            .iter()
            .flatten()
            .filter_map(|known| known.registers.get(register));
        let left_unknown = blocks.iter().zip(&ends).any(|(block, end)| {
            end.as_ref()
                .is_some_and(|known| !known.registers.contains_key(register))
                && block.stmts.iter().any(|stmt| {
                    let keeps = match &stmt.kind {
                        StmtKind::Assign { value, .. } => {
                            restores(&kept, *register, value, image, rules)
                        }
                        StmtKind::Call(_) => true,
                        _ => false,
                    };
                    !keeps && vlk_ir::ir::visit::statement_writes_register(stmt, *register)
                })
        });
        if !left_unknown
            && let Some(first) = values.next()
            && let Some(joined) = values.try_fold(*first, |(value, origin), (other, from)| {
                (value == *other).then(|| (value, origin.either(*from)))
            })
        {
            kept.registers.insert(*register, joined);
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
        let mut analysis = Solve {
            image,
            rules,
            kept: &kept,
        };
        solve(&mut analysis, blocks, &cfg, extra_targets, cases)
    };
    by_start(blocks, begins, &kept)
}

/// The facts that tell anything by the start of their block, with `kept` in one no branch
/// was followed into.
fn by_start(blocks: &[Block], begins: Vec<Option<Facts>>, kept: &Facts) -> FxHashMap<u64, Facts> {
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
