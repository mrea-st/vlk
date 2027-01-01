//! Functions that round their stack pointer down further than their callers align it.
//!
//! How far the rounding moves the stack pointer, and with it the distance from the
//! locals to the arguments, is not known. Where nothing it computes depends
//! on that, the function works the same from any alignment, and is read from
//! one that is chosen for it.

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Place, analysis, forward, replace};
use vlk_ir::ir::visit::{collect_reads, low_word, statement_writes_register, substitute_values};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Select, Stmt, StmtKind};
use vlk_types::types::{Convention, EntryAlignment};

use crate::ssa::ranges::{self, Fact};

/// The alignment that puts the arguments at a multiple of `rounded`, or of the 16 bytes
/// compilers keep, past the return address where the stack holds one.
fn chosen(isa: Isa, rounded: u32) -> EntryAlignment {
    let modulus = u64::from(rounded.max(16));
    let address = match isa {
        Isa::I386 => 4,
        Isa::X86_64 => 8,
        _ => 0,
    };
    EntryAlignment {
        residue: (modulus - address) % modulus,
        modulus,
    }
}

/// Chooses the alignment on entry of a function that rounds its stack pointer down to
/// more than what is known of it, where the choice shows nowhere.
pub(super) fn choose_alignment(ir: &mut FunctionIr) {
    if ir.code.blocks.iter().any(vlk_ir::ir::cfg::opaque) {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let roundings = ir.code.blocks.iter().enumerate().flat_map(|(block, code)| {
        (0..code.stmts.len()).filter_map(move |at| {
            let place = Place {
                block,
                position: at,
            };
            Some((place, rounding(&code.stmts, at, sp)?))
        })
    });
    // Memory taken from the stack may be rounded as well, below the rounded frame.
    let (taken, frame): (Vec<_>, Vec<_>) = roundings.partition(|(_, rounding)| rounding.taken);
    let (([(place, rounding)], _) | ([], [(place, rounding)])) = (&frame[..], &taken[..]) else {
        return;
    };
    let rounded = rounding.multiple;
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let known = ir.frame.entry_alignment.map_or(1, |entry| entry.modulus);
    let follow = Follow {
        sp,
        narrow,
        multiple: rounded,
        masked: rounding.masked.then_some(*place),
        saved: Saved::default(),
    };
    if u64::from(rounded) > known
        && follow.unobserved(&ir.code.blocks, &Cfg::of(ir), ir.declaration.convention)
    {
        ir.frame.entry_alignment = Some(chosen(ir.isa, rounded));
    }
}

/// How a statement rounds the stack pointer down.
struct Rounding {
    multiple: u32,
    /// Whether it masks the stack pointer, or else adds what takes it to the multiple.
    masked: bool,
    /// Whether it lowers the stack pointer by what is not known before.
    taken: bool,
}

/// How the statement `at` of a block rounds the stack pointer down, by a mask or by the bits
/// a multiple leaves, either of which the block may compute first.
fn rounding(stmts: &[Stmt], at: usize, sp: RegisterIndex) -> Option<Rounding> {
    let StmtKind::Assign { dest, value, .. } = &stmts[at].kind else {
        return None;
    };
    if dest.index != sp {
        return None;
    }
    let value = computed(&stmts[..at], value, sp, 3);
    let mut masked = &value;
    while let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = masked
        && let Expr::Const(mask, _) = rhs.as_ref()
    {
        let multiple = (*mask as u32).wrapping_neg();
        if multiple > 1 && multiple.is_power_of_two() {
            return Some(Rounding {
                multiple,
                masked: true,
                taken: super::allocations::subtracts(lhs),
            });
        }
        masked = lhs;
    }
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = masked
    else {
        return None;
    };
    let pointer = |expr: &Expr| matches!(expr, Expr::Reg { index, .. } if *index == sp);
    fn word(expr: &Expr) -> &Expr {
        match expr {
            Expr::SignExtend { value, width: 4 } => low_word(value),
            _ => low_word(expr),
        }
    }
    let down = match (lhs.as_ref(), rhs.as_ref()) {
        (base, down) | (down, base) if pointer(base) => word(down),
        _ => return None,
    };
    let Expr::Bin {
        op: BinOp::Sub,
        lhs: size,
        rhs: over,
        ..
    } = down
    else {
        return None;
    };
    match (size.as_ref(), low_word(over)) {
        (
            Expr::Const(size, _),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            },
        ) if pointer(lhs)
            && let Expr::Const(mask, _) = **rhs
            && let Ok(mask @ 1..) = u32::try_from(mask)
            && mask.wrapping_add(1).is_power_of_two()
            && size & u64::from(mask) == 0 =>
        {
            Some(Rounding {
                multiple: mask + 1,
                masked: false,
                taken: false,
            })
        }
        _ => None,
    }
}

/// `expr` after `stmts` of its block, with what they last assign for the registers other
/// than the stack pointer, through `depth` assignments.
fn computed(stmts: &[Stmt], expr: &Expr, sp: RegisterIndex, depth: u8) -> Expr {
    let mut read = rustc_hash::FxHashSet::default();
    collect_reads(expr, &mut read);
    let values: Vec<(RegisterIndex, Expr)> = read
        .into_iter()
        .filter(|register| *register != sp && depth != 0)
        .filter_map(|register| {
            let at = stmts
                .iter()
                .rposition(|stmt| statement_writes_register(stmt, register))?;
            let StmtKind::Assign { value, .. } = &stmts[at].kind else {
                return None;
            };
            let value = computed(&stmts[..at], value, sp, depth - 1);
            let mut read = rustc_hash::FxHashSet::default();
            collect_reads(&value, &mut read);
            let kept = !read.iter().any(|register| {
                stmts[at..]
                    .iter()
                    .any(|stmt| statement_writes_register(stmt, *register))
            });
            kept.then_some((register, value))
        })
        .collect();
    substitute_values(expr.clone(), &values)
}

/// The least and the greatest distance an address may have.
type Span = (i64, i64);

/// What a value holds of the stack's addresses, each with its distance from
/// the stack pointer on entry or from the rounded one where that is known.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Held {
    Other,
    Entry(Option<Span>),
    Rounded(Option<Span>),
    /// How far the stack pointer on entry, moved this far, is above the multiple it is
    /// rounded to.
    Over(i64),
    /// The second number less that.
    Down(i64, i64),
    /// Another number that depends on it.
    Observed,
    /// Either of the two, or a part of one.
    Unclear,
}

impl Held {
    fn joined(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
            (a, b) if a.observes() || b.observes() => Self::Observed,
            (Self::Entry(_), Self::Entry(_) | Self::Other) | (Self::Other, Self::Entry(_)) => {
                Self::Entry(None)
            }
            (Self::Rounded(_), Self::Rounded(_) | Self::Other)
            | (Self::Other, Self::Rounded(_)) => Self::Rounded(None),
            _ => Self::Unclear,
        }
    }

    /// Either of two values the code picks from.
    fn either(self, other: Self) -> Self {
        let span = |a: Option<Span>, b: Option<Span>| {
            let ((a, b), (c, d)) = (a?, b?);
            Some((a.min(c), b.max(d)))
        };
        match (self, other) {
            (Self::Entry(a), Self::Entry(b)) => Self::Entry(span(a, b)),
            (Self::Rounded(a), Self::Rounded(b)) => Self::Rounded(span(a, b)),
            _ => self.joined(other),
        }
    }

    /// Whether it is a number that the rounding decides.
    fn observes(self) -> bool {
        matches!(self, Self::Over(_) | Self::Down(..) | Self::Observed)
    }

    fn moved(self, by: Option<i64>) -> Self {
        self.spread(by.map(|by| (by, by)))
    }

    /// Moved by a number within `by`.
    fn spread(self, by: Option<Span>) -> Self {
        let moved = |at: Option<Span>| {
            let ((first, last), (least, most)) = (at?, by?);
            Some((first.checked_add(least)?, last.checked_add(most)?))
        };
        match self {
            Self::Entry(at) => Self::Entry(moved(at)),
            Self::Rounded(at) => Self::Rounded(moved(at)),
            other => other,
        }
    }

    /// Whether comparing the two, or taking one from the other, tells
    /// nothing of where the rounded stack pointer is.
    fn comparable(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Self::Other, _)
                | (_, Self::Other)
                | (Self::Entry(_), Self::Entry(_))
                | (Self::Rounded(_), Self::Rounded(_))
        )
    }
}

/// What is known of the registers at a point.
#[derive(Clone, Default, PartialEq)]
struct Registers {
    held: FxHashMap<RegisterIndex, Held>,
    /// What each holds as a number, where that is not just any.
    numbers: FxHashMap<RegisterIndex, Fact>,
}

impl Registers {
    fn held(&self, register: RegisterIndex) -> Held {
        self.held.get(&register).copied().unwrap_or(Held::Other)
    }

    fn number(&self, expr: &Expr) -> Fact {
        let read = |register, bits| {
            let known = self.numbers.get(&register).copied();
            Some(known.unwrap_or(Fact::TOP).truncate(bits))
        };
        ranges::expression(expr, &read).unwrap_or(Fact::TOP)
    }
}

/// The words of the stack that hold one of its addresses at some point.
#[derive(Default, PartialEq, Clone)]
struct Saved {
    words: FxHashMap<(bool, i64), Held>,
    /// One was stored where the distance is not known.
    anywhere: bool,
}

impl Saved {
    fn at(&self, address: Held) -> Held {
        let (rounded, at) = match address {
            Held::Other => return Held::Other,
            Held::Entry(at) => (false, at),
            Held::Rounded(at) => (true, at),
            _ => return Held::Unclear,
        };
        if self.anywhere {
            return Held::Unclear;
        }
        let Some((at, last)) = at else {
            return if self.words.is_empty() {
                Held::Other
            } else {
                Held::Unclear
            };
        };
        if at != last {
            // No load is wider than a vector.
            let near = |(side, word): &(bool, i64)| {
                *side == rounded && *word > at.saturating_sub(4) && *word < last.saturating_add(16)
            };
            return if self.words.keys().any(near) {
                Held::Unclear
            } else {
                Held::Other
            };
        }
        match self.words.get(&(rounded, at)) {
            Some(held) => *held,
            None if (-3..=3).any(|by| self.words.contains_key(&(rounded, at + by))) => {
                Held::Unclear
            }
            None => Held::Other,
        }
    }

    fn store(&mut self, address: Held, value: Held) {
        let (rounded, at) = match address {
            // Memory outside the frame is not followed, by this or any pass.
            Held::Other => return,
            Held::Entry(at) => (false, at),
            Held::Rounded(at) => (true, at),
            _ => (false, None),
        };
        match at {
            _ if value == Held::Other => {}
            Some((at, last)) if at == last => {
                self.words
                    .entry((rounded, at))
                    .and_modify(|held| *held = held.joined(value))
                    .or_insert(value);
            }
            _ => self.anywhere = true,
        }
    }
}

struct Follow {
    sp: RegisterIndex,
    /// Whether an address has 32 bits.
    narrow: bool,
    multiple: u32,
    /// The statement that masks the stack pointer.
    masked: Option<Place>,
    saved: Saved,
}

impl Follow {
    fn constant(&self, expr: &Expr) -> Option<i64> {
        match expr {
            Expr::Const(constant, _) if self.narrow => Some(i64::from(*constant as u32 as i32)),
            Expr::Const(constant, _) => Some(*constant as i64),
            _ => None,
        }
    }

    /// Whether the rounding clears each bit of `mask`.
    fn cleared(&self, mask: i64) -> bool {
        mask >= 0 && mask < i64::from(self.multiple)
    }

    /// The distance `expr` adds to an address, where it takes the address up.
    fn distance(&self, expr: &Expr, registers: &Registers) -> Option<Span> {
        if let Some(constant) = self.constant(expr) {
            return Some((constant, constant));
        }
        let number = registers.number(expr);
        let last = i32::try_from(number.hi).ok()?;
        Some((number.lo as i64, i64::from(last)))
    }

    /// What `op`, one of the bitwise operations, makes of an address `at` from the rounded one
    /// with `bits`; None where that depends on the rounding.
    fn with_bits(
        &self,
        op: BinOp,
        at: Option<Span>,
        bits: &Expr,
        known: &Registers,
    ) -> Option<Held> {
        let low = i64::from(self.multiple) - 1;
        let changed = match (op, self.constant(bits)) {
            // The bits the rounding clears are known.
            (BinOp::And, Some(mask)) if self.cleared(mask) => return Some(Held::Other),
            (BinOp::And, Some(mask)) => self.cleared(!mask),
            (BinOp::Or | BinOp::Xor, _) => known.number(bits).hi <= low as u64,
            _ => false,
        };
        changed.then(|| Held::Rounded(at.map(|(first, last)| (first & !low, last | low))))
    }

    /// What `expr` holds; None where it depends on the rounding.
    fn value(&self, expr: &Expr, registers: &Registers) -> Option<Held> {
        self.number(expr, registers).filter(|held| !held.observes())
    }

    /// As [`Follow::value`], with the numbers that take the stack pointer to the multiple.
    fn number(&self, expr: &Expr, registers: &Registers) -> Option<Held> {
        let value = |expr: &Expr| self.value(expr, registers);
        Some(match expr {
            Expr::Reg { index, .. } => registers.held(*index),
            Expr::Const(..) => Held::Other,
            Expr::Load { addr, .. } => self.saved.at(value(addr)?),
            Expr::Bin { op, lhs, rhs, .. } => {
                let constant = self.constant(rhs);
                let (left, right) = (self.number(lhs, registers)?, self.number(rhs, registers)?);
                match (op, left, right) {
                    (BinOp::And, held, Held::Other) if constant == Some(-1) => held,
                    (BinOp::And, Held::Entry(Some((at, last))), Held::Other)
                        if at == last && constant == Some(i64::from(self.multiple) - 1) =>
                    {
                        Held::Over(at)
                    }
                    (BinOp::Sub, Held::Other, Held::Over(at)) => {
                        Held::Down(at, self.constant(lhs)?)
                    }
                    (BinOp::Add, Held::Entry(Some((at, last))), Held::Down(from, by))
                    | (BinOp::Add, Held::Down(from, by), Held::Entry(Some((at, last))))
                        if at == last && at == from =>
                    {
                        Held::Rounded(Some((by, by)))
                    }
                    (BinOp::Sub, Held::Rounded(at), Held::Down(from, by)) => {
                        Held::Entry(at).moved(from.checked_sub(by))
                    }
                    (_, a, b) if a.observes() || b.observes() => return None,
                    (_, Held::Other, Held::Other) => Held::Other,
                    (BinOp::Add, held, Held::Other) => held.spread(self.distance(rhs, registers)),
                    (BinOp::Add, Held::Other, held) => held.spread(self.distance(lhs, registers)),
                    (BinOp::Sub, held, Held::Other) => held.moved(constant.map(i64::wrapping_neg)),
                    (BinOp::Sub, a, b) if a != Held::Other && a.comparable(b) => Held::Other,
                    (op, Held::Rounded(at), Held::Other) => {
                        self.with_bits(*op, at, rhs, registers)?
                    }
                    (op, Held::Other, Held::Rounded(at)) => {
                        self.with_bits(*op, at, lhs, registers)?
                    }
                    _ => return None,
                }
            }
            Expr::Select(select) => {
                let Select {
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                if !value(lhs)?.comparable(value(rhs)?) {
                    return None;
                }
                value(then)?.either(value(els)?)
            }
            // A word is a whole address where addresses have 32 bits.
            Expr::SignExtend {
                value: inner,
                width: 4,
            } if self.narrow => self.number(inner, registers)?,
            Expr::SignExtend { value: inner, .. } => self.plain([inner.as_ref()], registers)?,
            Expr::Apply { args, .. } => self.plain(args, registers)?,
        })
    }

    /// [`Held::Other`] where none of `values` holds an address of the stack.
    fn plain<'e>(
        &self,
        values: impl IntoIterator<Item = &'e Expr>,
        registers: &Registers,
    ) -> Option<Held> {
        values
            .into_iter()
            .all(|expr| self.value(expr, registers) == Some(Held::Other))
            .then_some(Held::Other)
    }

    /// Follows `stmt`; None where it depends on the rounding.
    fn step(
        &mut self,
        stmt: &Stmt,
        place: Place,
        convention: Convention,
        registers: &mut Registers,
    ) -> Option<()> {
        // A call and a return read registers they do not name.
        if matches!(&stmt.kind, StmtKind::Call(_) | StmtKind::Ret { .. })
            && convention
                .arguments()
                .iter()
                .any(|register| registers.held(*register).observes())
        {
            return None;
        }
        let mut assigned = None;
        let number = match &stmt.kind {
            StmtKind::Assign { dest, value } => {
                registers.number(value).truncate(u32::from(dest.width))
            }
            _ => Fact::TOP,
        };
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, .. },
                ..
            } if self.masked == Some(place) => {
                assigned = Some((dest.index, Held::Rounded(Some((0, 0)))));
            }
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => {
                let held = self.number(value, registers).unwrap_or(Held::Observed);
                if dest.index == self.sp && held.observes() {
                    return None;
                }
                assigned = Some((dest.index, held));
            }
            Stmt {
                kind: StmtKind::Store { addr, value, .. },
                ..
            } => {
                let address = self.value(addr, registers)?;
                let value = self.value(value, registers)?;
                self.saved.store(address, value);
            }
            Stmt {
                kind: StmtKind::Brif { lhs, rhs, .. },
                ..
            } => {
                if !self
                    .value(lhs, registers)?
                    .comparable(self.value(rhs, registers)?)
                {
                    return None;
                }
            }
            Stmt {
                kind: StmtKind::Call(call),
                ..
            } => {
                let Call { through, args, .. } = &**call;
                for value in through.iter().chain(args.iter().flatten()) {
                    self.value(value, registers)?;
                }
            }
            Stmt {
                kind: StmtKind::Ret { value, .. },
                ..
            } => {
                self.value(value, registers)?;
            }
            other => {
                self.plain(other.operands(), registers)?;
            }
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            registers.held.remove(&register);
            registers.numbers.remove(&register);
        });
        if let Some((register, held)) = assigned {
            if held != Held::Other {
                registers.held.insert(register, held);
            } else if number != Fact::TOP {
                registers.numbers.insert(register, number);
            }
        }
        Some(())
    }

    /// Whether nothing the blocks compute depends on how far the stack pointer moves where it
    /// is rounded down: its addresses on one side are not compared with those on the other,
    /// and no bit of one is looked at that the rounding does not clear.
    fn unobserved(mut self, blocks: &[Block], cfg: &Cfg, convention: Convention) -> bool {
        loop {
            let before = self.saved.clone();
            let mut observed = false;
            let start = Registers {
                held: [(self.sp, Held::Entry(Some((0, 0))))].into_iter().collect(),
                ..Registers::default()
            };
            let step = |registers: &mut Registers, place, stmt: &Stmt| {
                observed |= self.step(stmt, place, convention, registers).is_none();
            };
            let join = |known: &mut Registers, other: &Registers| {
                let held = known
                    .held
                    .keys()
                    .chain(other.held.keys())
                    .map(|register| {
                        let joined = known.held(*register).joined(other.held(*register));
                        (*register, joined)
                    })
                    .collect();
                let mut numbers = known.numbers.clone();
                numbers.retain(|register, number| other.numbers.get(register) == Some(number));
                replace(known, Registers { held, numbers })
            };
            forward(&mut analysis(step, join), blocks, cfg, [(0, start)]);
            if observed {
                return false;
            }
            if self.saved == before {
                return true;
            }
        }
    }
}

#[cfg(test)]
mod tests;
