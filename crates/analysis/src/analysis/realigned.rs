//! Functions that round their stack pointer down further than their callers align it.
//!
//! How far the rounding moves the stack pointer, and with it the distance from the
//! locals to the arguments, is not known. Where nothing it computes depends
//! on that, the function works the same from any alignment, and is read from
//! one that is chosen for it.

use rustc_hash::FxHashMap;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, analysis, forward, replace};
use vlk_ir::ir::{BinOp, Block, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::EntryAlignment;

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
    if ir.blocks.iter().any(vlk_ir::ir::cfg::opaque) {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut roundings = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| rounding(stmt, sp));
    let (Some(rounded), None) = (roundings.next(), roundings.next()) else {
        return;
    };
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let known = ir.entry_alignment.map_or(1, |entry| entry.modulus);
    if u64::from(rounded) > known && unobserved(&ir.blocks, &Cfg::of(ir), (sp, narrow), rounded) {
        ir.entry_alignment = Some(chosen(ir.isa, rounded));
    }
}

/// The multiple `stmt` rounds the stack pointer down to.
fn rounding(stmt: &Stmt, sp: u16) -> Option<u32> {
    let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
        return None;
    };
    let mut value = value;
    while let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
        ..
    } = value
        && let Expr::Const(mask, _) = rhs.as_ref()
    {
        let multiple = (*mask as u32).wrapping_neg();
        if dest.index == sp && multiple > 1 && multiple.is_power_of_two() {
            return Some(multiple);
        }
        value = lhs;
    }
    None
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
    /// Either of the two, or a part of one.
    Unclear,
}

impl Held {
    fn joined(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a,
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

    fn moved(self, by: Option<i64>) -> Self {
        let moved = |at: Option<Span>| {
            let ((first, last), by) = (at?, by?);
            Some((first.checked_add(by)?, last.checked_add(by)?))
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

type Registers = FxHashMap<u16, Held>;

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
            Held::Unclear => return Held::Unclear,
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
            Held::Unclear => (false, None),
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
    sp: u16,
    /// Whether an address has 32 bits.
    narrow: bool,
    multiple: u32,
    saved: Saved,
}

impl Follow {
    /// Whether the rounding clears each bit of `mask`.
    fn cleared(&self, mask: i64) -> bool {
        mask >= 0 && mask < i64::from(self.multiple)
    }

    /// What `expr` holds; None where it depends on the rounding.
    fn value(&self, expr: &Expr, registers: &Registers) -> Option<Held> {
        let value = |expr: &Expr| self.value(expr, registers);
        Some(match expr {
            Expr::Reg { index, .. } => registers.get(index).copied().unwrap_or(Held::Other),
            Expr::Const(..) => Held::Other,
            Expr::Load { addr, .. } => self.saved.at(value(addr)?),
            Expr::Bin { op, lhs, rhs, .. } => {
                let constant = match rhs.as_ref() {
                    Expr::Const(constant, _) if self.narrow => {
                        Some(i64::from(*constant as u32 as i32))
                    }
                    Expr::Const(constant, _) => Some(*constant as i64),
                    _ => None,
                };
                match (op, value(lhs)?, value(rhs)?) {
                    (_, Held::Other, Held::Other) => Held::Other,
                    (BinOp::Add, held, Held::Other) => held.moved(constant),
                    (BinOp::Add, Held::Other, held) => held.moved(None),
                    (BinOp::Sub, held, Held::Other) => held.moved(constant.map(i64::wrapping_neg)),
                    (BinOp::Sub, a, b) if a != Held::Other && a.comparable(b) => Held::Other,
                    (BinOp::And, held, Held::Other) if constant == Some(-1) => held,
                    // The bits the rounding clears are known.
                    (BinOp::And, Held::Rounded(_), Held::Other)
                        if constant.is_some_and(|mask| self.cleared(mask)) =>
                    {
                        Held::Other
                    }
                    _ => return None,
                }
            }
            Expr::Select {
                lhs,
                rhs,
                then,
                els,
                ..
            } => {
                if !value(lhs)?.comparable(value(rhs)?) {
                    return None;
                }
                value(then)?.either(value(els)?)
            }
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
    fn step(&mut self, stmt: &Stmt, registers: &mut Registers) -> Option<()> {
        let mut assigned = None;
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, .. },
                ..
            } if rounding(stmt, self.sp).is_some() => {
                assigned = Some((dest.index, Held::Rounded(Some((0, 0)))));
            }
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => {
                assigned = Some((dest.index, self.value(value, registers)?));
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
                kind: StmtKind::Call(Call { through, args, .. }),
                ..
            } => {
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
            registers.remove(&register);
        });
        if let Some((register, held)) = assigned
            && held != Held::Other
        {
            registers.insert(register, held);
        }
        Some(())
    }
}

/// Whether nothing the blocks compute depends on how far the stack pointer
/// moves where it is rounded down to `multiple`: its addresses on one side
/// are not compared with those on the other, and no bit of one is looked at
/// that the rounding does not clear.
fn unobserved(blocks: &[Block], cfg: &Cfg, (sp, narrow): (u16, bool), multiple: u32) -> bool {
    let mut follow = Follow {
        sp,
        narrow,
        multiple,
        saved: Saved::default(),
    };
    loop {
        let before = follow.saved.clone();
        let mut observed = false;
        let step = |registers: &mut Registers, _, stmt: &Stmt| {
            observed |= follow.step(stmt, registers).is_none();
        };
        let join = |known: &mut Registers, other: &Registers| {
            let held = |of: &Registers, register| of.get(register).copied().unwrap_or(Held::Other);
            let joined = known
                .keys()
                .chain(other.keys())
                .map(|register| {
                    let joined = held(known, register).joined(held(other, register));
                    (*register, joined)
                })
                .collect();
            replace(known, joined)
        };
        let start = Registers::from_iter([(sp, Held::Entry(Some((0, 0))))]);
        forward(&mut analysis(step, join), blocks, cfg, [(0, start)]);
        if observed {
            return false;
        }
        if follow.saved == before {
            return true;
        }
    }
}

#[cfg(test)]
mod tests;
