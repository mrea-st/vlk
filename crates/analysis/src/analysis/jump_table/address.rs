use std::cell::RefCell;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Expr};
use vlk_loader::loader::Image;

use super::graph::Graph;
use crate::ssa::ranges::{Fact, MAX_GUARD_DEPTH, Ranges, expression};

/// How many assignments a fact is looked for behind.
const MAX_DEPTH: usize = 64;

/// A sum of expressions, each times a factor, and a constant, modulo the size of the
/// address space.
#[derive(Default)]
struct Sum {
    terms: Vec<(Expr, u64)>,
    constant: u64,
    /// The part of the constant that is not scaled as an index is.
    unscaled: u64,
}

/// An address as `base` plus `scale` times `index`.
pub(super) struct Indexed {
    pub base: u64,
    /// `base` without the constants added to the index before it was scaled.
    pub table: u64,
    pub scale: u64,
    pub index: Expr,
}

/// A jump to a computed address, where it is made.
pub(super) struct Jump<'a> {
    pub graph: &'a Graph<'a>,
    pub ranges: &'a Ranges<'a>,
    pub image: &'a Image,
    pub block: usize,
    pub target: &'a Expr,
    pub facts: RefCell<FxHashMap<(RegisterIndex, u32, bool), Fact>>,
}

impl Jump<'_> {
    fn bits(&self) -> u32 {
        u32::from(vlk_arch::arch::pointer_bits(self.image.isa))
    }

    pub fn wrap(&self, address: u64) -> u64 {
        address & mask(self.bits())
    }

    /// What `expr` may be here, from the branches on the way too when `checked`.
    pub fn fact(&self, expr: &Expr, checked: bool) -> Fact {
        self.fact_behind(expr, checked, MAX_DEPTH)
    }

    fn fact_behind(&self, expr: &Expr, checked: bool, depth: usize) -> Fact {
        expression(expr, &|value, bits| {
            let key = (value, bits, checked);
            if let Some(fact) = self.facts.borrow().get(&key) {
                return Some(*fact);
            }
            let mut fact = if checked {
                self.ranges.read(value, bits, self.block, MAX_GUARD_DEPTH)?
            } else {
                Fact::width(bits)
            };
            if depth > 0
                && let Some((assigned, width)) = self.assigned(value)
            {
                let assigned = self
                    .fact_behind(&assigned, checked, depth - 1)
                    .truncate(bits.min(u32::from(width)));
                fact = fact.meet(assigned).unwrap_or(fact);
            }
            self.facts.borrow_mut().insert(key, fact);
            Some(fact)
        })
        .unwrap_or(Fact::TOP)
    }

    /// What `value` is assigned and how many bits of it, an address the image keeps fixed
    /// for a load of one, and the constant every path to it brings.
    fn assigned(&self, value: RegisterIndex) -> Option<(Expr, u8)> {
        if let Some((expr, width)) = self.graph.assigned(value) {
            return Some((expr.clone(), width));
        }
        if let Some(constant) = self.ranges.constant(value) {
            return Some((Expr::number(constant), 64));
        }
        let read = self.graph.memory.read_of(value)?;
        if read.width != vlk_arch::arch::pointer_bytes(self.image.isa) {
            return None;
        }
        let address = self.wrap(self.fact(&read.address, false).singleton()?);
        let fixed = crate::lift::constant_data::fixed_load(
            self.image,
            &Expr::address(address),
            read.width,
            false,
        )?;
        Some((fixed, 64))
    }

    /// The values `expr` comes from that nothing assigns, among them those of loads the
    /// image keeps fixed when `loads`.
    fn sources(&self, expr: &Expr, loads: bool) -> Vec<RegisterIndex> {
        let mut found = Vec::new();
        let mut seen = FxHashSet::default();
        let mut pending = vec![expr.clone()];
        while let Some(expr) = pending.pop() {
            let mut read = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(&expr, &mut read);
            for value in read {
                if !seen.insert(value) {
                    continue;
                }
                match self.assigned(value) {
                    Some((assigned, _)) if !loads || self.graph.memory.read_of(value).is_none() => {
                        pending.push(assigned);
                    }
                    _ => found.push(value),
                }
            }
        }
        found
    }

    /// Every value `expr` is computed from through assignments.
    pub fn values(&self, expr: &Expr) -> FxHashSet<RegisterIndex> {
        let mut seen = FxHashSet::default();
        let mut pending = vec![expr.clone()];
        while let Some(expr) = pending.pop() {
            let mut read = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(&expr, &mut read);
            for value in read {
                if seen.insert(value) {
                    pending.extend(self.graph.assigned(value).map(|(expr, _)| expr.clone()));
                }
            }
        }
        seen
    }

    fn spilled(&self, value: RegisterIndex) -> Option<u64> {
        self.graph.spilled(value)
    }

    /// The load the target is computed from and constants, when it is one.
    pub fn entry(&self) -> Option<RegisterIndex> {
        let mut sources = self.sources(self.target, false);
        // An index of one value reads one entry, which the image may keep fixed.
        if sources.is_empty() {
            sources = self.sources(self.target, true);
        }
        if sources.len() > 1 {
            sources.retain(|value| self.spilled(*value).is_none());
        }
        let [entry] = sources[..] else {
            return None;
        };
        self.graph.memory.read_of(entry).map(|_| entry)
    }

    /// Where the jump goes when the load `entry` reads `word`.
    pub fn goes(&self, entry: RegisterIndex, word: u64) -> Option<u64> {
        let known = RefCell::new(FxHashMap::default());
        known.borrow_mut().insert(entry, Fact::constant(word));
        self.goes_with(self.target, &known)
            .singleton()
            .map(|target| self.wrap(target))
    }

    fn goes_with(&self, expr: &Expr, known: &RefCell<FxHashMap<RegisterIndex, Fact>>) -> Fact {
        expression(expr, &|value, bits| {
            if let Some(fact) = known.borrow().get(&value) {
                return Some(fact.truncate(bits));
            }
            let fact = match self.assigned(value) {
                Some((assigned, width)) => {
                    self.goes_with(&assigned, known).truncate(u32::from(width))
                }
                None => self.spilled(value).map_or(Fact::TOP, Fact::constant),
            };
            known.borrow_mut().insert(value, fact);
            Some(fact.truncate(bits))
        })
        .unwrap_or(Fact::TOP)
    }

    /// The ways to read `address` as a constant and a scaled index, from the index as it
    /// is added to those it is computed from. What is constant wherever it is computed is
    /// never a part of the index.
    pub fn indexed(&self, address: &Expr) -> Vec<Indexed> {
        let mut sum = Sum::default();
        self.add(address, 1, &mut sum);
        let mut found = Vec::new();
        loop {
            while self.settle(&mut sum) {}
            found.extend(self.scaled(&sum));
            if !self.expand(&mut sum) {
                return found;
            }
        }
    }

    fn scaled(&self, sum: &Sum) -> Option<Indexed> {
        let Some(((first, factor), rest)) = sum.terms.split_first() else {
            return Some(Indexed {
                base: sum.constant,
                table: sum.unscaled,
                scale: 1,
                index: Expr::number(0),
            });
        };
        if sum
            .terms
            .iter()
            .any(|(_, factor)| *factor > mask(self.bits() - 1))
        {
            return None;
        }
        let scale = rest.iter().fold(*factor, |mut one, (_, other)| {
            let mut other = *other;
            while other != 0 {
                (one, other) = (other, one % other);
            }
            one
        });
        let times = |term: &Expr, factor: u64| match factor / scale {
            1 => term.clone(),
            times => Expr::bin(BinOp::Mul, term.clone(), Expr::number(times)),
        };
        let index = rest
            .iter()
            .fold(times(first, *factor), |sum, (term, factor)| {
                Expr::bin(BinOp::Add, sum, times(term, *factor))
            });
        Some(Indexed {
            base: sum.constant,
            table: sum.unscaled,
            scale,
            index,
        })
    }

    fn add(&self, expr: &Expr, factor: u64, sum: &mut Sum) {
        let factor = self.wrap(factor);
        if factor == 0 {
            return;
        }
        let (value, times) = vlk_ir::ir::visit::scaled(expr);
        if !std::ptr::eq(value, expr) {
            return self.add(value, factor.wrapping_mul(times), sum);
        }
        if let Expr::Bin { op, lhs, rhs, .. } = expr {
            match (op, lhs.as_ref(), rhs.as_ref()) {
                (BinOp::Add, lhs, rhs) => {
                    self.add(lhs, factor, sum);
                    return self.add(rhs, factor, sum);
                }
                (BinOp::Sub, lhs, rhs) => {
                    self.add(lhs, factor, sum);
                    return self.add(rhs, factor.wrapping_neg(), sum);
                }
                (BinOp::And, value, Expr::Const(kept, _)) => {
                    // The bits of the value that reach the address.
                    let reaching = mask(self.bits() - factor.trailing_zeros());
                    let low = kept.wrapping_add(1).is_power_of_two();
                    if kept & reaching == reaching || low && self.fact(value, true).hi <= *kept {
                        return self.add(value, factor, sum);
                    }
                    if let Expr::Bin {
                        op: BinOp::Shl,
                        lhs: value,
                        rhs,
                        ..
                    } = value
                        && let Expr::Const(by, _) = rhs.as_ref()
                        && *by < 64
                    {
                        let part =
                            Expr::bin(BinOp::And, value.as_ref().clone(), Expr::number(kept >> by));
                        return self.add(&part, factor << by, sum);
                    }
                }
                (
                    BinOp::Shr,
                    Expr::Bin {
                        op: BinOp::Shl,
                        lhs: value,
                        rhs: up,
                        ..
                    },
                    Expr::Const(down, _),
                ) if let Expr::Const(up, _) = up.as_ref()
                    && down <= up
                    && *up < 64 =>
                {
                    let kept = Expr::number(u64::MAX >> up);
                    let part = Expr::bin(BinOp::And, value.as_ref().clone(), kept);
                    return self.add(&part, factor << (up - down), sum);
                }
                _ => {}
            }
        }
        match expr {
            Expr::Const(value, _) => {
                let added = value.wrapping_mul(factor);
                sum.constant = self.wrap(sum.constant.wrapping_add(added));
                if factor == 1 || factor == self.wrap(u64::MAX) {
                    sum.unscaled = self.wrap(sum.unscaled.wrapping_add(added));
                }
            }
            Expr::SignExtend { value, width }
                if self.fact(value, true).hi <= mask(u32::from(*width) * 8 - 1) =>
            {
                self.add(value, factor, sum);
            }
            term => match sum.terms.iter_mut().find(|(other, _)| other == term) {
                Some((_, times)) => *times = self.wrap(times.wrapping_add(factor)),
                None => sum.terms.push((term.clone(), factor)),
            },
        }
        sum.terms.retain(|(_, factor)| *factor != 0);
    }

    /// Puts a constant in place of a term that is one, or a spilled address in place of the
    /// load of it where the sum names no address yet; false when neither is there.
    fn settle(&self, sum: &mut Sum) -> bool {
        let constant = |term: &Expr| self.fact(term, false).singleton();
        let spilled = |(term, factor): &(Expr, u64)| {
            let (value, _) = part(term).filter(|_| *factor == 1)?;
            self.spilled(value)
        };
        let mut terms = sum.terms.iter().enumerate();
        let found = terms
            .find_map(|(at, (term, _))| Some((at, constant(term)?)))
            .or_else(|| {
                let mut terms = sum.terms.iter().enumerate();
                let unnamed = self.image.section_at(sum.constant).is_none();
                terms.find_map(|(at, term)| Some((at, spilled(term).filter(|_| unnamed)?)))
            });
        let Some((at, constant)) = found else {
            return false;
        };
        let (_, factor) = sum.terms.remove(at);
        self.add(&Expr::address(constant), factor, sum);
        true
    }

    /// Puts what the value assigned last is assigned in its place; false when no value of
    /// the sum is assigned one.
    fn expand(&self, sum: &mut Sum) -> bool {
        let last = sum
            .terms
            .iter()
            .enumerate()
            .filter_map(|(at, (term, _))| {
                let (value, width) = part(term)?;
                let (assigned, written) = self.assigned(value)?;
                Some((value, at, assigned, width.min(written)))
            })
            .max_by_key(|(value, at, ..)| (*value, *at));
        let Some((_, at, assigned, width)) = last else {
            return false;
        };
        let (mut term, factor) = sum.terms.remove(at);
        let inner = match &mut term {
            Expr::Bin { lhs, .. } => lhs.as_mut(),
            Expr::SignExtend { value, .. } => value.as_mut(),
            whole => whole,
        };
        *inner = super::low_bits(assigned, u32::from(width));
        self.add(&term, factor, sum);
        true
    }

    /// `index` as a value and the constant added to it, equal modulo a number of bits, when
    /// a constant is added to one.
    pub fn without_offset(&self, index: &Expr) -> Option<(Expr, u64, u32)> {
        let (mut value, mut offset, mut bits) = (index.clone(), 0u64, 64);
        let mut found = None;
        loop {
            let (inner, width) = match value {
                Expr::Bin { op, lhs, rhs, .. } => match (op, *rhs) {
                    (BinOp::And, Expr::Const(kept, _))
                        if kept.wrapping_add(1).is_power_of_two() =>
                    {
                        (*lhs, kept.count_ones())
                    }
                    (BinOp::And, Expr::Const(kept, _)) if kept & mask(bits) == mask(bits) => {
                        (*lhs, bits)
                    }
                    (BinOp::Add | BinOp::Sub, Expr::Const(by, origin)) if !origin.is_place() => {
                        offset = if op == BinOp::Add {
                            offset.wrapping_add(by)
                        } else {
                            offset.wrapping_sub(by)
                        };
                        found = Some((lhs.as_ref().clone(), offset, bits));
                        (*lhs, bits)
                    }
                    _ => return found,
                },
                Expr::Reg { index, width } => match self.graph.assigned(index) {
                    Some((assigned, written)) => (assigned.clone(), u32::from(width.min(written))),
                    None => return found,
                },
                _ => return found,
            };
            if width < bits {
                if offset != 0 {
                    return found;
                }
                bits = width;
            }
            value = inner;
        }
    }
}

/// The value a term is, or the part of one, and how many of its bits.
fn part(term: &Expr) -> Option<(RegisterIndex, u8)> {
    match term {
        Expr::Reg { index, width } => Some((*index, *width)),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => match lhs.as_ref() {
            Expr::Reg { index, width } => Some((*index, *width)),
            _ => None,
        },
        Expr::SignExtend { value, .. } => match value.as_ref() {
            Expr::Reg { index, width } => Some((*index, *width)),
            _ => None,
        },
        _ => None,
    }
}
