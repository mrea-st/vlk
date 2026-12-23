//! What memory holds in SSA form: a load that reads what an earlier load read or a store
//! wrote, on every path, is the same value.

use rustc_hash::FxHashMap;

use super::Ssa;
use vlk_ir::ir::memory::{MayWrite, may_write};
use vlk_ir::ir::semantics::{mask, sign_extend};
use vlk_ir::ir::{BinOp, Block, Expr, Stmt, StmtKind, VALUE_BASE, cfg};

/// A sum of values, each times a factor, and a constant, modulo the size of the address
/// space.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Sum {
    terms: Vec<(u16, u64)>,
    constant: u64,
}

impl Sum {
    fn value(value: u16) -> Self {
        Self {
            terms: vec![(value, 1)],
            constant: 0,
        }
    }

    fn plus(mut self, other: &Self, factor: u64, bits: u32) -> Self {
        for (value, times) in &other.terms {
            let times = times.wrapping_mul(factor);
            match self.terms.binary_search_by_key(value, |(value, _)| *value) {
                Ok(at) => self.terms[at].1 = self.terms[at].1.wrapping_add(times),
                Err(at) => self.terms.insert(at, (*value, times)),
            }
        }
        for (_, times) in &mut self.terms {
            *times &= mask(bits);
        }
        self.terms.retain(|(_, times)| *times != 0);
        self.constant = self
            .constant
            .wrapping_add(other.constant.wrapping_mul(factor))
            & mask(bits);
        self
    }
}

/// The sum each value is; none yet for one no path has set.
struct Sums {
    of: Vec<Option<Sum>>,
    bits: u32,
}

impl Sums {
    fn solve(ssa: &Ssa, values: usize, bits: u32) -> Self {
        let mut sums = Self {
            of: (0..values)
                .map(|value| Some(Sum::value(VALUE_BASE + value as u16)))
                .collect(),
            bits,
        };
        let assigned = ssa.ir.blocks.iter().flat_map(|block| &block.stmts);
        for value in assigned
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, .. } => Some(dest.index),
                _ => None,
            })
            .chain(ssa.phis.iter().flatten().map(|phi| phi.value))
        {
            sums.of[usize::from(value - VALUE_BASE)] = None;
        }
        // A φ of values not all alike is a value of its own from then on, so this ends.
        loop {
            let mut changed = false;
            for (phis, block) in ssa.phis.iter().zip(&ssa.ir.blocks) {
                for phi in phis {
                    let mut known = phi.args.iter().filter_map(|arg| sums.get(*arg));
                    let Some(first) = known.next() else {
                        continue;
                    };
                    let alike = known.all(|other| other == first);
                    let own = Sum::value(phi.value);
                    let sum = if alike && sums.get(phi.value).as_ref() != Some(&own) {
                        first
                    } else {
                        own
                    };
                    changed |= sums.set(phi.value, sum);
                }
                for stmt in &block.stmts {
                    if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
                        let sum = if u32::from(dest.width) >= bits {
                            sums.sum(value)
                        } else {
                            Ok(None)
                        };
                        if let Ok(sum) = sum {
                            let sum = sum.unwrap_or_else(|| Sum::value(dest.index));
                            changed |= sums.set(dest.index, sum);
                        }
                    }
                }
            }
            if !changed {
                return sums;
            }
        }
    }

    /// A value named since the sums were solved is its own.
    fn get(&self, value: u16) -> Option<Sum> {
        match self.of.get(usize::from(value.wrapping_sub(VALUE_BASE))) {
            Some(sum) => sum.clone(),
            None => Some(Sum::value(value)),
        }
    }

    fn set(&mut self, value: u16, sum: Sum) -> bool {
        let slot = &mut self.of[usize::from(value - VALUE_BASE)];
        let changed = slot.as_ref() != Some(&sum);
        *slot = Some(sum);
        changed
    }

    /// The sum `expr` is, when it is one; an error while a value in it is not known yet.
    fn sum(&self, expr: &Expr) -> Result<Option<Sum>, ()> {
        let scaled = |value: &Expr, factor: u64| {
            Ok(self
                .sum(value)?
                .map(|sum| Sum::default().plus(&sum, factor, self.bits)))
        };
        match expr {
            Expr::Const(value, _) => Ok(Some(Sum {
                terms: Vec::new(),
                constant: value & mask(self.bits),
            })),
            Expr::Reg { index, width } if u32::from(*width) >= self.bits => {
                self.get(*index).map(Some).ok_or(())
            }
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
                ..
            } => {
                let (Some(lhs), Some(rhs)) = (self.sum(lhs)?, self.sum(rhs)?) else {
                    return Ok(None);
                };
                let factor = if *op == BinOp::Add { 1 } else { u64::MAX };
                Ok(Some(lhs.plus(&rhs, factor, self.bits)))
            }
            Expr::Bin { op, lhs, rhs, .. } => match (op, rhs.as_ref()) {
                (BinOp::Mul, Expr::Const(factor, _)) => scaled(lhs, *factor),
                (BinOp::Shl, Expr::Const(by, _)) if *by < 64 => scaled(lhs, 1 << by),
                (BinOp::And, Expr::Const(kept, _)) if kept & mask(self.bits) == mask(self.bits) => {
                    self.sum(lhs)
                }
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Place {
    /// What the address is counted from, by its position in `Memory::bases`.
    base: usize,
    offset: u64,
    width: u8,
}

/// What each place holds, as its low bits.
type Held = FxHashMap<Place, Expr>;

/// A value memory gave: where it was read, in the block and at the statement, and the
/// address, as wide as the load.
#[derive(Clone, Debug)]
pub struct Read {
    pub address: Expr,
    pub width: u8,
    block: usize,
    position: usize,
    place: Place,
}

struct Write {
    block: usize,
    position: usize,
    place: Place,
    constant: Option<u64>,
}

/// The values the loads of a function in SSA form gave, each a value that nothing assigns.
pub struct Memory {
    bits: u32,
    big_endian: bool,
    /// The stack pointer on entry.
    frame: Option<u16>,
    sums: Sums,
    bases: Vec<Vec<(u16, u64)>>,
    /// The value named for each load, by its block, statement and place in the statement.
    named: FxHashMap<(usize, usize, usize), u16>,
    values: usize,
    reads: FxHashMap<u16, Read>,
    writes: Vec<Write>,
    entry: Vec<Option<Held>>,
    /// The blocks with the loads that `ssa` has names for.
    original: Vec<Block>,
}

/// Where a statement is, and how many of its loads were passed.
struct Site {
    block: usize,
    position: usize,
    loads: usize,
}

impl Memory {
    /// Names what each load in `ssa` reads, and puts the names in place of the loads.
    /// `bits` is the width of an address. None when the values run out.
    pub fn name(ssa: &mut Ssa, bits: u32, big_endian: bool) -> Option<Self> {
        let stack = vlk_arch::arch::stack_pointer(ssa.ir.isa);
        let original = ssa.ir.blocks.clone();
        let mut memory = Self {
            bits,
            big_endian,
            frame: ssa.entry.get(&stack).copied(),
            sums: Sums::solve(ssa, ssa.origin.len(), bits),
            bases: Vec::new(),
            named: FxHashMap::default(),
            values: ssa.origin.len(),
            reads: FxHashMap::default(),
            writes: Vec::new(),
            entry: Vec::new(),
            original: Vec::new(),
        };
        // Loads found to give one value may make the addresses of others alike.
        loop {
            memory.reads.clear();
            memory.writes.clear();
            memory.bases.clear();
            memory.entry = memory.solve(ssa, &original);
            memory.replace(ssa, &original);
            if memory.values > usize::from(u16::MAX - VALUE_BASE) {
                return None;
            }
            let sums = Sums::solve(ssa, memory.values, bits);
            let settled = sums.of == memory.sums.of;
            memory.sums = sums;
            if settled {
                ssa.origin.resize(memory.values, stack);
                memory.original = original;
                return Some(memory);
            }
        }
    }

    fn solve(&mut self, ssa: &Ssa, blocks: &[Block]) -> Vec<Option<Held>> {
        let mut analysis = cfg::analysis(
            |held: &mut Held, at: cfg::Place, stmt| {
                self.step(&mut stmt.clone(), at.block, at.position, held);
            },
            cfg::agree,
        );
        cfg::forward(&mut analysis, blocks, &ssa.cfg, [(0, Held::default())])
    }

    fn replace(&mut self, ssa: &mut Ssa, original: &[Block]) {
        self.writes.clear();
        for (block, contents) in original.iter().enumerate() {
            let mut held = self.entry[block].clone().unwrap_or_default();
            for (position, stmt) in contents.stmts.iter().enumerate() {
                let mut stmt = stmt.clone();
                let written = self.step(&mut stmt, block, position, &mut held);
                self.writes.extend(written);
                ssa.ir.blocks[block].stmts[position] = stmt;
            }
        }
    }

    fn step(
        &mut self,
        stmt: &mut Stmt,
        block: usize,
        position: usize,
        held: &mut Held,
    ) -> Option<Write> {
        let mut site = Site {
            block,
            position,
            loads: 0,
        };
        for operand in stmt.operands_mut() {
            self.read(operand, &mut site, held);
        }
        match &mut stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let place = self.place(addr, *width, &mut site);
                held.retain(|other, _| self.apart(*other, place));
                let written = low(value, *width).unwrap_or_else(|| {
                    let value = self.fresh(&mut site);
                    Expr::reg(value, width.saturating_mul(8).min(64))
                });
                held.insert(place, written);
                let constant = match self.sums.sum(value) {
                    Ok(Some(sum)) if sum.terms.is_empty() => Some(sum.constant),
                    _ => None,
                };
                return Some(Write {
                    block,
                    position,
                    place,
                    constant,
                });
            }
            _ => match may_write(stmt) {
                MayWrite::Bytes(addr, width) => {
                    let place = self.place(addr, width, &mut site);
                    held.retain(|other, _| self.apart(*other, place));
                    return Some(Write {
                        block,
                        position,
                        place,
                        constant: None,
                    });
                }
                MayWrite::Anything => held.clear(),
                MayWrite::Nothing => {}
            },
        }
        None
    }

    /// Puts what the loads in `expr` read in their place.
    fn read(&mut self, expr: &mut Expr, site: &mut Site, held: &mut Held) {
        for child in vlk_ir::ir::visit::children_mut(expr) {
            self.read(child, site, held);
        }
        let Expr::Load {
            addr,
            width,
            signed,
        } = expr
        else {
            return;
        };
        let (width, signed) = (*width, *signed);
        let place = self.place(addr, width, site);
        let name = self.fresh(site);
        let bits = width.saturating_mul(8).min(64);
        let value = match self.holding(place, held) {
            Some(value) => value,
            None => {
                self.reads.insert(
                    name,
                    Read {
                        address: addr.as_ref().clone(),
                        width,
                        block: site.block,
                        position: site.position,
                        place,
                    },
                );
                held.insert(place, Expr::reg(name, bits));
                Expr::reg(name, bits)
            }
        };
        *expr = match value {
            Expr::Const(value, _) if signed => {
                Expr::number(sign_extend(value, u32::from(bits)) as u64)
            }
            value if signed && bits < 64 => Expr::SignExtend {
                value: Box::new(value),
                width,
            },
            value => value,
        };
    }

    /// What `place` holds, where all of it was read or written before.
    fn holding(&self, place: Place, held: &Held) -> Option<Expr> {
        if let Some(value) = held.get(&place) {
            return Some(value.clone());
        }
        // The low bits of a wider place.
        held.iter()
            .filter(|(other, _)| other.base == place.base && other.width > place.width)
            .filter(|(other, _)| {
                let past = if self.big_endian {
                    u64::from(other.width - place.width)
                } else {
                    0
                };
                other.offset.wrapping_add(past) & mask(self.bits) == place.offset
            })
            .min_by_key(|(other, _)| other.width)
            .and_then(|(_, value)| low(value, place.width))
    }

    fn fresh(&mut self, site: &mut Site) -> u16 {
        let key = (site.block, site.position, site.loads);
        site.loads += 1;
        let values = &mut self.values;
        *self.named.entry(key).or_insert_with(|| {
            *values += 1;
            VALUE_BASE.wrapping_add((*values - 1) as u16)
        })
    }

    fn place(&mut self, address: &Expr, width: u8, site: &mut Site) -> Place {
        let sum = match self.sums.sum(address) {
            Ok(Some(sum)) => sum,
            // Each such address is one of its own.
            _ => Sum::value(self.fresh(site)),
        };
        let base = self
            .bases
            .iter()
            .position(|base| *base == sum.terms)
            .unwrap_or_else(|| {
                self.bases.push(sum.terms);
                self.bases.len() - 1
            });
        Place {
            base,
            offset: sum.constant,
            width,
        }
    }

    /// Whether two places share no byte whatever the values their addresses are counted
    /// from.
    fn apart(&self, one: Place, other: Place) -> bool {
        if one.base == other.base {
            let ahead = other.offset.wrapping_sub(one.offset) & mask(self.bits);
            let behind = one.offset.wrapping_sub(other.offset) & mask(self.bits);
            return ahead >= u64::from(one.width) && behind >= u64::from(other.width);
        }
        let fixed = |place: Place| self.bases[place.base].is_empty();
        self.framed(one) && fixed(other) || fixed(one) && self.framed(other)
    }

    fn framed(&self, place: Place) -> bool {
        self.frame
            .is_some_and(|stack| self.bases[place.base] == [(stack, 1)])
    }

    /// Whether `value` was read from the frame, which nothing outside the function changes
    /// or watches.
    pub fn in_frame(&self, value: u16) -> bool {
        self.reads
            .get(&value)
            .is_some_and(|read| self.framed(read.place))
    }

    /// The load that gave `value`.
    pub fn read_of(&self, value: u16) -> Option<&Read> {
        self.reads.get(&value)
    }

    /// Whether memory still holds `value` where the statement at `position` of `block`
    /// starts.
    pub fn holds(&mut self, value: u16, block: usize, position: usize) -> bool {
        let Some(place) = self.reads.get(&value).map(|read| read.place) else {
            return false;
        };
        let Some(mut held) = self.entry[block].clone() else {
            return false;
        };
        for at in 0..position {
            let mut stmt = self.original[block].stmts[at].clone();
            self.step(&mut stmt, block, at, &mut held);
        }
        matches!(held.get(&place), Some(Expr::Reg { index, .. }) if *index == value)
    }

    /// The constant that `value` was read from a frame slot as: the only write to the slot,
    /// on every path to the read, where the slot ends below `given`, the lowest address in
    /// the frame that anything else may write from.
    pub fn spilled(&self, ssa: &Ssa, value: u16, given: impl Fn() -> i64) -> Option<u64> {
        let read = self.reads.get(&value)?;
        if !self.framed(read.place) {
            return None;
        }
        let start = sign_extend(read.place.offset, self.bits);
        let mut writes = self.writes.iter().filter(|write| {
            write.place.base == read.place.base && !self.apart(write.place, read.place)
        });
        let (Some(write), None) = (writes.next(), writes.next()) else {
            return None;
        };
        let before = if write.block == read.block {
            write.position < read.position
        } else {
            ssa.cfg.dominators().dominates(write.block, read.block)
        };
        write
            .constant
            .filter(|_| before && write.place == read.place)
            .filter(|_| start.saturating_add(i64::from(read.place.width)) <= given())
    }
}

/// The low `width` bytes of `value`, when they are a constant or a part of a value.
fn low(value: &Expr, width: u8) -> Option<Expr> {
    let bits = u32::from(width) * 8;
    match value {
        Expr::Const(..) => Some(value.clone().low(bits.min(64) as u8)),
        Expr::Reg { index, width } => Some(Expr::reg(*index, (*width).min(bits.min(64) as u8))),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(kept, _) if bits <= 64 && kept & mask(bits) == mask(bits)) => {
            low(lhs, width)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
