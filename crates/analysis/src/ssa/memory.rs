//! What memory holds in SSA form: a load that reads what an earlier load read or a store
//! wrote, on every path, is the same value.

use std::rc::Rc;

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use super::Ssa;
use vlk_ir::ir::memory::{MayWrite, may_write};
use vlk_ir::ir::semantics::{mask, sign_extend};
use vlk_ir::ir::visit::reads_memory;
use vlk_ir::ir::{BinOp, Expr, Origin, Stmt, StmtKind, VALUE_BASE, cfg};

/// A sum of values, each times a factor, and a constant, modulo the size of the address
/// space.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Sum {
    terms: Vec<(RegisterIndex, u64)>,
    constant: u64,
}

impl Sum {
    fn value(value: RegisterIndex) -> Self {
        Self {
            terms: vec![(value, 1)],
            constant: 0,
        }
    }

    fn is(&self, value: RegisterIndex) -> bool {
        self.constant == 0 && self.terms == [(value, 1)]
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

#[derive(Clone, Debug, PartialEq, Eq)]
enum Known {
    /// No path has set the value yet.
    Unset,
    /// The value is no sum of others.
    Own,
    Sum(Sum),
}

/// The sum each value is.
struct Sums {
    of: Vec<Known>,
    bits: u32,
}

impl Sums {
    fn solve(ssa: &Ssa, values: usize, bits: u32) -> Self {
        let mut sums = Self {
            of: vec![Known::Own; values],
            bits,
        };
        let assigned = ssa.ir.code.blocks.iter().flat_map(|block| &block.stmts);
        for value in assigned
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, .. } => Some(dest.index),
                _ => None,
            })
            .chain(ssa.phis.iter().flatten().map(|phi| phi.value))
        {
            sums.of[(value - VALUE_BASE) as usize] = Known::Unset;
        }
        // A φ of values not all alike is a value of its own from then on, so this ends.
        loop {
            let mut changed = false;
            for (phis, block) in ssa.phis.iter().zip(&ssa.ir.code.blocks) {
                for phi in phis {
                    let known = |arg: &&RegisterIndex| *sums.known(**arg) != Known::Unset;
                    let mut known = phi.args.iter().filter(known);
                    let Some(first) = known.next() else {
                        continue;
                    };
                    let own = *sums.known(phi.value) == Known::Own;
                    let alike = !own && known.all(|other| sums.alike(*first, *other));
                    let sum = if alike { sums.get(*first) } else { None };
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
    fn known(&self, value: RegisterIndex) -> &Known {
        self.of
            .get((value.wrapping_sub(VALUE_BASE)) as usize)
            .unwrap_or(&Known::Own)
    }

    fn get(&self, value: RegisterIndex) -> Option<Sum> {
        match self.known(value) {
            Known::Unset => None,
            Known::Sum(sum) => Some(sum.clone()),
            Known::Own => Some(Sum::value(value)),
        }
    }

    /// Whether two values that are known are one sum.
    fn alike(&self, one: RegisterIndex, other: RegisterIndex) -> bool {
        match (self.known(one), self.known(other)) {
            (Known::Sum(one), Known::Sum(other)) => one == other,
            (Known::Sum(sum), _) => sum.is(other),
            (_, Known::Sum(sum)) => sum.is(one),
            _ => one == other,
        }
    }

    /// Notes the sum `value` is, if it is one of others.
    fn set(&mut self, value: RegisterIndex, sum: Option<Sum>) -> bool {
        let slot = &mut self.of[(value - VALUE_BASE) as usize];
        let known = sum
            .filter(|sum| !sum.is(value))
            .map_or(Known::Own, Known::Sum);
        let changed = *slot != known;
        *slot = known;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Place {
    /// What the address is counted from, by its position in `Memory::bases`.
    base: u32,
    offset: u64,
    width: u8,
}

/// What a place holds. The lists of it are many, so it is no expression.
#[derive(Clone, Copy, Debug)]
enum Content {
    /// A value, and how many bits of it.
    Value(RegisterIndex, u8),
    /// The low bits, as many as told, of a constant. They are fewer than 64 only where
    /// they are part of an address, which a mask of the address alone tells.
    Constant(u64, Origin, u8),
}

impl PartialEq for Content {
    /// Equal where the expressions are, which does not depend on where a constant is from.
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Value(one, bits), Self::Value(other, others)) => (one, bits) == (other, others),
            (Self::Constant(one, _, bits), Self::Constant(other, _, others)) => {
                (one, bits) == (other, others)
            }
            _ => false,
        }
    }
}

impl Content {
    fn expr(self) -> Expr {
        match self {
            Self::Value(value, bits) => Expr::reg(value, bits),
            Self::Constant(value, origin, 64) => Expr::Const(value, origin),
            Self::Constant(value, origin, bits) => Expr::Const(value, origin).low(bits),
        }
    }
}

/// What each place holds, as its low bits, in the order of the places. The blocks entered
/// with the same share one list.
#[derive(Clone, Debug, Default)]
#[expect(
    clippy::rc_buffer,
    reason = "A list no other block shares is changed in place."
)]
struct Held(Rc<Vec<(Place, Content)>>);

impl Held {
    fn find(&self, place: Place) -> Result<usize, usize> {
        self.0.binary_search_by_key(&place, |(held, _)| *held)
    }

    fn get(&self, place: Place) -> Option<Content> {
        self.find(place).ok().map(|at| self.0[at].1)
    }

    fn insert(&mut self, place: Place, content: Content) {
        let found = self.find(place);
        let held = Rc::make_mut(&mut self.0);
        match found {
            Ok(at) => held[at].1 = content,
            Err(at) => held.insert(at, (place, content)),
        }
    }

    /// Whether `keep` did not hold for all.
    fn retain(&mut self, keep: impl Fn(Place, Content) -> bool) -> bool {
        let kept = |(place, content): &(Place, Content)| keep(*place, *content);
        let drops = !self.0.iter().all(kept);
        if drops {
            Rc::make_mut(&mut self.0).retain(kept);
        }
        drops
    }

    /// The places counted from `base`.
    fn based(&self, base: u32) -> &[(Place, Content)] {
        let start = self.0.partition_point(|(place, _)| place.base < base);
        let end = self.0.partition_point(|(place, _)| place.base <= base);
        &self.0[start..end]
    }

    /// Keeps what `other` holds alike, and tells whether that changed it.
    fn agree(&mut self, other: &Self) -> bool {
        !Rc::ptr_eq(&self.0, &other.0)
            && self.retain(|place, content| other.get(place) == Some(content))
    }
}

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
    frame: Option<RegisterIndex>,
    sums: Sums,
    bases: Vec<Vec<(RegisterIndex, u64)>>,
    /// The value named for each load, by its block, statement and place in the statement.
    named: FxHashMap<(usize, usize, usize), RegisterIndex>,
    values: usize,
    reads: FxHashMap<RegisterIndex, Read>,
    writes: Vec<Write>,
    entry: Vec<Option<Held>>,
    /// The statements with loads that `ssa` has names for.
    loads: FxHashMap<cfg::Place, Stmt>,
}

/// Where a statement is, and how many of its loads were passed.
struct Site {
    block: usize,
    position: usize,
    loads: usize,
}

impl Memory {
    /// Names what each load in `ssa` reads, and puts the names in place of the loads.
    /// `bits` is the width of an address.
    pub fn name(ssa: &mut Ssa, bits: u32, big_endian: bool) -> Self {
        let stack = vlk_arch::arch::stack_pointer(ssa.ir.isa);
        let mut loads = FxHashMap::default();
        for (block, contents) in ssa.ir.code.blocks.iter().enumerate() {
            for (position, stmt) in contents.stmts.iter().enumerate() {
                if stmt.operands().into_iter().any(reads_memory) {
                    loads.insert(cfg::Place { block, position }, stmt.clone());
                }
            }
        }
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
            loads,
        };
        // Loads found to give one value may make the addresses of others alike.
        loop {
            memory.reads.clear();
            memory.writes.clear();
            memory.bases.clear();
            memory.entry.clear();
            memory.entry = memory.solve(ssa);
            memory.replace(ssa);
            let sums = Sums::solve(ssa, memory.values, bits);
            // The values named here are sums of no others.
            let settled = sums.of.starts_with(&memory.sums.of);
            memory.sums = sums;
            if settled {
                ssa.origin.resize(memory.values, stack);
                return memory;
            }
        }
    }

    fn solve(&mut self, ssa: &Ssa) -> Vec<Option<Held>> {
        let mut analysis = cfg::analysis(
            |held: &mut Held, at: cfg::Place, stmt| {
                self.step(stmt, at, held);
            },
            Held::agree,
        );
        cfg::forward(
            &mut analysis,
            &ssa.ir.code.blocks,
            &ssa.cfg,
            [(0, Held::default())],
        )
    }

    fn replace(&mut self, ssa: &mut Ssa) {
        self.writes.clear();
        for (block, contents) in ssa.ir.code.blocks.iter_mut().enumerate() {
            let mut held = self.entry[block].clone().unwrap_or_default();
            for (position, stmt) in contents.stmts.iter_mut().enumerate() {
                let (read, written) = self.step(stmt, cfg::Place { block, position }, &mut held);
                self.writes.extend(written);
                if let Some(read) = read {
                    *stmt = read;
                }
            }
        }
    }

    /// Goes past `stmt`, the statement at `at`, and gives it with what its loads read in
    /// their place, where it had any, and what it writes.
    fn step(
        &mut self,
        stmt: &Stmt,
        at: cfg::Place,
        held: &mut Held,
    ) -> (Option<Stmt>, Option<Write>) {
        let mut site = Site {
            block: at.block,
            position: at.position,
            loads: 0,
        };
        let read = self.loads.get(&at).cloned().map(|mut read| {
            for operand in read.operands_mut() {
                self.read(operand, &mut site, held);
            }
            read
        });
        let written = self.write(read.as_ref().unwrap_or(stmt), &mut site, held);
        (read, written)
    }

    fn write(&mut self, stmt: &Stmt, site: &mut Site, held: &mut Held) -> Option<Write> {
        let (block, position) = (site.block, site.position);
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let place = self.place(addr, *width, site);
                held.retain(|other, _| self.apart(other, place));
                let written = low(value, *width).unwrap_or_else(|| {
                    let value = self.fresh(site);
                    Content::Value(value, width.saturating_mul(8).min(64))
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
                    let place = self.place(addr, width, site);
                    held.retain(|other, _| self.apart(other, place));
                    return Some(Write {
                        block,
                        position,
                        place,
                        constant: None,
                    });
                }
                MayWrite::Anything => *held = Held::default(),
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
            Some(value) => value.expr(),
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
                held.insert(place, Content::Value(name, bits));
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
    fn holding(&self, place: Place, held: &Held) -> Option<Content> {
        if let Some(value) = held.get(place) {
            return Some(value);
        }
        // The low bits of a wider place.
        held.based(place.base)
            .iter()
            .filter(|(other, _)| other.width > place.width)
            .filter(|(other, _)| {
                let past = if self.big_endian {
                    u64::from(other.width - place.width)
                } else {
                    0
                };
                other.offset.wrapping_add(past) & mask(self.bits) == place.offset
            })
            .min_by_key(|(other, _)| other.width)
            .and_then(|(_, value)| low(&value.expr(), place.width))
    }

    fn fresh(&mut self, site: &mut Site) -> RegisterIndex {
        let key = (site.block, site.position, site.loads);
        site.loads += 1;
        let values = &mut self.values;
        *self.named.entry(key).or_insert_with(|| {
            *values += 1;
            VALUE_BASE + (*values - 1) as RegisterIndex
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
            base: base as u32,
            offset: sum.constant,
            width,
        }
    }

    /// Whether two places share no byte whatever the values their addresses are counted
    /// from.
    fn apart(&self, one: Place, other: Place) -> bool {
        if one.base == other.base {
            return vlk_ir::ir::memory::apart(
                self.bits,
                (one.offset, one.width),
                (other.offset, other.width),
            );
        }
        let fixed = |place: Place| self.bases[place.base as usize].is_empty();
        self.framed(one) && fixed(other) || fixed(one) && self.framed(other)
    }

    fn framed(&self, place: Place) -> bool {
        self.frame
            .is_some_and(|stack| self.bases[place.base as usize] == [(stack, 1)])
    }

    /// Whether `value` was read from the frame, which nothing outside the function changes
    /// or watches.
    pub fn in_frame(&self, value: RegisterIndex) -> bool {
        self.reads
            .get(&value)
            .is_some_and(|read| self.framed(read.place))
    }

    /// The load that gave `value`.
    pub fn read_of(&self, value: RegisterIndex) -> Option<&Read> {
        self.reads.get(&value)
    }

    /// Whether memory still holds `value` where the statement at `position` of `block`
    /// starts.
    pub fn holds(
        &mut self,
        ssa: &Ssa,
        value: RegisterIndex,
        block: usize,
        position: usize,
    ) -> bool {
        let Some(place) = self.reads.get(&value).map(|read| read.place) else {
            return false;
        };
        let Some(mut held) = self.entry[block].clone() else {
            return false;
        };
        let stmts = &ssa.ir.code.blocks[block].stmts[..position];
        for (position, stmt) in stmts.iter().enumerate() {
            self.step(stmt, cfg::Place { block, position }, &mut held);
        }
        matches!(held.get(place), Some(Content::Value(index, _)) if index == value)
    }

    /// The constant that `value` was read from a frame slot as: the only write to the slot,
    /// on every path to the read, where the slot ends below `given`, the lowest address in
    /// the frame that anything else may write from.
    pub fn spilled(&self, ssa: &Ssa, value: RegisterIndex, given: impl Fn() -> i64) -> Option<u64> {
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
fn low(value: &Expr, width: u8) -> Option<Content> {
    let bits = u32::from(width) * 8;
    match value {
        Expr::Const(whole, origin) => {
            let bits = bits.min(64) as u8;
            Some(match value.clone().low(bits) {
                Expr::Const(value, origin) => Content::Constant(value, origin, 64),
                _ => Content::Constant(*whole, *origin, bits),
            })
        }
        Expr::Reg { index, width } => {
            Some(Content::Value(*index, (*width).min(bits.min(64) as u8)))
        }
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
