//! Exclusive loads and stores as atomic operations.
//!
//! The store succeeds only where nothing wrote the location since the load. In a loop that
//! starts again where it did not, the two are one update of the location. An update that is
//! an operation on the old value, or that ignores it, is that atomic operation; one made
//! only where the old value equals another is a compare-exchange. Any other store is a
//! compare-exchange with the value loaded.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashMap;

use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{self, Cfg, Place};
use vlk_ir::ir::semantics::{mask, value_width_in};
use vlk_ir::ir::visit::{children_mut, count_register, reads_memory};
use vlk_ir::ir::{
    AtomicOp, BinOp, Block, Cond, Expr, MachineInstruction, Ordering, RegRef, Select, Stmt,
    StmtKind,
};

/// The largest expression followed from the load to the store.
const LARGEST: usize = 64;

/// The order of an access with acquire or release semantics or both. Both together give
/// the order C calls sequentially consistent, the strongest the pair can stand for.
pub(super) fn ordering(acquires_and_releases: (bool, bool)) -> Ordering {
    match acquires_and_releases {
        (false, false) => Ordering::Relaxed,
        (true, false) => Ordering::Acquire,
        (false, true) => Ordering::Release,
        (true, true) => Ordering::SeqCst,
    }
}

/// `observed` is a register that keeps what a compare-exchange found, of code
/// for `isa`.
pub(super) fn recover(blocks: &mut [Block], observed: RegisterIndex, isa: Isa) {
    let mut entered: FxHashMap<u64, usize> = FxHashMap::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Br { target, .. }
        | StmtKind::Brif { target, .. }
        | StmtKind::BrifFlags { target, .. } = &stmt.kind
        {
            *entered.entry(*target).or_default() += 1;
        }
    }
    for first in 0..blocks.len() {
        if let Some(found) = Loop::find(blocks, first, &entered) {
            found.replace(blocks);
        }
    }
    replace_pairs(
        blocks,
        observed,
        u32::from(vlk_arch::arch::pointer_bytes(isa)) * 8,
    );
}

/// An exclusive load that no store has used yet.
#[derive(Clone, PartialEq)]
struct Reservation {
    /// The expressions that still give its address.
    addresses: Vec<Expr>,
    width: u8,
    acquire: bool,
    /// The register that holds the loaded value.
    loaded: RegisterIndex,
    /// The loads it may be of.
    loads: BTreeSet<Place>,
}

/// What is known on the ways to a statement: what registers were assigned, in the values
/// registers hold now, and the reservation they all leave.
#[derive(Clone, Default, PartialEq)]
struct Pairing {
    copies: FxHashMap<RegisterIndex, Expr>,
    reservation: Option<Reservation>,
}

/// An exclusive load or store of one register: whether it loads, its width and whether it
/// acquires or releases, its inputs and its output.
fn single(stmt: &Stmt) -> Option<(bool, u8, bool, &[Expr], RegisterIndex)> {
    match &stmt.kind {
        StmtKind::Machine {
            instruction:
                MachineInstruction::ArmExclusive {
                    load,
                    width,
                    pair: false,
                    ordered,
                },
            inputs,
            outputs,
            ..
        } => match outputs.as_slice() {
            [output] => Some((*load, *width, *ordered, inputs, output.index)),
            _ => None,
        },
        _ => None,
    }
}

/// `expr` as an address of `bits`.
fn address(expr: &Expr, bits: u32) -> Expr {
    match low(expr, bits) {
        Expr::Reg { index, width } if u32::from(*width) >= bits => Expr::reg(*index, 64),
        other => other.clone(),
    }
}

impl Pairing {
    fn step(&mut self, at: Place, stmt: &Stmt, bits: u32) {
        let reserved = match single(stmt) {
            Some((true, width, acquire, [location], loaded)) => {
                let location = address(location, bits);
                let source = match &location {
                    Expr::Reg { index, .. } => self.copies.get(index).cloned(),
                    _ => None,
                };
                let same = self
                    .copies
                    .iter()
                    .filter(|(_, value)| **value == location || Some(*value) == source.as_ref())
                    .map(|(register, _)| Expr::reg(*register, 64));
                let mut addresses: Vec<Expr> = same.collect();
                addresses.extend(source);
                addresses.push(location);
                Some(Reservation {
                    addresses,
                    width,
                    acquire,
                    loaded,
                    loads: BTreeSet::from([at]),
                })
            }
            _ => None,
        };
        let assigned = match &stmt.kind {
            StmtKind::Assign { dest, value, .. }
                if u32::from(dest.width) >= bits
                    && !reads_memory(value)
                    && !vlk_ir::ir::visit::larger_than(value, LARGEST) =>
            {
                Some((dest.index, address(value, bits)))
            }
            _ => None,
        };
        let holds = assigned.as_ref().is_some_and(|(_, value)| {
            self.reservation
                .as_ref()
                .is_some_and(|reservation| reservation.addresses.contains(value))
        });
        match &stmt.kind {
            StmtKind::Call(_) => *self = Self::default(),
            StmtKind::Store { .. } | StmtKind::Unsupported { .. } => self.reservation = None,
            StmtKind::Machine { instruction, .. }
                if !matches!(instruction, MachineInstruction::Fence(_)) =>
            {
                self.reservation = reserved;
            }
            _ => {}
        }
        // A load leaves its value in the register it writes.
        let loads = matches!(single(stmt), Some((true, ..)));
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            self.copies.remove(&register);
            self.copies
                .retain(|_, value| count_register(value, register) == 0);
            if let Some(reservation) = &mut self.reservation {
                reservation
                    .addresses
                    .retain(|address| count_register(address, register) == 0);
                if reservation.addresses.is_empty() || !loads && reservation.loaded == register {
                    self.reservation = None;
                }
            }
        });
        if let Some((register, value)) = assigned
            && count_register(&value, register) == 0
        {
            if holds && let Some(reservation) = &mut self.reservation {
                reservation.addresses.push(Expr::reg(register, 64));
            }
            self.copies.insert(register, value);
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        let forgotten = cfg::agree(&mut self.copies, &other.copies);
        let joined = match (&self.reservation, &other.reservation) {
            (Some(known), Some(other))
                if (known.width, known.loaded) == (other.width, other.loaded) =>
            {
                let mut joined = known.clone();
                joined
                    .addresses
                    .retain(|address| other.addresses.contains(address));
                joined.acquire |= other.acquire;
                joined.loads.extend(&other.loads);
                Some(joined).filter(|joined| !joined.addresses.is_empty())
            }
            _ => None,
        };
        cfg::replace(&mut self.reservation, joined) || forgotten
    }
}

/// Makes each exclusive store a compare-exchange with what the load before it gave, on
/// whichever way that came, and those loads atomic loads. Where the load of one store is
/// not known, all stay, as half a pair would never succeed.
fn replace_pairs(blocks: &mut [Block], observed: RegisterIndex, bits: u32) {
    let stores = |stmt: &Stmt| matches!(single(stmt), Some((false, ..)));
    if !blocks.iter().any(|block| block.stmts.iter().any(stores)) {
        return;
    }
    let mut analysis = cfg::analysis(
        |state: &mut Pairing, at, stmt| state.step(at, stmt, bits),
        Pairing::join,
    );
    let entries = cfg::forward(
        &mut analysis,
        blocks,
        &Cfg::normal(blocks),
        [(0, Pairing::default())],
    );
    let mut replaced: BTreeMap<Place, Vec<Stmt>> = BTreeMap::new();
    let mut loads: BTreeSet<Place> = BTreeSet::new();
    let atomic = |op, width, ordering, inputs| {
        Stmt::machine(
            MachineInstruction::Atomic {
                op,
                width,
                ordering,
            },
            inputs,
            vec![RegRef {
                index: observed,
                width: width * 8,
            }],
        )
    };
    let whole = |index| RegRef { index, width: 64 };
    for (index, (block, entry)) in blocks.iter().zip(entries).enumerate() {
        let mut state = entry.unwrap_or_default();
        for (position, stmt) in block.stmts.iter().enumerate() {
            let at = Place {
                block: index,
                position,
            };
            if let Some((false, width, release, inputs, status)) = single(stmt) {
                let ([target, _], Some(reservation)) = (inputs, &state.reservation) else {
                    return;
                };
                if reservation.width != width
                    || !reservation.addresses.contains(&address(target, bits))
                {
                    return;
                }
                let loaded = Expr::reg(reservation.loaded, width * 8);
                let mut inputs = inputs.to_vec();
                inputs.push(loaded.clone());
                let failed =
                    Expr::holds(Cond::Ne, width * 8, Expr::reg(observed, width * 8), loaded);
                let order = ordering((reservation.acquire, release));
                replaced.insert(
                    at,
                    vec![
                        atomic(AtomicOp::CompareExchange, width, order, inputs),
                        Stmt::assign(whole(status), failed),
                    ],
                );
                loads.extend(&reservation.loads);
            }
            state.step(at, stmt, bits);
        }
    }
    for at in loads {
        let Some((_, width, acquire, inputs, loaded)) =
            single(&blocks[at.block].stmts[at.position])
        else {
            unreachable!("a load that left a reservation");
        };
        let order = ordering((acquire, false));
        replaced.insert(
            at,
            vec![
                atomic(AtomicOp::Load, width, order, inputs.to_vec()),
                Stmt::assign(whole(loaded), Expr::reg(observed, width * 8)),
            ],
        );
    }
    for (at, mut stmts) in replaced.into_iter().rev() {
        let block = &mut blocks[at.block].stmts;
        let origin = block[at.position].at;
        let first = stmts.remove(0).with_origin(origin);
        block.splice(
            at.position..=at.position,
            std::iter::once(first).chain(stmts),
        );
    }
}

/// What registers hold at a statement, in the values at the load; none where that grew
/// too large.
#[derive(Default)]
struct Values(FxHashMap<RegisterIndex, Option<Expr>>);

impl Values {
    fn read(&self, expr: &Expr) -> Option<Expr> {
        let mut read = expr.clone();
        self.resolve(&mut read)?;
        Some(read)
    }

    fn resolve(&self, expr: &mut Expr) -> Option<()> {
        if let Expr::Reg { index, width } = expr {
            if let Some(value) = self.0.get(index) {
                let value = value.clone()?;
                *expr = if *width < 64 {
                    Expr::bin(BinOp::And, value, Expr::number(mask(u32::from(*width))))
                } else {
                    value
                };
            }
            return Some(());
        }
        children_mut(expr)
            .into_iter()
            .try_for_each(|child| self.resolve(child))
    }

    /// Follows an assignment that reads no memory; none for any other statement.
    fn follow(&mut self, stmt: &Stmt) -> Option<()> {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            return None;
        };
        if reads_memory(value) || dest.width != 64 {
            return None;
        }
        let value = self
            .read(value)
            .filter(|value| !vlk_ir::ir::visit::larger_than(value, LARGEST));
        self.0.insert(dest.index, value);
        Some(())
    }
}

struct Loop {
    load: (usize, usize),
    store: (usize, usize),
    /// The block that follows once the store succeeded.
    next: usize,
    width: u8,
    acquire: bool,
    release: bool,
    /// The register the load gives the old value in, and the store its status.
    loaded: RegisterIndex,
    status: RegisterIndex,
    address: Expr,
    op: AtomicOp,
    /// What the operation takes after the address, read at the load.
    operands: Vec<Expr>,
}

impl Loop {
    fn find(blocks: &[Block], first: usize, entered: &FxHashMap<u64, usize>) -> Option<Self> {
        let start = &blocks[first];
        // What the loop does before the load it would do again when it retries.
        let at = start.stmts.iter().position(is_exclusive)?;
        if at != 0 {
            return None;
        }
        let StmtKind::Machine {
            instruction:
                MachineInstruction::ArmExclusive {
                    load: true,
                    width,
                    pair: false,
                    ordered: acquire,
                },
            inputs,
            outputs,
            ..
        } = &start.stmts[at].kind
        else {
            return None;
        };
        let ([address], [loaded]) = (inputs.as_slice(), outputs.as_slice()) else {
            return None;
        };
        let mut values = Values::default();
        let mut exit = None;
        let (mut block, mut from) = (first, at + 1);
        let position = loop {
            let stmts = &blocks[block].stmts;
            let position = (from..stmts.len()).find(|at| values.follow(&stmts[*at]).is_none())?;
            match &stmts[position] {
                stmt if is_exclusive(stmt) => break position,
                Stmt {
                    kind: StmtKind::Brif { .. },
                    ..
                } if block == first => {
                    let leaves = Branch::ending(blocks, block)?;
                    exit = Some((
                        leaves.cond,
                        values.read(leaves.lhs),
                        values.read(leaves.rhs),
                    ));
                    // The code after the branch is reached from it alone.
                    let own = usize::from(leaves.next != block + 1);
                    block = leaves.next;
                    from = 0;
                    let entries = entered.get(&blocks.get(block)?.start);
                    if entries.copied().unwrap_or_default() != own {
                        return None;
                    }
                }
                _ => return None,
            }
        };
        let stmts = &blocks[block].stmts;
        let StmtKind::Machine {
            instruction:
                MachineInstruction::ArmExclusive {
                    load: false,
                    width: stored,
                    pair: false,
                    ordered: release,
                },
            inputs,
            outputs,
            ..
        } = &stmts[position].kind
        else {
            return None;
        };
        let ([target, value], [status]) = (inputs.as_slice(), outputs.as_slice()) else {
            return None;
        };
        let again = Branch::ending(blocks, block)?;
        let between = &stmts[position + 1..stmts.len() - 1];
        if stored != width
            || values.read(target)? != *address
            || values.0.contains_key(&loaded.index)
            || count_register(address, loaded.index) != 0
            || again.target != start.start
            || !again.on_failure(between, status.index)
        {
            return None;
        }
        let old = Old {
            register: loaded.index,
            bits: u32::from(*width) * 8,
        };
        let (op, operands) = old.update(values.read(value)?, exit)?;
        Some(Self {
            load: (first, at),
            store: (block, position),
            next: again.next,
            width: *width,
            acquire: *acquire,
            release: *release,
            loaded: loaded.index,
            status: status.index,
            address: address.clone(),
            op,
            operands,
        })
    }

    fn replace(self, blocks: &mut [Block]) {
        let bits = self.width * 8;
        let whole = Expr::reg(self.loaded, bits);
        let mut inputs = self.operands;
        inputs.insert(0, self.address);
        let load = Stmt::machine(
            MachineInstruction::Atomic {
                op: self.op,
                width: self.width,
                ordering: ordering((self.acquire, self.release)),
            },
            inputs,
            vec![RegRef {
                index: self.loaded,
                width: bits,
            }],
        );
        let (block, at) = self.store;
        let past = (self.next != block + 1).then(|| Stmt::branch(blocks[self.next].start));
        let stmts = &mut blocks[block].stmts;
        stmts[at] = Stmt::assign(
            RegRef {
                index: self.status,
                width: 64,
            },
            Expr::number(0),
        );
        stmts.pop();
        stmts.extend(past);
        let (block, at) = self.load;
        let stmts = &mut blocks[block].stmts;
        let origin = stmts[at].at;
        stmts[at] = load.with_origin(origin);
        // The operation gives the old value at the width of the location.
        let narrowed = [(self.loaded, whole)];
        let after = (self.store.0 != self.load.0).then_some((self.store.0, 0));
        for (block, from) in [(self.load.0, at + 1)].into_iter().chain(after) {
            for stmt in blocks[block].stmts.iter_mut().skip(from) {
                if vlk_ir::ir::visit::statement_writes_register(stmt, self.loaded) {
                    break;
                }
                vlk_ir::ir::visit::replace_reads(stmt, &narrowed);
            }
        }
    }
}

fn is_exclusive(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: MachineInstruction::ArmExclusive { .. },
            ..
        }
    )
}

/// The conditional branch a block ends in.
struct Branch<'a> {
    cond: Cond,
    lhs: &'a Expr,
    rhs: &'a Expr,
    target: u64,
    /// The block that follows where it is not taken.
    next: usize,
}

impl<'a> Branch<'a> {
    /// The branch of `blocks[at]`. One past a block that only branches elsewhere is the
    /// opposite branch to there, as 32-bit ARM code lifts.
    fn ending(blocks: &'a [Block], at: usize) -> Option<Self> {
        let StmtKind::Brif {
            cond,
            lhs,
            rhs,
            target,
            ..
        } = &blocks[at].stmts.last()?.kind
        else {
            return None;
        };
        let (cond, target, next) = match &blocks[at + 1..] {
            [passed, after, ..] if after.start == *target => match passed.stmts.as_slice() {
                [
                    Stmt {
                        kind: StmtKind::Br { target, .. },
                        ..
                    },
                ] => (cond.invert(), *target, at + 2),
                _ => (*cond, *target, at + 1),
            },
            _ => (*cond, *target, at + 1),
        };
        Some(Self {
            cond,
            lhs,
            rhs,
            target,
            next,
        })
    }

    /// Whether it is taken, after the statements `between`, where the status is not zero.
    fn on_failure(&self, between: &[Stmt], status: RegisterIndex) -> bool {
        let mut values = Values::default();
        between.iter().all(|stmt| values.follow(stmt).is_some())
            && values
                .read(self.lhs)
                .zip(values.read(self.rhs))
                .is_some_and(|(lhs, rhs)| {
                    let (cond, lhs, rhs) = test(self.cond, lhs, rhs);
                    cond == Cond::Ne
                        && rhs == Expr::number(0)
                        && matches!(low(&lhs, 1), Expr::Reg { index, .. } if *index == status)
                })
    }
}

/// The comparison that decides a test of its truth value against zero.
fn test(cond: Cond, lhs: Expr, rhs: Expr) -> (Cond, Expr, Expr) {
    if rhs == Expr::number(0)
        && matches!(cond, Cond::Eq | Cond::Ne)
        && let Some(Select {
            cond: inner,
            lhs: left,
            rhs: right,
            then,
            els,
            ..
        }) = low(&lhs, 1).as_select()
        && (then, els) == (&Expr::number(1), &Expr::number(0))
    {
        let inner = if cond == Cond::Ne {
            *inner
        } else {
            inner.invert()
        };
        return test(inner, left.clone(), right.clone());
    }
    (cond, lhs, rhs)
}

/// `expr` without the masks and extensions that keep its low `bits`.
fn low(expr: &Expr, bits: u32) -> &Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(kept, _) if kept & mask(bits) == mask(bits)) => {
            low(lhs, bits)
        }
        Expr::SignExtend { value, width } if u32::from(*width) * 8 >= bits => low(value, bits),
        _ => expr,
    }
}

/// The value the load gave.
struct Old {
    register: RegisterIndex,
    bits: u32,
}

impl Old {
    fn is(&self, expr: &Expr) -> bool {
        matches!(low(expr, self.bits), Expr::Reg { index, .. } if *index == self.register)
    }

    /// Whether `expr` is a value of the location's width, sign-extended.
    fn extended(&self, expr: &Expr) -> bool {
        self.bits < 64
            && matches!(expr, Expr::SignExtend { width, .. } if u32::from(*width) * 8 <= self.bits)
    }

    fn read_in(&self, expr: &Expr) -> bool {
        count_register(expr, self.register) != 0
    }

    /// The one operation that stores `new`, where nothing between load and store leaves
    /// the loop but `exit`.
    fn update(
        &self,
        new: Expr,
        exit: Option<(Cond, Option<Expr>, Option<Expr>)>,
    ) -> Option<(AtomicOp, Vec<Expr>)> {
        let Some((cond, lhs, rhs)) = exit else {
            let (op, operand) = self.operation(low(&new, self.bits))?;
            return Some((op, vec![operand]));
        };
        let (cond, lhs, rhs) = test(cond, lhs?, rhs?);
        let (old, expected) = if self.is(&lhs) {
            (lhs, rhs)
        } else if self.is(&rhs) {
            (rhs, lhs)
        } else {
            return None;
        };
        // A sign-extended value equals another only where that is one too.
        let width = value_width_in(&expected, &FxHashMap::default());
        let compares = if self.extended(&old) {
            width < self.bits || self.extended(&expected)
        } else {
            width <= self.bits
        };
        if cond != Cond::Ne || !compares || self.read_in(&expected) || self.read_in(&new) {
            return None;
        }
        let expected = low(&expected, self.bits).clone();
        Some((AtomicOp::CompareExchange, vec![new, expected]))
    }

    fn operation(&self, new: &Expr) -> Option<(AtomicOp, Expr)> {
        if !self.read_in(new) {
            return Some((AtomicOp::Exchange, new.clone()));
        }
        let Expr::Bin { op, lhs, rhs, .. } = new else {
            return None;
        };
        let op = match op {
            BinOp::Add => AtomicOp::Add,
            BinOp::Sub => AtomicOp::Sub,
            BinOp::And => AtomicOp::And,
            BinOp::Or => AtomicOp::Or,
            BinOp::Xor => AtomicOp::Xor,
            _ => return None,
        };
        let operand = if self.is(lhs) {
            rhs
        } else if self.is(rhs) && op != AtomicOp::Sub {
            lhs
        } else {
            return None;
        };
        (!self.read_in(operand)).then(|| (op, operand.as_ref().clone()))
    }
}
