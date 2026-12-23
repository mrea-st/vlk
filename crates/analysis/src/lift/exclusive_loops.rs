//! Retry loops of an exclusive load and an exclusive store as atomic operations.
//!
//! The store succeeds only where nothing wrote the location since the load, and the loop
//! starts again where it did not, so the two are one update of the location. An update
//! that is an operation on the old value, or that ignores it, is that atomic operation;
//! one made only where the old value equals another is a compare-exchange. Any other
//! stays a loop around a compare-exchange with the value loaded.

use rustc_hash::FxHashMap;

use crate::analysis::value_width::value_width_in;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::visit::{children_mut, count_register, reads_memory};
use vlk_ir::ir::{
    AtomicOp, BinOp, Block, Cond, Expr, MachineInstruction, Ordering, RegRef, Stmt, StmtKind,
};

/// The largest expression followed from the load to the store.
const LARGEST: usize = 64;

/// `order` gives the order of an access with acquire and with release semantics, and
/// `observed` a register that keeps what a compare-exchange found.
pub(super) fn recover(blocks: &mut [Block], order: fn((bool, bool)) -> Ordering, observed: u16) {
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
            found.replace(blocks, order, observed);
        }
    }
}

/// What registers hold at a statement, in the values at the load; none where that grew
/// too large.
#[derive(Default)]
struct Values(FxHashMap<u16, Option<Expr>>);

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
                    Expr::bin(BinOp::And, value, Expr::constant(mask(u32::from(*width))))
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
            .filter(|value| crate::passes::copies::expr_size(value) <= LARGEST);
        self.0.insert(dest.index, value);
        Some(())
    }
}

struct Loop {
    load: (usize, usize),
    store: (usize, usize),
    width: u8,
    acquire: bool,
    release: bool,
    /// The register the load gives the old value in, and the store its status.
    loaded: u16,
    status: u16,
    address: Expr,
    update: Update,
}

enum Update {
    /// One operation on the location, whose operands are read at the load.
    Once(AtomicOp, Vec<Expr>),
    /// A comparison with the loaded value at the store.
    Compare,
}

impl Loop {
    fn find(blocks: &[Block], first: usize, entered: &FxHashMap<u64, usize>) -> Option<Self> {
        let start = &blocks[first];
        let at = start.stmts.iter().position(is_exclusive)?;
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
                    kind: StmtKind::Brif { cond, lhs, rhs, .. },
                    ..
                } if block == first => {
                    exit = Some((*cond, values.read(lhs), values.read(rhs)));
                    // The code after the branch is reached from it alone.
                    block += 1;
                    from = 0;
                    if entered.contains_key(&blocks.get(block)?.start) {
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
        if stored != width
            || values.read(target)? != *address
            || values.0.contains_key(&loaded.index)
            || count_register(address, loaded.index) != 0
            || !retries(&stmts[position + 1..], status.index, start.start)
        {
            return None;
        }
        let old = Old {
            register: loaded.index,
            bits: u32::from(*width) * 8,
        };
        // What the loop does before the load it does again when it retries.
        let update = (at == 0)
            .then(|| old.update(values.read(value)?, exit))
            .flatten()
            .unwrap_or(Update::Compare);
        Some(Self {
            load: (first, at),
            store: (block, position),
            width: *width,
            acquire: *acquire,
            release: *release,
            loaded: loaded.index,
            status: status.index,
            address: address.clone(),
            update,
        })
    }

    fn replace(self, blocks: &mut [Block], order: fn((bool, bool)) -> Ordering, observed: u16) {
        let bits = self.width * 8;
        let atomic = |op, ordering, inputs, output| {
            Stmt::machine(
                MachineInstruction::Atomic {
                    op,
                    width: self.width,
                    ordering,
                },
                inputs,
                vec![RegRef {
                    index: output,
                    width: bits,
                }],
            )
        };
        let ordering = order((self.acquire, self.release));
        let whole = Expr::reg(self.loaded, bits);
        let (load, stored, status) = match self.update {
            Update::Once(op, mut operands) => {
                operands.insert(0, self.address);
                let once = atomic(op, ordering, operands, self.loaded);
                (once, None, Expr::constant(0))
            }
            Update::Compare => {
                let StmtKind::Machine { inputs, .. } =
                    &blocks[self.store.0].stmts[self.store.1].kind
                else {
                    unreachable!("the exclusive store found");
                };
                let mut inputs = inputs.clone();
                inputs.push(whole.clone());
                let load = atomic(
                    AtomicOp::Load,
                    order((self.acquire, false)),
                    vec![self.address],
                    self.loaded,
                );
                let stored = atomic(AtomicOp::CompareExchange, ordering, inputs, observed);
                let status = Expr::truth(Cond::Ne, Expr::reg(observed, bits), whole.clone());
                (load, Some(stored), status)
            }
        };
        let (block, at) = self.store;
        let stmts = &mut blocks[block].stmts;
        let origin = stmts[at].origin();
        let once = stored.is_none();
        let status = Stmt::assign(
            RegRef {
                index: self.status,
                width: 64,
            },
            status,
        );
        stmts.splice(
            at..=at,
            stored
                .map(|stmt| stmt.with_origin(origin))
                .into_iter()
                .chain([status]),
        );
        if once {
            stmts.pop();
        }
        let (block, at) = self.load;
        let stmts = &mut blocks[block].stmts;
        let origin = stmts[at].origin();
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

/// Whether the block ends, after `stmts`, by going back to `start` where the status is
/// not zero.
fn retries(stmts: &[Stmt], status: u16, start: u64) -> bool {
    let mut values = Values::default();
    let Some((
        Stmt {
            kind:
                StmtKind::Brif {
                    cond: Cond::Ne,
                    lhs,
                    rhs,
                    target,
                    ..
                },
            ..
        },
        between,
    )) = stmts.split_last()
    else {
        return false;
    };
    *target == start
        && *rhs == Expr::Const(0)
        && between.iter().all(|stmt| values.follow(stmt).is_some())
        && values
            .read(lhs)
            .is_some_and(|tested| *low(&tested, 1) == Expr::reg(status, 64))
}

/// `expr` without the masks that keep its low `bits`.
fn low(expr: &Expr, bits: u32) -> &Expr {
    match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(kept) if kept & mask(bits) == mask(bits)) => {
            low(lhs, bits)
        }
        _ => expr,
    }
}

/// The value the load gave.
struct Old {
    register: u16,
    bits: u32,
}

impl Old {
    fn is(&self, expr: &Expr) -> bool {
        matches!(low(expr, self.bits), Expr::Reg { index, .. } if *index == self.register)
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
    ) -> Option<Update> {
        let Some((cond, lhs, rhs)) = exit else {
            let (op, operand) = self.operation(low(&new, self.bits))?;
            return Some(Update::Once(op, vec![operand]));
        };
        let expected = match (lhs?, rhs?) {
            (lhs, rhs) if self.is(&lhs) => rhs,
            (lhs, rhs) if self.is(&rhs) => lhs,
            _ => return None,
        };
        let compares = cond == Cond::Ne
            && !self.read_in(&expected)
            && value_width_in(&expected, &FxHashMap::default()) <= self.bits;
        if !compares || self.read_in(&new) {
            return None;
        }
        Some(Update::Once(AtomicOp::CompareExchange, vec![new, expected]))
    }

    fn operation(&self, new: &Expr) -> Option<(AtomicOp, Expr)> {
        if !self.read_in(new) {
            return Some((AtomicOp::Exchange, new.clone()));
        }
        let Expr::Bin { op, lhs, rhs } = new else {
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
