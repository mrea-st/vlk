//! Loads of the frame replaced by what was stored there.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::cfg::{Cfg, Forward, Place, forward};
use vlk_ir::ir::frame::{Address, Base, Frame, Rules, State, Value};
use vlk_ir::ir::semantics::{mask, operand_width, width};
use vlk_ir::ir::visit::{collect_reads, for_each_write, loads, statement_loads};
use vlk_ir::ir::{BinOp, Cond, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;

use super::writes::Writes;
use crate::passes::copies::{comparison_preserved, truncated};

/// Replaces a load of the frame with the value stored there, on every path to it, with
/// nothing between that may have written the bytes or changed the value:
/// `*(u32 *)&local_3 = w8; x8 = *(u32 *)&local_3;` leaves `x8 = w8;`.
pub fn forward_stored_values(ir: &mut FunctionIr) {
    crate::passes::checked("passes::memory::forward_stored_values", ir, unchecked)
}

/// What bytes of the frame hold.
#[derive(Clone, Debug, PartialEq)]
struct Stored {
    at: Address,
    bytes: u8,
    value: Expr,
    reads: FxHashSet<u16>,
    /// The memory `value` loads, each with the place it is at.
    loads: Vec<(Expr, Value, u8)>,
}

impl Stored {
    fn new(at: Address, bytes: u8, value: &Expr, state: &State) -> Self {
        let mut reads = FxHashSet::default();
        collect_reads(value, &mut reads);
        Self {
            at,
            bytes,
            value: value.clone(),
            reads,
            loads: loads(value)
                .into_iter()
                .map(|(addr, bytes)| (addr.clone(), state.value(addr), bytes))
                .collect(),
        }
    }
}

struct Stores<'a> {
    frame: &'a Frame,
    convention: Convention,
    sp: u16,
    /// What is known of the frame where the walk is.
    state: Option<State>,
}

impl Stores<'_> {
    /// What is known of the frame before the statement at `at`: a block is walked from
    /// its start.
    fn state(&mut self, at: Place) -> &mut State {
        if at.position == 0 {
            self.state = self.frame.entry(at.block).cloned();
        }
        self.state
            .as_mut()
            .expect("a block that is entered has a frame")
    }

    /// Forgets what `stmt` may change.
    fn forget(&mut self, known: &mut Vec<Stored>, at: Place, stmt: &Stmt) {
        let (convention, sp) = (self.convention, self.sp);
        let writes = Writes::of(stmt, at, self.state(at), convention);
        if !matches!(writes, Writes::Nothing) {
            known.retain(|stored| {
                writes.leaves(stored.at, stored.bytes)
                    && stored
                        .loads
                        .iter()
                        .all(|(addr, place, bytes)| writes.leaves_load(addr, *place, *bytes))
            });
        }
        known.retain(|stored| !super::rounds_otherwise(&stored.value, stmt));
        for_each_write(stmt, |register| {
            known.retain(|stored| {
                !stored.reads.contains(&register)
                    // An address counted from where this statement set the stack pointer
                    // before, in a loop, is counted from elsewhere now.
                    && !(register == sp
                        && matches!(stored.at.base, Base::Moved { at: moved, .. } if moved == at))
            });
        });
    }

    fn remember(&mut self, known: &mut Vec<Stored>, at: Place, stmt: &Stmt) {
        let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
        else {
            return;
        };
        let convention = self.convention;
        let state = self.state(at);
        let Some(place) = state.value(addr).in_frame() else {
            return;
        };
        let stored = Stored::new(place, *width, value, state);
        let writes = Writes::of(stmt, at, state, convention);
        if stored
            .loads
            .iter()
            .all(|(addr, place, bytes)| writes.leaves_load(addr, *place, *bytes))
        {
            known.push(stored);
        }
    }
}

impl Forward for Stores<'_> {
    type State = Vec<Stored>;

    fn step(&mut self, known: &mut Vec<Stored>, at: Place, stmt: &Stmt) {
        self.forget(known, at, stmt);
        // A load moves to no other block, where it may run when it did not.
        if matches!(&stmt.kind, StmtKind::Store { value, .. } if !vlk_ir::ir::visit::reads_memory(value))
        {
            self.remember(known, at, stmt);
        }
        self.state(at).step(at, stmt);
    }

    fn join(&self, known: &mut Vec<Stored>, other: &Vec<Stored>, _: usize) -> bool {
        let before = known.len();
        known.retain(|stored| other.contains(stored));
        known.len() != before
    }

    fn unwind(&mut self, known: &mut Vec<Stored>, at: Place, call: &Stmt) {
        self.forget(known, at, call);
    }
}

fn unchecked(ir: &mut FunctionIr) {
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::Store { .. }))
    {
        return;
    }
    let cfg = Cfg::with_unknown_cases(ir);
    let frame = Frame::new(&ir.blocks, &cfg, Rules::of(ir));
    let mut stores = Stores {
        frame: &frame,
        convention: ir.convention,
        sp: vlk_arch::arch::stack_pointer(ir.isa),
        state: None,
    };
    let entries = forward(&mut stores, &ir.blocks, &cfg, [(0, Vec::new())]);
    let mut slots: FxHashMap<Base, Vec<(Address, u8)>> = FxHashMap::default();
    frame.visit(&ir.blocks, |state, _, stmt| {
        for (addr, bytes) in statement_loads(stmt) {
            if let Some(at) = state.value(addr).in_frame() {
                slots.entry(at.base).or_default().push((at, bytes));
            }
        }
    });
    let readers = |at: Address, bytes: u8| {
        slots.get(&at.base).map_or(0, |reads| {
            reads
                .iter()
                .filter(|(read, width)| !read.apart(*width, at, bytes))
                .count()
        })
    };
    let big_endian = ir.big_endian;
    for (block, entry) in entries.into_iter().enumerate() {
        let Some(mut known) = entry else {
            continue;
        };
        for (position, stmt) in ir.blocks[block].stmts.iter_mut().enumerate() {
            let at = Place { block, position };
            let original = stmt.clone();
            let from = Known {
                stored: &known,
                state: stores.state(at),
                big_endian,
            };
            if let StmtKind::Brif { cond, lhs, rhs, .. } = &mut stmt.kind {
                from.compare(*cond, lhs, rhs);
            } else {
                for operand in stmt.operands_mut() {
                    from.forward(operand);
                }
            }
            stores.forget(&mut known, at, &original);
            // A value read from memory outside the frame moves only into the slot's one
            // reader, which then needs no store, rather than being read again beside it.
            let again = match &mut stmt.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let state = stores.state(at);
                    loads(value)
                        .into_iter()
                        .any(|(addr, _)| state.value(addr).in_frame().is_none())
                        && state
                            .value(addr)
                            .in_frame()
                            .is_some_and(|at| readers(at, *width) > 1)
                }
                _ => false,
            };
            if !again {
                stores.remember(&mut known, at, stmt);
            }
            stores.state(at).step(at, &original);
        }
    }
}

/// What a load of `bytes` gives where they were stored as `value`: only the stored bytes,
/// extended its own way.
pub(super) fn loaded(value: &Expr, bytes: u8, signed: bool) -> Expr {
    match (bytes, signed) {
        (8, _) => value.clone(),
        (_, true) => Expr::SignExtend {
            value: Box::new(value.clone()),
            width: bytes,
        },
        (_, false) => {
            let bits = bytes.saturating_mul(8);
            match value {
                Expr::Reg { index, width } if *width >= bits => Expr::reg(*index, bits),
                _ if width(value) == u32::from(bits) => truncated(value, bits),
                _ => low(value.clone(), bits),
            }
        }
    }
}

fn low(value: Expr, bits: u8) -> Expr {
    Expr::bin(BinOp::And, value, Expr::Const(mask(u32::from(bits))))
}

struct Known<'a> {
    stored: &'a [Stored],
    state: &'a State,
    big_endian: bool,
}

impl Known<'_> {
    fn compare(&self, cond: Cond, lhs: &mut Expr, rhs: &mut Expr) {
        let bits = operand_width(lhs, rhs);
        let original = (lhs.clone(), rhs.clone());
        self.forward(lhs);
        self.forward(rhs);
        if !comparison_preserved(cond, bits, lhs, rhs) {
            (*lhs, *rhs) = original;
        }
    }

    /// Replaces the loads in `expr` of bytes that are known.
    fn forward(&self, expr: &mut Expr) {
        match expr {
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                let at = self.state.value(addr).in_frame();
                self.forward(addr);
                if let Some(value) = at.and_then(|at| self.load(at, *width, *signed)) {
                    *expr = value;
                }
            }
            Expr::Bin { op, lhs, rhs } => {
                // A signed operation reads the sign at its operands' width.
                let original = matches!(op, BinOp::Sar | BinOp::DivS | BinOp::ModS)
                    .then(|| (lhs.clone(), rhs.clone(), operand_width(lhs, rhs)));
                self.forward(lhs);
                self.forward(rhs);
                if let Some((left, right, bits)) = original
                    && operand_width(lhs, rhs) != bits
                {
                    (*lhs, *rhs) = (left, right);
                }
            }
            Expr::Select {
                cond,
                lhs,
                rhs,
                then,
                els,
            } => {
                self.compare(*cond, lhs, rhs);
                self.forward(then);
                self.forward(els);
            }
            _ => {
                for child in vlk_ir::ir::visit::children_mut(expr) {
                    self.forward(child);
                }
            }
        }
    }

    fn load(&self, at: Address, bytes: u8, signed: bool) -> Option<Expr> {
        let whole = self
            .stored
            .iter()
            .find(|stored| stored.at == at && stored.bytes == bytes);
        if let Some(stored) = whole {
            return Some(loaded(&stored.value, bytes, signed));
        }
        self.copied(at, bytes, signed)
            .or_else(|| self.part(at, bytes, signed))
            .or_else(|| self.joined(at, bytes, signed))
    }

    /// The store of the byte at `at`, and which of its bytes that is.
    fn holding(&self, at: Address) -> Option<(&Stored, i64)> {
        self.stored.iter().find_map(|stored| {
            let within = at.offset.checked_sub(stored.at.offset)?;
            (stored.at.base == at.base && within >= 0 && within < i64::from(stored.bytes))
                .then_some((stored, within))
        })
    }

    /// The load of bytes that stores copied from memory still holding them, from where
    /// they came: the pieces it covers come from one run of bytes in their order, in either
    /// byte order.
    fn copied(&self, at: Address, bytes: u8, signed: bool) -> Option<Expr> {
        let mut source: Option<(&Expr, i64)> = None;
        let mut done = 0;
        while done < i64::from(bytes) {
            let (stored, within) = self.holding(Address {
                offset: at.offset.checked_add(done)?,
                ..at
            })?;
            let Expr::Load { addr, width, .. } = &stored.value else {
                return None;
            };
            let (base, offset) = super::split_offset(addr);
            let origin = offset.wrapping_add(within).wrapping_sub(done);
            if *width != stored.bytes || source.is_some_and(|source| source != (base, origin)) {
                return None;
            }
            source = Some((base, origin));
            done += i64::from(stored.bytes) - within;
        }
        let (base, origin) = source?;
        let from = if origin == 0 {
            base.clone()
        } else {
            Expr::bin(BinOp::Add, base.clone(), Expr::Const(origin as u64))
        };
        Some(Expr::Load {
            addr: Box::new(from),
            width: bytes,
            signed,
        })
    }

    /// The bytes a load reads from inside a wider value. The printed C reads memory in its
    /// host's byte order, so on a big-endian target such a load reads them out of the
    /// value; on a little-endian one it reads memory as the target does, and only a
    /// constant's bytes are taken from it.
    fn part(&self, at: Address, bytes: u8, signed: bool) -> Option<Expr> {
        let (stored, within) = self.holding(at)?;
        let above = i64::from(stored.bytes.checked_sub(bytes)?).checked_sub(within)?;
        if above < 0 || !self.big_endian && !matches!(stored.value, Expr::Const(_)) {
            return None;
        }
        let place = if self.big_endian { above } else { within };
        let part = Expr::bin(
            BinOp::Shr,
            stored.value.clone(),
            Expr::Const(place as u64 * 8),
        );
        Some(extended(low(part, bytes * 8), bytes, signed))
    }

    /// The value a load reads from several narrower stores that cover its bytes between
    /// them. As for [`Known::part`], only a big-endian target needs it.
    fn joined(&self, at: Address, bytes: u8, signed: bool) -> Option<Expr> {
        if !self.big_endian {
            return None;
        }
        let mut left = bytes;
        let mut joined: Option<Expr> = None;
        while left > 0 {
            let (stored, within) = self.holding(Address {
                offset: at.offset.checked_add(i64::from(bytes - left))?,
                ..at
            })?;
            left = left.checked_sub(stored.bytes).filter(|_| within == 0)?;
            let part = low(stored.value.clone(), stored.bytes * 8);
            let placed = if left == 0 {
                part
            } else {
                Expr::bin(BinOp::Shl, part, Expr::Const(u64::from(left) * 8))
            };
            joined = Some(match joined {
                None => placed,
                Some(above) => Expr::bin(BinOp::Or, placed, above),
            });
        }
        Some(extended(joined?, bytes, signed))
    }
}

fn extended(value: Expr, bytes: u8, signed: bool) -> Expr {
    if signed {
        Expr::SignExtend {
            value: Box::new(value),
            width: bytes,
        }
    } else {
        value
    }
}
