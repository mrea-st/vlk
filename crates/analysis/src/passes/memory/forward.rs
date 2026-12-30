//! Loads of the frame replaced by what was stored there.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::cfg::{Cfg, Forward, Place, forward};
use vlk_ir::ir::frame::{Address, Base, Cursor, Frame, State, Value, VolatileSlots};
use vlk_ir::ir::semantics::{mask, width};
use vlk_ir::ir::visit::{collect_reads, for_each_write, loads, statement_loads};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::Convention;

use super::writes::Writes;
use crate::passes::copies::truncated;

/// Replaces a load of the frame with the value stored there, on every path to it, with
/// nothing between that may have written the bytes or changed the value:
/// `*(u32 *)&local_3 = w8; x8 = *(u32 *)&local_3;` leaves `x8 = w8;`.
pub fn forward_stored_values(ir: &mut FunctionIr) {
    crate::observer::checked("passes::memory::forward_stored_values", ir, unchecked)
}

/// What bytes of the frame hold.
#[derive(Clone, Debug, PartialEq)]
struct Stored {
    at: Address,
    bytes: u8,
    value: Expr,
    reads: FxHashSet<RegisterIndex>,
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
    frame: Cursor<'a>,
    volatile: &'a VolatileSlots,
    convention: Convention,
    sp: RegisterIndex,
}

impl Stores<'_> {
    /// Forgets what `stmt` may change.
    fn forget(&mut self, known: &mut Vec<Stored>, at: Place, stmt: &Stmt) {
        if known.is_empty() {
            return;
        }
        let (convention, sp) = (self.convention, self.sp);
        let writes = Writes::of(stmt, self.frame.before(at), convention);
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
        let volatile = self.volatile;
        let state = self.frame.before(at);
        let Some(place) = state.value(addr).in_frame() else {
            return;
        };
        if volatile.hold(place, *width) {
            return;
        }
        let stored = Stored::new(place, *width, value, state);
        let writes = Writes::of(stmt, state, convention);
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
        self.frame.step(at, stmt);
    }

    fn join(&self, known: &mut Vec<Stored>, other: &Vec<Stored>, _: usize) -> bool {
        let mut changed = false;
        known.retain_mut(|stored| {
            let same = other.iter().find(|other| *other == stored);
            changed |= same.is_none_or(|same| stored.value.join_origins(&same.value));
            same.is_some()
        });
        changed
    }

    fn unwind(&mut self, known: &mut Vec<Stored>, at: Place, call: &Stmt) {
        self.forget(known, at, call);
        let lost = call.lost_unwinding();
        known.retain(|stored| !lost.iter().any(|register| stored.reads.contains(&register)));
    }
}

fn unchecked(ir: &mut FunctionIr) {
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let reads_memory = |stmt: &Stmt| {
        !statement_loads(stmt).is_empty()
            || stmt
                .machine_memory()
                .is_some_and(|(_, accessed)| accessed.reads)
    };
    if !stmts.any(reads_memory) || !crate::passes::frame::may_store_to_frame(ir) {
        return;
    }
    let cfg = Cfg::of(ir);
    let frame = Frame::of(ir);
    let volatile = VolatileSlots::of(ir);
    let mut slots: FxHashMap<Base, Vec<(Address, u8)>> = FxHashMap::default();
    frame.visit(&ir.code.blocks, |state, _, stmt| {
        let read = stmt
            .machine_memory()
            .filter(|(_, accessed)| accessed.reads)
            .map(|(addr, accessed)| (addr, accessed.bytes));
        for (addr, bytes) in statement_loads(stmt).into_iter().chain(read) {
            if let Some(at) = state.value(addr).in_frame() {
                slots.entry(at.base).or_default().push((at, bytes));
            }
        }
    });
    if slots.is_empty() {
        return;
    }
    let mut stores = Stores {
        frame: frame.cursor(),
        volatile: &volatile,
        convention: ir.declaration.convention,
        sp: vlk_arch::arch::stack_pointer(ir.isa),
    };
    let entries = forward(&mut stores, &ir.code.blocks, &cfg, [(0, Vec::new())]);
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
        for position in 0..ir.code.blocks[block].stmts.len() {
            let at = Place { block, position };
            let stmt = &ir.code.blocks[block].stmts[position];
            let mut forwarded = stmt.clone();
            let from = Known {
                stored: &known,
                state: stores.frame.before(at),
                big_endian,
            };
            for operand in forwarded.operands_mut() {
                from.forward(operand);
            }
            stores.forget(&mut known, at, stmt);
            // A value read from memory that may be volatile moves only into the slot's one
            // reader, which then needs no store, rather than being read again beside it.
            let again = match &forwarded.kind {
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let state = stores.frame.before(at);
                    loads(value).into_iter().any(|(addr, bytes)| {
                        let at = state.value(addr).in_frame();
                        at.is_none_or(|at| volatile.hold(at, bytes))
                    }) && state
                        .value(addr)
                        .in_frame()
                        .is_some_and(|at| readers(at, *width) > 1)
                }
                _ => false,
            };
            if !again {
                stores.remember(&mut known, at, &forwarded);
            }
            stores.frame.step(at, stmt);
            if forwarded != *stmt {
                ir.code.blocks[block].stmts[position] = forwarded;
            }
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

/// How many bytes of a slot of `size` bytes are lower in its value than the `bytes` that
/// lie `within` bytes into it.
pub(super) fn below((size, within): (u8, u8), bytes: u8, big_endian: bool) -> u8 {
    if big_endian {
        size - within - bytes
    } else {
        within
    }
}

/// What a load gives of the `bytes` of `value` that have `below` bytes below them.
pub(super) fn part(value: &Expr, below: u8, bytes: u8, signed: bool) -> Expr {
    if below == 0 {
        return loaded(value, bytes, signed);
    }
    let shift = Expr::number(u64::from(below) * 8);
    let part = Expr::bin(BinOp::Shr, value.clone(), shift);
    extended(low(part, bytes * 8), bytes, signed)
}

fn low(value: Expr, bits: u8) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(mask(u32::from(bits))))
}

struct Known<'a> {
    stored: &'a [Stored],
    state: &'a State,
    big_endian: bool,
}

impl Known<'_> {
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
            Expr::bin(BinOp::Add, base.clone(), Expr::number(origin as u64))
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
        let within = u8::try_from(within).ok()?;
        if within.checked_add(bytes)? > stored.bytes
            || !self.big_endian && !matches!(stored.value, Expr::Const(..))
        {
            return None;
        }
        let below = below((stored.bytes, within), bytes, self.big_endian);
        Some(part(&stored.value, below, bytes, signed))
    }

    /// The value a load reads from several stores that cover its bytes between them.
    /// As for [`Known::part`], a little-endian target needs it for constants only, of which
    /// it takes parts as well.
    fn joined(&self, at: Address, bytes: u8, signed: bool) -> Option<Expr> {
        let mut left = bytes;
        let mut joined: Option<Expr> = None;
        while left > 0 {
            let (stored, within) = self.holding(Address {
                offset: at.offset.checked_add(i64::from(bytes - left))?,
                ..at
            })?;
            let within = u8::try_from(within).ok()?;
            let taken = left.min(stored.bytes - within);
            let whole = self.big_endian && taken == stored.bytes;
            if !whole && !matches!(stored.value, Expr::Const(..)) {
                return None;
            }
            let within = below((stored.bytes, within), taken, self.big_endian);
            let below = below((bytes, bytes - left), taken, self.big_endian);
            left -= taken;
            let mut part = stored.value.clone();
            if within > 0 {
                part = Expr::bin(BinOp::Shr, part, Expr::number(u64::from(within) * 8));
            }
            let part = low(part, taken * 8);
            let placed = if below == 0 {
                part
            } else {
                Expr::bin(BinOp::Shl, part, Expr::number(u64::from(below) * 8))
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
