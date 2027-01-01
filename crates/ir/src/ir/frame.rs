//! Where the values of a function point: which registers and which slots of its
//! frame hold an address in the frame, a register's value on entry, or a
//! number, at each statement.

mod places;

pub use places::{
    Displacements, MayBeVolatile, apart, displacements, frame_address, frame_slot,
    reads_outside_frame, returns_moved,
};

use std::ops::Range;
use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::Isa;
use vlk_types::types::{Convention, EntryAlignment};

use super::cfg::{Cfg, Forward, Place, forward, forward_on_known_ways, leaving, visit};
use super::memory::{CallReach, NARROW_FRAME, call_reach};
use super::registers::by_word::{Numbered, RegisterSet};
use super::visit::{for_each_read, statement_writes};
use super::{BinOp, Block, Call, Expr, FunctionIr, Stmt, StmtKind, semantics};

/// What an address is counted from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Base {
    /// The stack pointer as the function was entered.
    Stack,
    /// The stack pointer as the statement at `at` set it, by an amount not
    /// known: an allocation of variable size, or a rounding finer than the
    /// alignment on entry tells. Where it moved the stack pointer down,
    /// `below` is a distance from its value on entry that it is not above.
    Moved { at: Place, below: Option<i64> },
    /// A register as the function was entered.
    Entry(RegisterIndex),
    /// Nothing: the value is a number.
    Zero,
}

/// `offset` bytes past `base`. Where addresses are 32 bits wide, this tells of
/// the low 32 bits of a value, but for a number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Address {
    pub base: Base,
    pub offset: i64,
}

impl Address {
    pub fn stack(offset: i64) -> Self {
        Self {
            base: Base::Stack,
            offset,
        }
    }

    /// Whether it is counted from the stack pointer.
    pub fn in_frame(self) -> bool {
        matches!(self.base, Base::Stack | Base::Moved { .. })
    }

    /// Whether `bytes` from here and `other_bytes` from `other`, both counted
    /// from the stack pointer, are known to share none.
    pub fn apart(self, bytes: u8, other: Self, other_bytes: u8) -> bool {
        if self.base == other.base {
            return super::memory::apart(
                64,
                (self.offset as u64, bytes),
                (other.offset as u64, other_bytes),
            );
        }
        // Only a bound of a moved stack pointer is known: what is counted from it is apart
        // from what lies above that bound.
        let (above, above_bytes, moved, moved_bytes, below) = match (self.base, other.base) {
            (
                Base::Stack,
                Base::Moved {
                    below: Some(below), ..
                },
            ) => (self, bytes, other, other_bytes, below),
            (
                Base::Moved {
                    below: Some(below), ..
                },
                Base::Stack,
            ) => (other, other_bytes, self, bytes, below),
            _ => return false,
        };
        // Bytes that run past the greatest offset go on at the least.
        above.offset.checked_add(i64::from(above_bytes)).is_some()
            && moved
                .offset
                .checked_add(i64::from(moved_bytes))
                .and_then(|end| end.checked_add(below))
                .is_some_and(|end| end <= above.offset)
    }

    /// Whether `bytes` from here lie below where the stack pointer was on entry.
    pub fn below_entry(self, bytes: u8) -> bool {
        let end = self.offset.checked_add(i64::from(bytes));
        match self.base {
            Base::Stack => end.is_some_and(|end| end <= 0),
            Base::Moved {
                below: Some(below), ..
            } => end
                .and_then(|end| end.checked_add(below))
                .is_some_and(|end| end <= 0),
            _ => false,
        }
    }
}

impl CallReach {
    /// Whether a callee entered with the stack pointer at `sp` leaves `bytes` at `at`, a
    /// place in the caller's frame, alone.
    pub fn leaves(self, sp: Address, at: Address, bytes: u8) -> bool {
        if self == Self::Entry {
            return at.base == Base::Stack && at.offset >= 0;
        }
        // A stack pointer with no bound may be on a stack from elsewhere, which others know.
        if matches!(at.base, Base::Moved { below: None, .. }) {
            return false;
        }
        // How far past the stack pointer at the call it is at least.
        let start = match (at.base, sp.base) {
            (one, other) if one == other => at.offset.checked_sub(sp.offset),
            (
                Base::Stack,
                Base::Moved {
                    below: Some(below), ..
                },
            ) => below
                .checked_add(sp.offset)
                .and_then(|sp| at.offset.checked_sub(sp)),
            _ => None,
        };
        start.is_some_and(|start| {
            start
                .checked_add(i64::from(bytes))
                .is_some_and(|end| self.keeps(start, end) == Some(true))
        })
    }
}

/// Where the debug information declares volatile objects in the frame. Each access to one
/// of their bytes stays as the program makes it.
#[derive(Clone, Debug, Default)]
pub struct VolatileSlots(Vec<Range<i128>>);

impl VolatileSlots {
    pub fn of(ir: &FunctionIr) -> Self {
        let volatile = ir
            .frame
            .debug_locals
            .iter()
            .filter(|local| local.ty.is_volatile());
        Self(
            volatile
                .map(|local| {
                    let start = i128::from(local.slot);
                    start..start + i128::from(local.size)
                })
                .collect(),
        )
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Whether one of the `bytes` at `at` is volatile.
    pub fn hold(&self, at: Address, bytes: u8) -> bool {
        let start = i128::from(at.offset);
        at.base == Base::Stack
            && self
                .0
                .iter()
                .any(|slot| slot.start < start + i128::from(bytes) && start < slot.end)
    }

    /// Whether reading or writing the `bytes` at `at` may be an access the program makes
    /// to a volatile object. One that reaches past the object is none, as a push that
    /// makes room for it or the pop that gives the room back.
    pub fn accessed(&self, at: Address, bytes: u8) -> bool {
        let start = i128::from(at.offset);
        at.base == Base::Stack
            && self
                .0
                .iter()
                .any(|slot| slot.start <= start && start + i128::from(bytes) <= slot.end)
    }
}

/// What is known of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    At(Address),
    /// Not known, and it may hold an address in the frame or be computed from
    /// one.
    MayPoint,
    /// Not known, and no address in the frame.
    Outside,
}

impl Value {
    /// The value's place, when that is known and in the frame.
    pub fn in_frame(self) -> Option<Address> {
        match self {
            Self::At(address) if address.in_frame() => Some(address),
            _ => None,
        }
    }

    /// How far past the stack pointer's value on entry it points, when known.
    pub fn stack(self) -> Option<i64> {
        match self {
            Self::At(Address {
                base: Base::Stack,
                offset,
            }) => Some(offset),
            _ => None,
        }
    }

    pub fn number(self) -> Option<u64> {
        match self {
            Self::At(Address {
                base: Base::Zero,
                offset,
            }) => Some(offset as u64),
            _ => None,
        }
    }

    /// Whether it may point into the frame.
    pub fn may_point(self) -> bool {
        self == Self::MayPoint || self.in_frame().is_some()
    }

    fn of_number(value: u64) -> Self {
        Self::At(Address {
            base: Base::Zero,
            offset: value as i64,
        })
    }

    fn unknown(may_point: bool) -> Self {
        if may_point {
            Self::MayPoint
        } else {
            Self::Outside
        }
    }

    /// Whether less is known of a value that is this or `other` than of this.
    fn weakened_by(self, other: Self) -> bool {
        match self {
            Self::At(_) => self != other,
            Self::Outside => other.may_point(),
            Self::MayPoint => false,
        }
    }

    /// What is known of a value that is one or the other.
    fn or(self, other: Self) -> Self {
        if self == other {
            self
        } else {
            Self::unknown(self.may_point() || other.may_point())
        }
    }
}

/// What a function's frame is followed with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rules {
    pub sp: RegisterIndex,
    pub convention: Convention,
    pub alignment: Option<EntryAlignment>,
    /// Whether addresses are 32 bits wide.
    pub narrow: bool,
}

impl Rules {
    pub fn new(isa: Isa, convention: Convention, alignment: Option<EntryAlignment>) -> Self {
        Self {
            sp: vlk_arch::arch::stack_pointer(isa),
            convention,
            alignment,
            narrow: vlk_arch::arch::pointer_bytes(isa) == 4,
        }
    }

    pub fn of(ir: &FunctionIr) -> Self {
        Self::new(ir.isa, ir.declaration.convention, ir.frame.entry_alignment)
    }

    fn pointer_bytes(self) -> u8 {
        if self.narrow { 4 } else { 8 }
    }

    /// `offset` past `base`, counted as an address of the target is. An
    /// offset out of range names no place in the frame.
    fn at(self, base: Base, offset: Option<i64>) -> Value {
        let in_frame = matches!(base, Base::Stack | Base::Moved { .. });
        let offset = match offset {
            Some(offset) if self.narrow && base != Base::Zero => i64::from(offset as i32),
            Some(offset) => offset,
            None => return Value::unknown(in_frame),
        };
        if self.narrow && in_frame && offset.unsigned_abs() >= NARROW_FRAME.unsigned_abs() {
            return Value::MayPoint;
        }
        Value::At(Address { base, offset })
    }

    /// `address & mask`, or `address | mask`, where that is known: the low bits
    /// of the stack pointer on entry are, as far as its alignment tells.
    pub fn with_bits(self, op: BinOp, address: Address, mask: u64) -> Option<Value> {
        let low = mask;
        // The mask that keeps a 32-bit address to its width.
        if self.narrow && op == BinOp::And && mask as u32 == u32::MAX {
            return Some(Value::At(address));
        }
        let mask = if self.narrow && op == BinOp::And {
            mask | !0xffff_ffff
        } else {
            mask
        };
        let (Base::Stack, Some(EntryAlignment { residue, modulus })) =
            (address.base, self.alignment)
        else {
            return None;
        };
        let bits = residue.wrapping_add(address.offset as u64) & modulus.wrapping_sub(1);
        let changed = match op {
            BinOp::And if low < modulus => return Some(Value::of_number(bits & low)),
            BinOp::And if !mask < modulus => bits & mask,
            BinOp::Or if mask < modulus => bits | mask,
            _ => return None,
        };
        let by = changed.wrapping_sub(bits) as i64;
        Some(self.at(address.base, address.offset.checked_add(by)))
    }
}

/// A word of the frame, by what was stored there whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Slot {
    bytes: u8,
    value: Value,
}

/// The fewest registers a part of [`Values`] holds.
const PART: usize = 16;

/// What each register that is followed holds, by its position among them. The blocks of a
/// function that set none of the registers of a part share it. A block then takes as long as
/// there are parts, and as a part is, so that both grow with the root of the registers.
#[derive(Debug, PartialEq)]
struct Values {
    size: usize,
    parts: Vec<Arc<[Value]>>,
}

impl Clone for Values {
    fn clone(&self) -> Self {
        Self {
            size: self.size,
            parts: self.parts.clone(),
        }
    }

    /// Counts no owners of the parts both share, which are most from one block to the next.
    fn clone_from(&mut self, other: &Self) {
        self.size = other.size;
        if self.parts.len() != other.parts.len() {
            self.parts.clone_from(&other.parts);
            return;
        }
        for (part, other) in self.parts.iter_mut().zip(&other.parts) {
            if !Arc::ptr_eq(part, other) {
                *part = Arc::clone(other);
            }
        }
    }
}

impl Values {
    fn outside(count: usize) -> Self {
        let size = count.isqrt().max(PART);
        let part = vec![Value::Outside; size].into();
        Self {
            size,
            parts: vec![part; count.div_ceil(size)],
        }
    }

    fn get(&self, at: usize) -> Value {
        self.parts[at / self.size][at % self.size]
    }

    fn set(&mut self, at: usize, value: Value) {
        if self.get(at) != value {
            Arc::make_mut(&mut self.parts[at / self.size])[at % self.size] = value;
        }
    }

    /// Keeps what both know, and tells whether that is less than was known.
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (part, other) in self.parts.iter_mut().zip(&other.parts) {
            if Arc::ptr_eq(part, other) {
                continue;
            }
            let mut pairs = part.iter().zip(other.iter());
            let Some(differing) = pairs.position(|(known, other)| known != other) else {
                // Shared, the next join compares nothing.
                *part = Arc::clone(other);
                continue;
            };
            let mut pairs = part.iter().zip(other.iter()).skip(differing);
            let Some(first) = pairs.position(|(known, other)| known.weakened_by(*other)) else {
                continue;
            };
            let first = differing + first;
            changed = true;
            let mut pairs = part.iter().zip(other.iter());
            if !pairs.any(|(known, other)| other.weakened_by(*known)) {
                *part = Arc::clone(other);
                continue;
            }
            let part = Arc::make_mut(part);
            for (known, other) in part.iter_mut().zip(other.iter()).skip(first) {
                *known = known.or(*other);
            }
        }
        changed
    }
}

/// Whether storing `value` at `addr` may hand an address in the frame to other code.
fn stores_outside(addr: Value, value: Value) -> bool {
    addr.in_frame().is_none() && value.may_point()
}

/// What is known at a point of a function.
#[derive(Debug, PartialEq)]
pub struct State {
    rules: Rules,
    /// The registers that are followed: those that are read.
    followed: Arc<Numbered>,
    /// What each of them holds.
    values: Values,
    /// In the order of the addresses.
    #[expect(
        clippy::rc_buffer,
        reason = "A state of its own changes them in place; the blocks they stay the same in share them."
    )]
    slots: Arc<Vec<(Address, Slot)>>,
    /// Whether memory may hold an address in the frame besides the slots known
    /// to.
    stored: bool,
    /// Whether code outside the function may hold one.
    escaped: bool,
}

impl Clone for State {
    fn clone(&self) -> Self {
        Self {
            rules: self.rules,
            followed: Arc::clone(&self.followed),
            values: self.values.clone(),
            slots: Arc::clone(&self.slots),
            stored: self.stored,
            escaped: self.escaped,
        }
    }

    fn clone_from(&mut self, other: &Self) {
        let Self {
            rules,
            followed,
            values,
            slots,
            stored,
            escaped,
        } = other;
        self.rules = *rules;
        if !Arc::ptr_eq(&self.followed, followed) {
            self.followed = Arc::clone(followed);
        }
        self.values.clone_from(values);
        if !Arc::ptr_eq(&self.slots, slots) {
            self.slots = Arc::clone(slots);
        }
        self.stored = *stored;
        self.escaped = *escaped;
    }
}

impl State {
    /// What is known on entry of a function that reads `registers`: where the stack pointer
    /// is.
    pub fn on_entry(rules: Rules, registers: impl IntoIterator<Item = RegisterIndex>) -> Self {
        let mut followed = RegisterSet::default();
        for register in registers.into_iter().chain([rules.sp]) {
            followed.insert(register);
        }
        Self::following(rules, followed)
    }

    /// [`Self::on_entry`] of a function that reads `registers`, the stack pointer among them.
    fn following(rules: Rules, registers: RegisterSet) -> Self {
        let followed = Numbered::from(registers);
        let mut state = Self {
            rules,
            values: Values::outside(followed.count()),
            followed: Arc::new(followed),
            slots: Arc::default(),
            stored: false,
            escaped: false,
        };
        state.place_stack_pointer(0);
        state
    }

    /// Whether `register` is one of those that are followed.
    pub fn follows(&self, register: RegisterIndex) -> bool {
        self.followed.position(register).is_some()
    }

    /// What is known of `register`, one of those that are followed: a walk that asks about
    /// one no statement reads names it to [`Frame::following`].
    pub fn register(&self, register: RegisterIndex) -> Value {
        let at = self.followed.position(register);
        debug_assert!(at.is_some(), "register {register} is not followed");
        at.map_or(Value::Outside, |at| self.values.get(at))
    }

    /// Where the stack pointer is, when known.
    pub fn stack_pointer(&self) -> Option<Address> {
        self.register(self.rules.sp).in_frame()
    }

    /// Takes the stack pointer to be `offset` past its value on entry.
    pub fn place_stack_pointer(&mut self, offset: i64) {
        self.set(self.rules.sp, Value::At(Address::stack(offset)));
    }

    /// How far the stack pointer is from its value on entry, when known.
    pub fn displacement(&self) -> Option<i64> {
        self.register(self.rules.sp).stack()
    }

    /// Whether code outside the function may hold an address in its frame.
    pub fn escaped(&self) -> bool {
        self.escaped
    }

    /// Whether code outside the function may hold one once `stmt` has run.
    pub fn escaped_after(&self, stmt: &Stmt) -> bool {
        if self.escaped {
            return true;
        }
        match &stmt.kind {
            StmtKind::Store { addr, value, .. } => {
                return stores_outside(self.value(addr), self.value(value));
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => {}
            _ => return false,
        }
        // A callee reads the registers its convention names besides the arguments.
        // An address that is only read or written through stays here.
        let through = usize::from(stmt.plain_machine_memory().is_some());
        let handed = stmt
            .operands()
            .into_iter()
            .skip(through)
            .any(|operand| self.value(operand).may_point())
            || stmt
                .unnamed_call_reads()
                .chain(
                    stmt.preserved_output_sources()
                        .map(|(_, register)| register),
                )
                .any(|register| register != self.rules.sp && self.register(register).may_point());
        // Code outside the function sees the frame from when any address in it has left:
        // from there it reaches every slot, and what addresses those hold. An address that
        // only slots hold has not, unless the call may read what lies on the stack.
        handed
            || matches!(&stmt.kind, StmtKind::Unsupported { .. })
            || self.stored && stmt.may_read_passed_stack()
    }

    /// How far past the stack pointer's value on entry `expr` points, when it
    /// is known to.
    pub fn stack(&self, expr: &Expr) -> Option<i64> {
        self.value(expr).stack()
    }

    /// The place `by` bytes past `address`, where that is in the frame.
    pub fn moved(&self, address: Address, by: i64) -> Option<Address> {
        self.rules
            .at(address.base, address.offset.checked_add(by))
            .in_frame()
    }

    /// What `bytes` at `address` hold, where that was stored whole.
    pub fn slot(&self, address: Address, bytes: u8) -> Option<Value> {
        let at = self
            .slots
            .binary_search_by_key(&address, |(address, _)| *address)
            .ok()?;
        let (_, slot) = self.slots[at];
        (slot.bytes == bytes).then_some(slot.value)
    }

    pub fn value(&self, expr: &Expr) -> Value {
        match expr {
            Expr::Reg { index, width } => self.narrowed(self.register(*index), *width),
            Expr::Const(value, _) => Value::of_number(*value),
            Expr::Load { .. } if self.slots.is_empty() => Value::unknown(self.stored),
            Expr::Load {
                addr,
                width,
                signed,
                ..
            } => {
                let held = self
                    .value(addr)
                    .in_frame()
                    .and_then(|address| self.slot(address, *width))
                    .unwrap_or(Value::unknown(self.stored));
                match held.number() {
                    Some(value) if *signed => {
                        Value::of_number(semantics::sign_extend(value, u32::from(*width) * 8) as u64)
                    }
                    _ => held,
                }
            }
            Expr::SignExtend { value, width } => {
                let held = self.value(value);
                match held.number() {
                    Some(value) => {
                        Value::of_number(semantics::sign_extend(value, u32::from(*width) * 8) as u64)
                    }
                    None if *width == self.rules.pointer_bytes() => held,
                    None => Value::unknown(held.may_point()),
                }
            }
            Expr::Select(select) => self.value(&select.then).or(self.value(&select.els)),
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
                ..
            } => {
                let (left, right) = (self.value(lhs), self.value(rhs));
                self.binary(*op, left, right, u32::from(*width))
                    .unwrap_or(Value::unknown(left.may_point() || right.may_point()))
            }
            Expr::Apply { op, args } => {
                let mut numbers = Some(Vec::new());
                let mut may_point = false;
                for arg in args {
                    let held = self.value(arg);
                    may_point |= held.may_point();
                    match (held.number(), &mut numbers) {
                        (Some(number), Some(numbers)) => numbers.push(number),
                        _ => numbers = None,
                    }
                }
                numbers
                    .and_then(|numbers| semantics::fold(*op, &numbers))
                    .map_or(Value::unknown(may_point), Value::of_number)
            }
        }
    }

    fn binary(&self, op: BinOp, left: Value, right: Value, bits: u32) -> Option<Value> {
        match (left, right, op) {
            (left, right, _) if let (Some(a), Some(b)) = (left.number(), right.number()) => {
                semantics::scalar(op, a, b, bits).map(Value::of_number)
            }
            (Value::At(address), number, _) | (number, Value::At(address), BinOp::Add)
                if let Some(number) = number.number() =>
            {
                let by = number as i64;
                match op {
                    BinOp::Add => Some(self.rules.at(address.base, address.offset.checked_add(by))),
                    BinOp::Sub => Some(self.rules.at(address.base, address.offset.checked_sub(by))),
                    BinOp::And | BinOp::Or => self.rules.with_bits(op, address, number),
                    _ => None,
                }
            }
            (Value::At(one), Value::At(other), BinOp::Sub)
                if one.base == other.base && !self.rules.narrow =>
            {
                one.offset
                    .checked_sub(other.offset)
                    .map(|by| Value::of_number(by as u64))
            }
            _ => None,
        }
    }

    /// `value` as `width` bits of a register read it.
    fn narrowed(&self, value: Value, width: u8) -> Value {
        if width >= 64 {
            return value;
        }
        match value.number() {
            Some(number) => Value::of_number(number & semantics::mask(u32::from(width))),
            None if width >= self.rules.pointer_bytes() * 8 => value,
            None => Value::unknown(value.may_point()),
        }
    }

    fn set(&mut self, register: RegisterIndex, value: Value) {
        if let Some(at) = self.followed.position(register) {
            self.values.set(at, value);
        }
    }

    /// Goes from before `stmt`, the statement at `at`, to after it.
    pub fn step(&mut self, at: Place, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Assign { dest, value, .. } => {
                let Some(followed) = self.followed.position(dest.index) else {
                    return;
                };
                let known = self.value(value);
                let whole = dest.width == 64 || self.rules.narrow && dest.width == 32;
                let known = if whole {
                    known
                } else {
                    Value::unknown(known.may_point())
                };
                if dest.index == self.rules.sp {
                    self.move_stack_pointer(at, known, value);
                } else {
                    self.values.set(followed, known);
                }
            }
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let (addr, value) = (self.value(addr), self.value(value));
                self.store(addr, *width, value);
                self.escaped |= stores_outside(addr, value);
            }
            StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => {
                self.leave(stmt);
                let mut kept = Vec::new();
                if let StmtKind::Call(call) = &stmt.kind {
                    for (output, source) in call.preserved_output_sources() {
                        let dest = call.outputs[output].dest;
                        if dest.width == 64 {
                            kept.push((dest.index, self.register(source)));
                        }
                    }
                }
                let written = statement_writes(stmt);
                let read = self.stored && stmt.plain_machine_memory().is_some();
                let unknown = Value::unknown(self.escaped || read);
                let values = &mut self.values;
                (self.followed).for_each_among(written.machine, |at| values.set(at, unknown));
                for register in written.others() {
                    self.set(register, unknown);
                }
                if written.contains(&self.rules.sp) {
                    self.move_stack_pointer(at, Value::Outside, &Expr::number(0));
                }
                for (register, value) in kept {
                    self.set(register, value);
                }
            }
            _ => {}
        }
    }

    fn move_stack_pointer(&mut self, at: Place, known: Value, value: &Expr) {
        let sp = self.rules.sp;
        if known.in_frame().is_some() {
            self.set(sp, known);
            return;
        }
        // Setting it lower by an unknown amount allocates.
        let below = match value {
            Expr::Bin {
                op: BinOp::Sub | BinOp::And,
                lhs,
                ..
            } => match self.value(lhs).in_frame() {
                Some(Address {
                    base: Base::Stack,
                    offset,
                }) => Some(offset),
                Some(Address {
                    base:
                        Base::Moved {
                            below: Some(below), ..
                        },
                    offset,
                }) => below.checked_add(offset),
                _ => None,
            },
            _ => None,
        };
        // An address counted from where this statement set it before, in a loop,
        // is counted from elsewhere now.
        let stale = |value: &Value| matches!(value, Value::At(Address { base: Base::Moved { at: other, .. }, .. }) if *other == at);
        for at in 0..self.followed.count() {
            if stale(&self.values.get(at)) {
                self.values.set(at, Value::MayPoint);
            }
        }
        self.keep_slots(|(address, slot)| !stale(&Value::At(*address)) && !stale(&slot.value));
        self.set(
            sp,
            Value::At(Address {
                base: Base::Moved { at, below },
                offset: 0,
            }),
        );
    }

    fn store(&mut self, addr: Value, bytes: u8, value: Value) {
        self.stored |= value.may_point();
        let Some(address) = addr.in_frame() else {
            // The caller's part of the stack may be written through any pointer,
            // the function's own only through one into it.
            let reaches = addr == Value::MayPoint || self.escaped;
            let link = self.link();
            self.keep_slots(|(slot, held)| {
                !reaches && slot.below_entry(held.bytes) || Some(*slot) == link
            });
            return;
        };
        self.keep_slots(|(slot, held)| slot.apart(held.bytes, address, bytes));
        let value = match value.number() {
            Some(number) => Value::of_number(number & semantics::mask(u32::from(bytes) * 8)),
            None if bytes == self.rules.pointer_bytes() => value,
            None => return,
        };
        if matches!(value, Value::At(_)) {
            // What the slot held before is gone, as it shared bytes with the store.
            let at = self.slots.partition_point(|(slot, _)| *slot < address);
            Arc::make_mut(&mut self.slots).insert(at, (address, Slot { bytes, value }));
        }
    }

    /// Forgets the slots that `keep` does not name, and tells whether there were any.
    fn keep_slots(&mut self, keep: impl Fn(&(Address, Slot)) -> bool) -> bool {
        let all = self.slots.iter().all(&keep);
        if !all {
            match Arc::get_mut(&mut self.slots) {
                Some(slots) => slots.retain(keep),
                None => self.slots = Arc::new(self.slots.iter().copied().filter(keep).collect()),
            }
        }
        !all
    }

    /// Where the frame links to the caller's under the PowerPC ABIs: no code but the
    /// function's own writes there.
    fn link(&self) -> Option<Address> {
        matches!(
            self.rules.convention,
            Convention::PowerPc | Convention::Elfv2
        )
        .then(|| self.stack_pointer())?
    }

    /// Applies what code this function does not show may do to its frame while
    /// `stmt`, a call or a machine instruction, runs.
    fn leave(&mut self, stmt: &Stmt) {
        self.escaped = self.escaped_after(stmt);
        if self.escaped {
            self.stored = true;
            let link = self.link();
            self.keep_slots(|(slot, _)| Some(*slot) == link);
            return;
        }
        if self.slots.is_empty() {
            return;
        }
        if let Some((addr, accessed)) = stmt.plain_machine_memory()
            && accessed.writes
        {
            let addr = self.value(addr);
            let reaches = addr == Value::MayPoint;
            self.keep_slots(|(slot, held)| match addr.in_frame() {
                Some(at) => slot.apart(held.bytes, at, accessed.bytes),
                None => !reaches && slot.below_entry(held.bytes),
            });
            return;
        }
        let StmtKind::Call(_) = &stmt.kind else {
            return;
        };
        let sp = self.stack_pointer();
        let reach = sp.and_then(|sp| {
            call_reach(stmt, self.rules.convention, |addr| {
                let addr = self.value(addr).in_frame()?;
                (addr.base == sp.base).then(|| addr.offset.checked_sub(sp.offset))?
            })
        });
        self.keep_slots(|(slot, held)| {
            slot.below_entry(held.bytes)
                && sp
                    .zip(reach)
                    .is_some_and(|(sp, reach)| reach.leaves(sp, *slot, held.bytes))
        });
    }

    /// Goes from before `call` to the entry of a landing pad it unwinds into:
    /// the stack pointer is where it was, less the arguments pushed for the
    /// call, and the registers the convention keeps are restored.
    fn unwind(&mut self, at: Place, stmt: &Stmt) {
        let Some(Call {
            pushed_args,
            convention,
            ..
        }) = stmt.call()
        else {
            self.step(at, stmt);
            return;
        };
        self.leave(stmt);
        let unknown = Value::unknown(self.escaped);
        let sp = self.register(self.rules.sp);
        let values = &mut self.values;
        (self.followed).for_each_among(convention.clobbered(), |at| values.set(at, unknown));
        self.set(self.rules.sp, sp);
        if let Some(sp) = sp.in_frame() {
            let offset = sp.offset.checked_add_unsigned(*pushed_args);
            self.set(self.rules.sp, self.rules.at(sp.base, offset));
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.values.join(&other.values);
        if self.slots != other.slots {
            changed |= self
                .keep_slots(|(address, slot)| other.slot(*address, slot.bytes) == Some(slot.value));
            if self.slots.len() == other.slots.len() {
                self.slots = Arc::clone(&other.slots);
            }
        }
        changed |= other.stored && !self.stored || other.escaped && !self.escaped;
        self.stored |= other.stored;
        self.escaped |= other.escaped;
        changed
    }
}

#[derive(Default)]
struct Follow {
    /// Where the stack pointer is as each block is entered on the ways known to
    /// exist, for a function with a switch that has cases its table does not show.
    heights: Vec<Option<i64>>,
}

impl Forward for Follow {
    type State = State;

    fn step(&mut self, state: &mut State, at: Place, stmt: &Stmt) {
        state.step(at, stmt);
    }

    fn join(&self, known: &mut State, other: &State, _: usize) -> bool {
        known.join(other)
    }

    fn unwind(&mut self, state: &mut State, at: Place, stmt: &Stmt) {
        state.unwind(at, stmt);
    }

    /// Code runs with the stack pointer in one place, whichever way leads there:
    /// no case enters between a push and its pop.
    fn may_enter(&self, state: &State, block: usize) -> bool {
        match (self.heights.get(block), state.displacement()) {
            (Some(Some(height)), Some(moved)) => *height == moved,
            _ => true,
        }
    }
}

/// The registers the statements of `blocks` read, and those that some block reads before it
/// assigns them, and so maybe as the function was entered with them.
fn registers_read(blocks: &[Block]) -> (RegisterSet, RegisterSet) {
    let mut read = RegisterSet::default();
    let mut entered = RegisterSet::default();
    let mut assigned = RegisterSet::default();
    for block in blocks {
        assigned.clear();
        for stmt in &block.stmts {
            for_each_read(stmt, |register| {
                read.insert(register);
                if !assigned.contains(register) {
                    entered.insert(register);
                }
            });
            if let StmtKind::Assign { dest, .. } = &stmt.kind {
                assigned.insert(dest.index);
            }
        }
    }
    (read, entered)
}

/// What is known as each block of a function is entered: of the registers a statement reads,
/// and that one holds what it did as the function was entered where a statement reads it.
#[derive(PartialEq)]
pub struct Frame {
    entries: Vec<Option<State>>,
    start: State,
}

impl Frame {
    pub fn of(ir: &FunctionIr) -> Arc<Self> {
        super::blocks::frame(ir)
    }

    pub fn new(blocks: &[Block], cfg: &Cfg, rules: Rules) -> Self {
        Self::following(blocks, cfg, rules, [])
    }

    /// [`Self::new`] that knows of the registers in `also` too, which no statement needs
    /// to read.
    pub fn following(
        blocks: &[Block],
        cfg: &Cfg,
        rules: Rules,
        also: impl IntoIterator<Item = RegisterIndex>,
    ) -> Self {
        let (mut read, unassigned) = registers_read(blocks);
        for register in also.into_iter().chain([rules.sp]) {
            read.insert(register);
        }
        let start = State::following(rules, read);
        let mut entered = start.clone();
        for register in unassigned.iter().filter(|register| *register != rules.sp) {
            let base = Base::Entry(register);
            entered.set(register, Value::At(Address { base, offset: 0 }));
        }
        let entered = (!blocks.is_empty()).then_some((0, entered));
        let mut follow = Follow::default();
        if blocks.iter().any(super::cfg::has_unknown_cases) {
            follow.heights = forward_on_known_ways(&mut follow, blocks, cfg, entered.clone())
                .into_iter()
                .map(|state| state?.displacement())
                .collect();
        }
        Self {
            entries: forward(&mut follow, blocks, cfg, entered),
            start,
        }
    }

    /// What is known as `block` is entered, none when no path from the
    /// function's entry leads there.
    pub fn entry(&self, block: usize) -> Option<&State> {
        self.entries[block].as_ref()
    }

    /// What is known where the stack pointer alone is, at its value on entry.
    pub fn start(&self) -> &State {
        &self.start
    }

    /// Follows another walk over the blocks.
    pub fn cursor(&self) -> Cursor<'_> {
        Cursor {
            frame: self,
            state: None,
        }
    }

    /// Gives `see` each statement a path from the entry leads to and what is
    /// known before it.
    pub fn visit(&self, blocks: &[Block], see: impl FnMut(&State, Place, &Stmt)) {
        visit(&mut Follow::default(), blocks, &self.entries, see);
    }

    /// Lets `edit` change the operands of each statement a path from the entry
    /// leads to, with what is known before it.
    pub fn edit(&self, blocks: &mut [Block], mut edit: impl FnMut(&State, &mut Stmt)) {
        for (block, (code, entry)) in blocks.iter_mut().zip(&self.entries).enumerate() {
            let Some(mut state) = entry.clone() else {
                continue;
            };
            for (position, stmt) in code.stmts.iter_mut().enumerate() {
                edit(&state, stmt);
                state.step(Place { block, position }, stmt);
            }
        }
    }

    /// How far the stack pointer is from its value on entry at the end of each
    /// block, where known.
    pub fn heights(&self, blocks: &[Block]) -> Vec<Option<i64>> {
        leaving(&mut Follow::default(), blocks, self.entries.clone())
            .into_iter()
            .map(|state| state?.displacement())
            .collect()
    }
}

/// What is known of the frame where a walk is that takes each block from its start and is
/// entered only where a path from the function's entry leads.
pub struct Cursor<'a> {
    frame: &'a Frame,
    /// What is known before the statement at the place.
    state: Option<(Place, State)>,
}

impl Cursor<'_> {
    /// What is known before the statement at `at`.
    pub fn before(&mut self, at: Place) -> &State {
        self.at(at)
    }

    /// Goes past `stmt`, the statement at `at`.
    pub fn step(&mut self, at: Place, stmt: &Stmt) {
        self.at(at).step(at, stmt);
        if let Some((place, _)) = &mut self.state {
            place.position += 1;
        }
    }

    fn at(&mut self, at: Place) -> &mut State {
        if at.position == 0 && self.state.as_ref().is_none_or(|(place, _)| *place != at) {
            self.state = self.frame.entry(at.block).map(|state| (at, state.clone()));
        }
        let (_, state) = self
            .state
            .as_mut()
            .expect("a block that is entered has a frame");
        state
    }
}

#[cfg(test)]
mod tests;
