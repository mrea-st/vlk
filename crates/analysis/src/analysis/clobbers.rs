//! A register stored on entry and loaded back before every return keeps its value
//! for the caller.
//!
//! This follows addresses itself because it tells how far one only partly known may
//! reach, where the frame analysis forgets every slot at a store through it.

use std::cell::LazyCell;
use std::collections::BTreeSet;

use rustc_hash::FxHashMap;
use vlk_arch::arch::RegisterIndex;

use super::go_entry::{GOROUTINE, goroutine_slot};
use super::sorted::Sorted;
use vlk_ir::ir::frame::{Address, Rules};
use vlk_ir::ir::visit::{for_each_read, for_each_write, statement_writes_register};
use vlk_ir::ir::{
    BinOp, Block, Call, Expr, MachineAccess, MachineInstruction, RegRef, Select, Stmt, StmtKind,
};
use vlk_types::types::{Convention, Registers};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Value {
    Entry(RegisterIndex),
    Frame(i64),
    /// Bits still computed from a frame address, possibly pointing anywhere in it.
    Derived(u64),
    /// A frame address with low bits its alignment leaves clear set or added to: a
    /// tagged pointer, at most the second number past the address and within the
    /// aligned block the address starts.
    Tagged(i64, u64),
    /// A value not computed from a frame address with no bits set outside the mask.
    Bits(u64),
    /// The stack pointer after an amount not known was taken from it, as
    /// for a block of a size computed as the function runs: at or below
    /// this offset from the stack pointer on entry.
    Beneath(i64),
    Constant(u64),
    /// A 64-bit value by its low and high halves. Code for a 32-bit
    /// machine saves and restores a 64-bit float register as two words.
    Halves(Half, Half),
    /// A 32-bit value: the high half of what the register held on entry.
    High(RegisterIndex),
    Other,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Half {
    Zero,
    Of(RegisterIndex),
    Other,
}

/// How many machine registers keep a bound of an address where paths meet.
const MACHINE_REGISTER_COUNT: RegisterIndex = vlk_arch::arch::aarch64::V0 + 64;

#[derive(Debug, Clone, PartialEq, Eq)]
struct State {
    rules: Rules,
    /// How many of the first machine registers hold 32-bit values; none
    /// where registers are 64 bits wide.
    narrow: RegisterIndex,
    /// The machine registers that hold nothing known.
    unknown: Registers,
    /// What the other registers hold: a machine register not listed holds
    /// what it did on entry, one of the lifter's own nothing known.
    registers: Sorted<RegisterIndex, Value>,
    /// What each saved frame slot holds, by its offset from the stack
    /// pointer on entry; a slot not listed holds nothing known.
    slots: Sorted<i64, (u8, Value)>,
    /// The frame offsets an address the walk no longer follows may point
    /// at: one stored, passed on, offset by an unknown index, or held
    /// differently on the ways into a join.
    exposed: BTreeSet<i64>,
    /// The highest offset an address no longer followed may point at
    /// or below, when one is only known to lie at or below some offset.
    exposed_below: Option<i64>,
    /// What the thread's slot of the running goroutine holds, in Go code on x86-64.
    goroutine: Option<Value>,
    lost: bool,
}

impl State {
    fn forget_above_entry(&mut self) {
        self.slots.retain(|slot, (width, _)| {
            slot.checked_add(i64::from(width))
                .is_some_and(|end| end <= 0)
        });
    }

    fn entry(rules: Rules, narrow: RegisterIndex) -> Self {
        State {
            rules,
            narrow,
            unknown: Registers::default(),
            registers: Sorted::default(),
            slots: Sorted::default(),
            exposed: BTreeSet::new(),
            exposed_below: None,
            goroutine: matches!(rules.convention, Convention::GoAmd64 | Convention::GoAbi0)
                .then_some(Value::Entry(GOROUTINE)),
            lost: false,
        }
    }

    /// What the stack pointer on entry is a multiple of.
    fn alignment(&self) -> u64 {
        self.rules.alignment.map_or(1, |alignment| {
            1 << (alignment.residue | alignment.modulus).trailing_zeros()
        })
    }

    /// What a register that is not listed holds, where it is not among the unknown.
    fn unlisted(&self, index: RegisterIndex) -> Value {
        if index >= Registers::LIMIT {
            Value::Other
        } else if index == self.rules.sp {
            Value::Frame(0)
        } else {
            Value::Entry(index)
        }
    }

    fn register(&self, index: RegisterIndex) -> Value {
        if self.unknown.contains(index) {
            return Value::Other;
        }
        let listed = self.registers.get(index);
        listed.unwrap_or_else(|| self.unlisted(index))
    }

    fn set(&mut self, index: RegisterIndex, value: Value) {
        if value == Value::Other {
            self.unknown.insert(index);
        } else {
            self.unknown.remove(index);
        }
        if value == Value::Other || value == self.unlisted(index) {
            self.registers.remove(index);
        } else {
            self.registers.insert(index, value);
        }
    }

    /// The machine registers that do not hold what they did on entry.
    fn changed(&self) -> impl Iterator<Item = RegisterIndex> {
        let listed = self.registers.iter().map(|(index, _)| index);
        let machine = listed.take_while(|index| *index < Registers::LIMIT);
        self.unknown.iter().chain(machine)
    }

    /// The amount `constant` moves an address by, which wraps at 32 bits
    /// where registers are that wide.
    fn signed(&self, constant: u64) -> i64 {
        if self.narrow != 0 {
            i64::from(constant as u32 as i32)
        } else {
            constant as i64
        }
    }

    fn value(&self, expr: &Expr) -> Value {
        self.class(expr).0
    }

    fn involves_frame(&self, expr: &Expr) -> bool {
        let (value, indexed) = self.class(expr);
        indexed
            || matches!(
                value,
                Value::Frame(_) | Value::Beneath(_) | Value::Derived(_) | Value::Tagged(..)
            )
    }

    /// The frame offsets a tagged address may point at.
    fn tag_range(at: i64, span: u64) -> impl Iterator<Item = i64> {
        (0..=span).map(move |past| at + past as i64)
    }

    /// A tagged address `span` past at most, when that stays within the aligned
    /// block `at` starts.
    fn tagged(&self, at: i64, span: u64) -> Option<Value> {
        let aligned = self.alignment().min(1 << at.trailing_zeros().min(63));
        (span < aligned).then_some(Value::Tagged(at, span))
    }

    /// The flag says whether `expr` is a frame address plus an unknown index: an object
    /// of the frame, which no write through it leaves.
    fn class(&self, expr: &Expr) -> (Value, bool) {
        match expr {
            Expr::Const(value, _) => return (Value::Constant(*value), false),
            Expr::Bin {
                op: op @ (BinOp::And | BinOp::Or | BinOp::Xor),
                lhs,
                rhs,
                ..
            } => {
                let left = self.class(lhs);
                let right = self.class(rhs);
                if let (Value::Constant(a), Value::Constant(b)) = (left.0, right.0) {
                    let value = match op {
                        BinOp::And => a & b,
                        BinOp::Or => a | b,
                        _ => a ^ b,
                    };
                    return (Value::Constant(value), false);
                }
                if *op == BinOp::And
                    && (right.0 == Value::Constant(0xffff_ffff))
                    && match left.0 {
                        Value::Frame(_) | Value::Beneath(_) => self.narrow != 0,
                        Value::Entry(register) => register < self.narrow,
                        _ => false,
                    }
                {
                    return left;
                }
                if self.narrow != 0 {
                    let wide = |register: RegisterIndex| register >= self.narrow;
                    let halves = |value: Value| match value {
                        Value::Entry(register) if wide(register) => {
                            Some((Half::Of(register), Half::Of(register)))
                        }
                        Value::Halves(low, high) => Some((low, high)),
                        Value::Other => Some((Half::Other, Half::Other)),
                        Value::Constant(value) => {
                            let half = |bits: u64| {
                                if bits == 0 { Half::Zero } else { Half::Other }
                            };
                            Some((half(value & 0xffff_ffff), half(value >> 32)))
                        }
                        _ => None,
                    };
                    let whole = |low: Half, high: Half| match (low, high) {
                        (Half::Of(low), Half::Of(high)) if low == high => Value::Entry(low),
                        (Half::Other, Half::Other) => Value::Other,
                        _ => Value::Halves(low, high),
                    };
                    match (op, left, right.0) {
                        (BinOp::And, (Value::High(_), _), Value::Constant(0xffff_ffff)) => {
                            return left;
                        }
                        (BinOp::And, (value, false), Value::Constant(0xffff_ffff)) => {
                            if let Some((low @ Half::Of(_), _)) = halves(value) {
                                return (Value::Halves(low, Half::Zero), false);
                            }
                        }
                        (BinOp::And, (value, false), Value::Constant(0xffff_ffff_0000_0000)) => {
                            if let Some((_, high)) = halves(value) {
                                return (Value::Halves(Half::Zero, high), false);
                            }
                        }
                        (BinOp::Or, (a, false), b) => {
                            if let (Some((low, Half::Zero)), Some((Half::Zero, high)))
                            | (Some((Half::Zero, high)), Some((low, Half::Zero))) =
                                (halves(a), halves(b))
                            {
                                return (whole(low, high), false);
                            }
                        }
                        _ => {}
                    }
                }
                // An address keeps clear the bits its alignment does, which a tag
                // may then set.
                if *op == BinOp::Or {
                    let tag = |value: (Value, bool)| match value {
                        (Value::Constant(bits) | Value::Bits(bits), false) => Some(bits),
                        _ => None,
                    };
                    let tagged = match (left, right) {
                        ((Value::Frame(at), false), other) | (other, (Value::Frame(at), false)) => {
                            tag(other).map(|bits| (at, bits))
                        }
                        _ => None,
                    };
                    // Bits within the mask make a number at most the mask.
                    if let Some(value) = tagged.and_then(|(at, bits)| self.tagged(at, bits)) {
                        return (value, false);
                    }
                }
                if *op == BinOp::And && self.narrow == 0 {
                    let known = |value: (Value, bool)| match value {
                        (Value::Bits(bits), false) => Some(bits),
                        (Value::Other | Value::Entry(_), false) => Some(u64::MAX),
                        _ => None,
                    };
                    if let ((Value::Constant(mask), false), other)
                    | (other, (Value::Constant(mask), false)) = (left, right)
                        && let Some(bits) = known(other)
                    {
                        return (Value::Bits(bits & mask), false);
                    }
                }
                if let (Value::Frame(at), Value::Constant(mask))
                | (Value::Constant(mask), Value::Frame(at)) = (left.0, right.0)
                    && let Some(value) = self.rules.with_bits(*op, Address::stack(at), mask)
                    && let Some(offset) = value.stack()
                {
                    return (Value::Frame(offset), false);
                }
                // Aligning an address moves it down, to a multiple of what
                // both the mask and the stack pointer on entry are.
                if *op == BinOp::And
                    && let (Value::Beneath(top), Value::Constant(mask))
                    | (Value::Constant(mask), Value::Beneath(top)) = (left.0, right.0)
                    && self.signed(mask) < 0
                {
                    let step = 1i64 << mask.trailing_zeros().min(self.alignment().trailing_zeros());
                    return (Value::Beneath(top.div_euclid(step) * step), false);
                }
                let bits = |value| match value {
                    (_, true) | (Value::Frame(_) | Value::Beneath(_) | Value::Tagged(..), _) => {
                        u64::MAX
                    }
                    (Value::Derived(bits), _) => bits,
                    _ => 0,
                };
                let mut derived = bits(left) | bits(right);
                if *op == BinOp::And {
                    if let Value::Constant(mask) = right.0 {
                        derived = bits(left) & mask;
                    } else if let Value::Constant(mask) = left.0 {
                        derived = bits(right) & mask;
                    }
                }
                return if derived == 0 {
                    (Value::Other, false)
                } else {
                    (Value::Derived(derived), false)
                };
            }
            Expr::Reg { index, width }
                if *width == 64 || (*width == 32 && *index < self.narrow) =>
            {
                return (self.register(*index), false);
            }
            Expr::Load { addr, width, .. } => {
                let value = match (width, self.value(addr)) {
                    (width, Value::Frame(at)) => self
                        .slots
                        .get(at)
                        .filter(|(saved_width, _)| saved_width == width)
                        .map_or(Value::Other, |(_, value)| value),
                    (8, _) if goroutine_slot(addr) => self.goroutine.unwrap_or(Value::Other),
                    _ => Value::Other,
                };
                return (value, false);
            }
            Expr::Bin {
                op: op @ (BinOp::Shr | BinOp::Shl),
                lhs,
                rhs,
                ..
            } if self.narrow != 0 && matches!(rhs.as_ref(), Expr::Const(32, _)) => {
                match (op, self.value(lhs)) {
                    (BinOp::Shr, Value::Entry(register)) if register >= self.narrow => {
                        return (Value::High(register), false);
                    }
                    (BinOp::Shr, Value::Halves(_, Half::Of(register))) => {
                        return (Value::High(register), false);
                    }
                    (BinOp::Shl, Value::High(register)) => {
                        return (Value::Halves(Half::Zero, Half::Of(register)), false);
                    }
                    _ => {}
                }
            }
            Expr::Bin {
                op: op @ (BinOp::Shr | BinOp::Shl),
                lhs,
                rhs,
                ..
            } if let ((Value::Bits(bits), false), Expr::Const(by @ 0..64, _)) =
                (self.class(lhs), rhs.as_ref()) =>
            {
                let moved = if *op == BinOp::Shl {
                    bits << by
                } else {
                    bits >> by
                };
                return (Value::Bits(moved), false);
            }
            Expr::Bin { op, lhs, rhs, .. } if matches!(op, BinOp::Add | BinOp::Sub) => {
                let (left, right) = (self.class(lhs), self.class(rhs));
                let based = |(value, indexed): (Value, bool)| {
                    indexed || matches!(value, Value::Frame(_) | Value::Beneath(_))
                };
                let involved = |(value, indexed): (Value, bool)| {
                    indexed
                        || matches!(
                            value,
                            Value::Frame(_)
                                | Value::Beneath(_)
                                | Value::Derived(_)
                                | Value::Tagged(..)
                        )
                };
                match (op, left.0, right.0) {
                    (BinOp::Add, Value::Tagged(at, span), Value::Constant(delta))
                    | (BinOp::Add, Value::Constant(delta), Value::Tagged(at, span)) => {
                        if let Some(value) = span
                            .checked_add(delta)
                            .and_then(|span| self.tagged(at, span))
                        {
                            return (value, false);
                        }
                    }
                    (BinOp::Add, Value::Frame(at), Value::Constant(delta))
                    | (BinOp::Add, Value::Constant(delta), Value::Frame(at)) => {
                        return (Value::Frame(at.wrapping_add(self.signed(delta))), false);
                    }
                    (BinOp::Sub, Value::Frame(at), Value::Constant(delta)) => {
                        return (Value::Frame(at.wrapping_sub(self.signed(delta))), false);
                    }
                    // Moved by a constant, an address at or below an offset
                    // is at or below the offset moved as far.
                    (BinOp::Add, Value::Beneath(top), Value::Constant(delta))
                    | (BinOp::Add, Value::Constant(delta), Value::Beneath(top)) => {
                        return (Value::Beneath(top.wrapping_add(self.signed(delta))), false);
                    }
                    (BinOp::Sub, Value::Beneath(top), Value::Constant(delta)) => {
                        return (Value::Beneath(top.wrapping_sub(self.signed(delta))), false);
                    }
                    _ => {}
                }
                let indexed = match op {
                    BinOp::Add => {
                        (based(left) && !involved(right)) || (based(right) && !involved(left))
                    }
                    _ => based(left) && !involved(right),
                };
                if indexed {
                    return (Value::Other, true);
                }
                if involved(left) || involved(right) {
                    return (Value::Derived(u64::MAX), false);
                }
                return (Value::Other, false);
            }
            _ => {}
        }
        // Anything else computed from a frame address may still point into
        // the frame, at an offset the walk does not know.
        let constant = |index| match self.register(index) {
            Value::Constant(value) => Some(value),
            _ => None,
        };
        if let Some(value) = vlk_ir::ir::semantics::evaluate(expr, &constant) {
            return (Value::Constant(value), false);
        }
        let derived = vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| self.involves_frame(child));
        if derived {
            (Value::Derived(u64::MAX), false)
        } else {
            (Value::Other, false)
        }
    }

    /// What holds here or in `other`, which comes `again` when it comes
    /// back from a block reached through this one, as around a loop. `read` tells
    /// whether the code from here on reads what a machine register holds.
    fn join(&mut self, other: &State, again: bool, read: impl Fn(RegisterIndex) -> bool) -> bool {
        let mut changed = false;
        let mut lost = other.lost;
        // A frame address held on one way in only is no longer followed; a
        // register keeps one computed from it as such, other storage not.
        let mut unfollowed = Vec::new();
        let differing = self.unknown.union(other.unknown);
        let differing = differing.difference(self.unknown.intersection(other.unknown));
        let listed = self.registers.differing(&other.registers);
        let mut indexes: Vec<RegisterIndex> = differing.iter().chain(listed).collect();
        indexes.sort_unstable();
        indexes.dedup();
        for index in indexes {
            let (held, incoming) = (self.register(index), other.register(index));
            if held == incoming {
                continue;
            }
            let joined = if index < MACHINE_REGISTER_COUNT {
                let mut left = Vec::new();
                let joined = self.joined(index, held, incoming, again, &mut left);
                // Often the end of an object, which is where the lowest save is.
                left.retain(|value| {
                    matches!(
                        value,
                        Value::Frame(_) | Value::Beneath(_) | Value::Tagged(..)
                    )
                });
                if !left.is_empty() && read(index) {
                    unfollowed.append(&mut left);
                }
                joined
            } else {
                // Flag operands describe comparisons, never addresses used by memory operations.
                if !vlk_ir::ir::FLAG_OPERANDS.contains(&index)
                    && !vlk_ir::ir::FLAG_CARRIED.contains(&index)
                {
                    unstored(&mut lost, &mut unfollowed, held, incoming);
                }
                Value::Other
            };
            if held != joined {
                self.set(index, joined);
                changed = true;
            }
        }
        for slot in self.slots.differing(&other.slots) {
            let held = |state: &State| state.slots.get(slot).map_or(Value::Other, |(_, held)| held);
            let (held, incoming) = (held(self), held(other));
            if held != incoming {
                unstored(&mut lost, &mut unfollowed, held, incoming);
            }
        }
        for value in unfollowed {
            changed |= self.expose_value(value);
        }
        if self.goroutine != other.goroutine && self.goroutine != Some(Value::Other) {
            self.goroutine = Some(Value::Other);
            changed = true;
        }
        for at in &other.exposed {
            changed |= self.exposed.insert(*at);
        }
        if let Some(top) = other.exposed_below {
            changed |= self.expose_value(Value::Beneath(top));
        }
        if lost && !self.lost {
            self.lost = true;
            changed = true;
        }
        changed | self.slots.agree(&other.slots)
    }

    /// What machine register `index` holds where `held` and `incoming` meet. The addresses no
    /// longer followed then go to `unfollowed`.
    fn joined(
        &self,
        index: RegisterIndex,
        held: Value,
        incoming: Value,
        again: bool,
        unfollowed: &mut Vec<Value>,
    ) -> Value {
        // A stack pointer lowered on one way in, or by another amount,
        // is at or below the higher of the two; so is an address another
        // way in brings lower, as one stepping down through a buffer,
        // but not from one argument on the stack to another.
        let bounded = match (held, incoming) {
            (Value::Beneath(a), Value::Beneath(b) | Value::Frame(b))
            | (Value::Frame(a), Value::Beneath(b)) => Some(a.max(b)),
            (Value::Frame(a), Value::Frame(b)) if index == self.rules.sp || b < a && b < 0 => {
                Some(a.max(b))
            }
            _ => None,
        };
        // An address a loop moves up has no bound, but like one plus an
        // unknown index stays in the object it started in.
        let rises = matches!(
            (held, bounded),
            (Value::Frame(at) | Value::Beneath(at), Some(top)) if top > at
        );
        if again && rises {
            unfollowed.push(held);
            return Value::Other;
        }
        if let Some(top) = bounded {
            return Value::Beneath(top);
        }
        unfollowed.extend([held, incoming]);
        if matches!(held, Value::Derived(_)) || matches!(incoming, Value::Derived(_)) {
            Value::Derived(u64::MAX)
        } else {
            Value::Other
        }
    }

    fn forget_slots(&mut self, at: i64, width: u8) {
        let Some(end) = at.checked_add(i64::from(width)) else {
            self.slots.clear();
            return;
        };
        self.slots.retain(|slot, (width, _)| {
            slot >= end
                || slot
                    .checked_add(i64::from(width))
                    .is_some_and(|end| end <= at)
        });
    }

    fn expose(&mut self, expr: &Expr) {
        if let Some(Select {
            lhs,
            rhs,
            then,
            els,
            ..
        }) = expr.as_select()
        {
            self.lost |= self.involves_frame(lhs) || self.involves_frame(rhs);
            self.expose(then);
            self.expose(els);
            return;
        }
        match self.value(expr) {
            Value::Derived(_) => self.lost = true,
            value => {
                self.expose_value(value);
            }
        }
    }

    /// Whether `value` is a frame pointer that holds the address of the slot its register
    /// is saved in. A stored one links the frames, and nothing writes the save through it.
    fn links_frames(&self, value: &Expr) -> bool {
        let Expr::Reg { index, .. } = value else {
            return false;
        };
        let Value::Frame(at) = self.register(*index) else {
            return false;
        };
        self.slots
            .get(at)
            .is_some_and(|(_, saved)| saved == Value::Entry(*index))
    }

    /// Whether the frame offsets a frame address no longer followed may
    /// point at grew.
    fn expose_value(&mut self, value: Value) -> bool {
        match value {
            Value::Frame(at) => self.exposed.insert(at),
            Value::Tagged(at, bits) => {
                let before = self.exposed.len();
                self.exposed.extend(Self::tag_range(at, bits));
                self.exposed.len() != before
            }
            Value::Beneath(top) => {
                let grew = self.exposed_below.is_none_or(|known| top > known);
                if grew {
                    self.exposed_below = Some(top);
                }
                grew
            }
            _ => false,
        }
    }
    fn write_through(&mut self, addr: &Expr, width: u8, clobbered: Registers) {
        match self.value(addr) {
            Value::Frame(at) => self.forget_slots(at, width),
            Value::Tagged(at, bits) => {
                for at in Self::tag_range(at, bits) {
                    self.forget_slots(at, width);
                }
            }
            Value::Beneath(top) => {
                let end = top.saturating_add(i64::from(width));
                self.slots.retain(|slot, _| slot >= end);
            }
            Value::Derived(_) => {
                self.slots.clear();
                self.lost |= self.narrow != 0;
            }
            _ => self.write_unplaced(clobbered),
        }
    }

    /// A write through an exposed address reaches the slots from it up, but not a
    /// callee-saved register's slot below the entry stack pointer unless it is that
    /// slot's own. Once a frame address was lost it may reach any slot.
    fn write_unplaced(&mut self, clobbered: Registers) {
        if self.lost {
            self.slots.clear();
            return;
        }
        let exposed = &self.exposed;
        let below = self.exposed_below;
        self.slots.retain(|slot, (width, value)| {
            let end = slot.saturating_add(i64::from(width));
            let save = end <= 0
                && matches!(
                    value,
                    Value::Entry(register)
                    | Value::Halves(Half::Of(register), Half::Zero)
                    | Value::High(register) if !clobbered.contains(register)
                );
            if save {
                exposed.range(slot..end).next().is_none() && below.is_none_or(|top| slot > top)
            } else {
                exposed.range(..end).next().is_none() && below.is_none()
            }
        });
    }

    fn run_machine(
        &mut self,
        instruction: &MachineInstruction,
        inputs: &[Expr],
        outputs: &[RegRef],
        clobbered: Registers,
    ) {
        let addressed = match (instruction.access(), inputs.first()) {
            (MachineAccess::None, _) => 0,
            (MachineAccess::Known(accessed), Some(_)) if !accessed.writes => 1,
            // Compilers order memory with an atomic that changes nothing on the stack.
            (MachineAccess::Known(_), Some(_)) if changes_nothing(instruction, inputs) => 1,
            // It writes its own address as a store does; its ordering only makes
            // visible other threads' writes, which reach no slot of this function.
            (MachineAccess::Known(accessed), Some(addr)) => {
                self.write_through(addr, accessed.bytes, clobbered);
                1
            }
            (MachineAccess::Known(_), None) => {
                self.write_unplaced(clobbered);
                0
            }
            (MachineAccess::Unknown, _) => {
                self.slots.clear();
                0
            }
        };
        for value in inputs.iter().skip(addressed) {
            self.expose(value);
        }
        // The caller's frame above the entry stack pointer is
        // memory another thread may share.
        if instruction.orders_memory() {
            self.forget_above_entry();
        }
        for output in outputs {
            self.set(output.index, Value::Other);
        }
    }

    /// `before` are the statements that come right before this one.
    fn assign(&mut self, dest: RegRef, value: &Expr, before: &[Stmt]) {
        let computed = if dest.width == 64 && !matches!(value, Expr::Select(_)) {
            self.value(value)
        } else {
            self.expose(value);
            Value::Other
        };
        // The stack grows down: what is taken from the stack
        // pointer leaves it no higher.
        let lowered = match (value, self.register(self.rules.sp)) {
            (
                Expr::Bin {
                    op: BinOp::Sub,
                    lhs,
                    rhs,
                    ..
                },
                Value::Frame(top) | Value::Beneath(top),
            ) if dest.index == self.rules.sp
                && !matches!(computed, Value::Frame(_) | Value::Beneath(_))
                && matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == self.rules.sp) =>
            {
                let least = least_size(before, rhs).unwrap_or(0);
                Some(Value::Beneath(top.saturating_sub_unsigned(least)))
            }
            (
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                    ..
                },
                Value::Beneath(top),
            ) if dest.index == self.rules.sp
                && matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == self.rules.sp)
                && matches!(rhs.as_ref(), Expr::Const(..)) =>
            {
                Some(Value::Beneath(top))
            }
            // A value not followed, given to a stack pointer
            // that was lowered: code puts back one it saved
            // before lowering it, and none above its frame.
            (_, Value::Beneath(top))
                if dest.index == self.rules.sp
                    && matches!(computed, Value::Other | Value::Derived(_)) =>
            {
                Some(Value::Beneath(top))
            }
            _ => None,
        };
        self.set(dest.index, lowered.unwrap_or(computed));
    }

    /// `known` is what is known of the registers the callee changes, in place of what
    /// the call holds.
    fn call(&mut self, stmt: &Stmt, known: Option<Option<Registers>>, clobbered: Registers) {
        let Some(Call {
            convention,
            outputs,
            clobbers,
            ..
        }) = stmt.call()
        else {
            return;
        };
        for value in stmt.operands() {
            self.expose(value);
        }
        for index in stmt.unnamed_call_reads() {
            self.expose(&Expr::reg(index, 64));
        }
        self.write_unplaced(clobbered);
        let physical = convention.clobbered_by(known.unwrap_or(*clobbers));
        let values: Vec<_> = outputs
            .iter()
            .map(|output| {
                let value = if !physical.contains(output.register) && output.dest.width == 64 {
                    self.register(output.register)
                } else {
                    Value::Other
                };
                (output.dest.index, value)
            })
            .collect();
        for register in physical.iter() {
            self.set(register, Value::Other);
        }
        if physical.contains(GOROUTINE) {
            self.goroutine = self.goroutine.map(|_| Value::Other);
        }
        for (destination, value) in values {
            self.set(destination, value);
        }
        // The callee's frame lies below the stack pointer.
        match self.register(self.rules.sp) {
            Value::Frame(top) | Value::Beneath(top) => {
                let end = top.saturating_sub(convention.kept_below_stack());
                self.slots.retain(|slot, _| slot >= end);
            }
            _ => self.slots.clear(),
        }
    }
}

/// Notes what is no longer followed of two values that storage without a bound held.
fn unstored(lost: &mut bool, unfollowed: &mut Vec<Value>, held: Value, incoming: Value) {
    for value in [held, incoming] {
        if matches!(value, Value::Derived(_)) {
            *lost = true;
        } else {
            unfollowed.push(value);
        }
    }
}

const VISITS_PER_BLOCK: usize = 64;

/// The registers the function `blocks` lift may return with changed, under
/// its own `convention`; None when some way out of it is not known, as a
/// jump through a register, the stack pointer not back where it was, or a
/// preserved register saved in a frame slot the walk lost track of.
pub(crate) fn clobbers(
    blocks: &[Block],
    convention: Convention,
    sp: RegisterIndex,
) -> Option<Registers> {
    clobbers_knowing(
        blocks,
        convention,
        sp,
        &|_| None,
        &mut Indifferent::default(),
    )
}

/// Whether `instruction` is an atomic that writes back what it read.
fn changes_nothing(instruction: &MachineInstruction, inputs: &[Expr]) -> bool {
    use vlk_ir::ir::AtomicOp;
    matches!(
        instruction,
        MachineInstruction::Atomic {
            op: AtomicOp::Add | AtomicOp::Sub | AtomicOp::Or | AtomicOp::Xor,
            ..
        }
    ) && matches!(inputs, [_, Expr::Const(0, _)])
}

/// Whether the store at `position` leaves memory as it is: what it stores was read from the
/// same place, and only registers have been set since, none of them the one that holds it or
/// one the address is made of.
fn writes_back(stmts: &[Stmt], position: usize) -> bool {
    let StmtKind::Store {
        addr, value, width, ..
    } = &stmts[position].kind
    else {
        return false;
    };
    let read_there = |value: &Expr| {
        matches!(value, Expr::Load { addr: from, width: read, .. }
            if from.as_ref() == addr && read == width)
    };
    let whole = |bits: u8| u32::from(bits) >= u32::from(*width) * 8;
    let Expr::Reg { index, width: bits } = value else {
        return read_there(value);
    };
    whole(*bits)
        && stmts[..position]
            .iter()
            .rev()
            .map_while(|stmt| match &stmt.kind {
                StmtKind::Assign { dest, value, .. }
                    if !vlk_ir::ir::visit::reads_register(addr, dest.index) =>
                {
                    Some((dest, value))
                }
                _ => None,
            })
            .find(|(dest, _)| dest.index == *index)
            .is_some_and(|(dest, value)| whole(dest.width) && read_there(value))
}

/// How many statements before a block is taken from the stack may tell its size.
const SIZE_REACH: usize = 32;

/// The least that `size`, the size of a block taken from the stack after `before`, can be. It
/// does not wrap: code that needs an aligned block adds to the size what aligning may skip.
/// None where something is subtracted.
fn least_size(before: &[Stmt], size: &Expr) -> Option<u64> {
    let constant = |expr: &Expr| match expr {
        Expr::Const(value, _) => Some(*value),
        _ => None,
    };
    match size {
        Expr::Reg { index, .. } => {
            let set = before
                .iter()
                .rposition(|stmt| statement_writes_register(stmt, *index));
            match set.map(|at| (at, &before[at].kind)) {
                Some((at, StmtKind::Assign { value, .. })) => least_size(&before[..at], value),
                _ => Some(0),
            }
        }
        Expr::Bin { op, lhs, rhs, .. } => match (op, constant(rhs)) {
            (BinOp::Add, Some(more)) if more < 1 << 31 => {
                least_size(before, lhs)?.checked_add(more)
            }
            (BinOp::Add, Some(_)) | (BinOp::Sub, _) => None,
            (BinOp::And, Some(mask)) => {
                let step = u64::from(!(mask as u32)) + 1;
                let least = least_size(before, lhs)?;
                Some(if step.is_power_of_two() {
                    least / step * step
                } else {
                    0
                })
            }
            _ => Some(0),
        },
        _ => Some(0),
    }
}

/// The machine registers whose values as each of `blocks` is entered its code or what comes
/// after it reads.
fn read_from(blocks: &[Block]) -> Vec<Registers> {
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    vlk_ir::ir::cfg::backward(&cfg, &Registers::default(), |block, entering, read| {
        for next in &cfg.successors[block] {
            *read = read.union(entering[*next]);
        }
        for (position, stmt) in blocks[block].stmts.iter().enumerate().rev() {
            // The graph follows only the last statement of a block.
            let early = matches!(
                stmt.kind,
                StmtKind::Brif { .. } | StmtKind::BrifFlags { .. }
            ) && position + 1 < blocks[block].stmts.len();
            if early || matches!(stmt.kind, StmtKind::Unsupported { .. }) {
                *read = (0..Registers::LIMIT).collect();
                continue;
            }
            // A call may leave alone what it is said to change.
            if !matches!(stmt.kind, StmtKind::Call(_)) {
                for_each_write(stmt, |register| read.remove(register));
            }
            for_each_read(stmt, |register| read.insert(register));
        }
    })
}

/// Joins `state`, which leaves the block `from`, into what holds on entry to
/// the block at `target`, queueing the block when that grows; None when no
/// block starts there.
fn enter(
    starts: &rustc_hash::FxHashMap<u64, usize>,
    entry_states: &mut [Option<State>],
    pending: &mut std::collections::BTreeSet<usize>,
    from: usize,
    target: u64,
    state: &State,
    read: &LazyCell<Vec<Registers>, impl FnOnce() -> Vec<Registers>>,
) -> Option<()> {
    let target = *starts.get(&target)?;
    let grew = match &mut entry_states[target] {
        Some(known) => known.join(state, target <= from, |register| {
            register >= Registers::LIMIT || read[target].contains(register)
        }),
        none => {
            *none = Some(state.clone());
            true
        }
    };
    if grew {
        pending.insert(target);
    }
    Some(())
}

/// For each function called, the registers that held nothing known at every call of it: that it
/// changes those too tells nothing new.
pub(crate) type Indifferent = FxHashMap<u64, Registers>;

pub(crate) fn clobbers_knowing(
    blocks: &[Block],
    convention: Convention,
    sp: RegisterIndex,
    known: &dyn Fn(u64) -> Option<Option<Registers>>,
    indifferent: &mut Indifferent,
) -> Option<Registers> {
    if blocks.is_empty() {
        return None;
    }
    let clobbered = convention.clobbered();
    let narrow = convention.first_other_register();
    let rules = Rules {
        sp,
        convention,
        alignment: convention.entry_alignment(),
        narrow: narrow != 0,
    };
    let starts = vlk_ir::ir::cfg::index(blocks);
    let read = LazyCell::new(|| read_from(blocks));
    let mut entry_states: Vec<Option<State>> = vec![None; blocks.len()];
    entry_states[0] = Some(State::entry(rules, narrow));
    let mut pending = std::collections::BTreeSet::from([0]);
    let mut changed = Registers::default();
    let mut visits = 0;
    while let Some(index) = pending.pop_first() {
        visits += 1;
        if visits > VISITS_PER_BLOCK * blocks.len() {
            return None;
        }
        let mut state = entry_states[index]
            .clone()
            .expect("a block is queued once entered");
        let mut block_terminated = false;
        let stmts = &blocks[index].stmts;
        for (position, stmt) in stmts.iter().enumerate() {
            match &stmt.kind {
                StmtKind::Machine {
                    instruction,
                    inputs,
                    outputs,
                    ..
                } => state.run_machine(instruction, inputs, outputs, clobbered),
                StmtKind::Assign { dest, value, .. } => {
                    let before = &stmts[position.saturating_sub(SIZE_REACH)..position];
                    state.assign(*dest, value, before);
                }
                // Touching a page of the stack stores what it already holds.
                StmtKind::Store { .. } if writes_back(stmts, position) => {}
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let to = state.value(addr);
                    if !matches!(to, Value::Frame(_)) || !state.links_frames(value) {
                        state.expose(value);
                    }
                    match to {
                        Value::Frame(at) => {
                            state.forget_slots(at, *width);
                            if *width == 8 || (state.narrow != 0 && *width == 4) {
                                let value = state.value(value);
                                state.slots.insert(at, (*width, value));
                            }
                        }
                        _ if state.goroutine.is_some() && goroutine_slot(addr) => {
                            state.goroutine = Some(state.value(value));
                        }
                        _ => state.write_through(addr, *width, clobbered),
                    }
                }
                StmtKind::Call(call) => {
                    if let Some(target) = call.target {
                        let mut unknown = state.unknown;
                        if state.goroutine.is_some_and(|held| held != Value::Other) {
                            unknown.remove(GOROUTINE);
                        }
                        let kept = indifferent.entry(target).or_insert(unknown);
                        *kept = kept.intersection(unknown);
                    }
                    state.call(stmt, call.target.and_then(known), clobbered);
                }
                StmtKind::Unsupported { writes, .. } => {
                    state.lost = true;
                    match writes {
                        Some(writes) => {
                            for register in writes {
                                state.set(*register, Value::Other);
                            }
                        }
                        None => {
                            for register in 0..MACHINE_REGISTER_COUNT {
                                state.set(register, Value::Other);
                            }
                        }
                    }
                }
                StmtKind::Brif { target, .. } | StmtKind::BrifFlags { target, .. } => {
                    enter(
                        &starts,
                        &mut entry_states,
                        &mut pending,
                        index,
                        *target,
                        &state,
                        &read,
                    )?;
                }
                StmtKind::Br { target, .. } => {
                    enter(
                        &starts,
                        &mut entry_states,
                        &mut pending,
                        index,
                        *target,
                        &state,
                        &read,
                    )?;
                    block_terminated = true;
                    break;
                }
                StmtKind::Switch { cases, default, .. } => {
                    let targets = cases.iter().map(|(_, target)| target).chain(default);
                    for target in targets {
                        enter(
                            &starts,
                            &mut entry_states,
                            &mut pending,
                            index,
                            *target,
                            &state,
                            &read,
                        )?;
                    }
                    block_terminated = true;
                    break;
                }
                StmtKind::Ret { .. } => {
                    if state.register(sp) != Value::Frame(0) || (state.narrow != 0 && state.lost) {
                        return None;
                    }
                    // Code that calls a function of the stack convention loads the
                    // register from the slot afterwards.
                    if let Some(held) = state.goroutine
                        && (convention == Convention::GoAbi0 || held != Value::Entry(GOROUTINE))
                    {
                        state.set(GOROUTINE, held);
                    }
                    for index in state.changed() {
                        if state.lost && !clobbered.contains(index) {
                            return None;
                        }
                        changed.insert(index);
                    }
                    block_terminated = true;
                    break;
                }
                StmtKind::Trap(_) | StmtKind::ExceptionReturn => {
                    block_terminated = true;
                    break;
                }
                StmtKind::BrIndirect { .. } => return None,
            }
        }
        if !block_terminated {
            // Code that runs off the end of what was lifted may go anywhere.
            let next = blocks.get(index + 1)?;
            enter(
                &starts,
                &mut entry_states,
                &mut pending,
                index,
                next.start,
                &state,
                &read,
            )?;
        }
    }
    for register in convention.fixed() {
        changed.remove(*register);
    }
    Some(changed)
}

#[cfg(test)]
mod tests;
