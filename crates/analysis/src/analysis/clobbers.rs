//! A register stored on entry and loaded back before every return keeps its value
//! for the caller.
//!
//! This follows addresses itself because it tells how far one only partly known may
//! reach, where the frame analysis forgets every slot at a store through it.

use std::collections::{BTreeMap, BTreeSet};
use vlk_arch::arch::RegisterIndex;

use super::go_entry::{GOROUTINE, goroutine_slot};
use vlk_ir::ir::frame::{Address, Rules};
use vlk_ir::ir::{
    BinOp, Block, Call, Expr, MachineAccess, MachineInstruction, RegRef, Stmt, StmtKind,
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

const MACHINE_REGISTER_COUNT: usize = vlk_arch::arch::aarch64::V0 as usize + 64;

#[derive(Debug, Clone, PartialEq, Eq)]
struct State {
    rules: Rules,
    /// How many of the first machine registers hold 32-bit values; none
    /// where registers are 64 bits wide.
    narrow: RegisterIndex,
    machine: [Value; MACHINE_REGISTER_COUNT],
    /// What the registers past those hold: a machine register not listed holds
    /// what it did on entry, one of the lifter's own nothing known.
    other_registers: BTreeMap<RegisterIndex, Value>,
    /// What each saved frame slot holds, by its offset from the stack
    /// pointer on entry; a slot not listed holds nothing known.
    slots: BTreeMap<i64, (u8, Value)>,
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
            slot.checked_add(i64::from(*width))
                .is_some_and(|end| end <= 0)
        });
    }

    /// What machine register `index` holds on entry.
    fn entry_value(sp: RegisterIndex, index: usize) -> Value {
        if index == sp as usize {
            Value::Frame(0)
        } else {
            Value::Entry(index as RegisterIndex)
        }
    }

    fn entry(rules: Rules, narrow: RegisterIndex) -> Self {
        State {
            rules,
            narrow,
            machine: std::array::from_fn(|index| Self::entry_value(rules.sp, index)),
            other_registers: BTreeMap::new(),
            slots: BTreeMap::new(),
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

    /// What a register past the first machine registers holds where it is not listed.
    fn unlisted(&self, index: RegisterIndex) -> Value {
        if index < Registers::LIMIT {
            Self::entry_value(self.rules.sp, index as usize)
        } else {
            Value::Other
        }
    }

    fn register(&self, index: RegisterIndex) -> Value {
        match self.machine.get(index as usize) {
            Some(value) => *value,
            None => self
                .other_registers
                .get(&index)
                .copied()
                .unwrap_or_else(|| self.unlisted(index)),
        }
    }

    fn set(&mut self, index: RegisterIndex, value: Value) {
        let unlisted = self.unlisted(index);
        match self.machine.get_mut(index as usize) {
            Some(held) => *held = value,
            None if value == unlisted => {
                self.other_registers.remove(&index);
            }
            None => {
                self.other_registers.insert(index, value);
            }
        }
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
                        .get(&at)
                        .filter(|(saved_width, _)| *saved_width == *width)
                        .map_or(Value::Other, |(_, value)| *value),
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
                let based =
                    |(value, indexed): (Value, bool)| indexed || matches!(value, Value::Frame(_));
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
    /// back from a block reached through this one, as around a loop.
    fn join(&mut self, other: &State, again: bool) -> bool {
        let mut changed = false;
        // A frame address held on one way in only is no longer followed; a
        // register keeps one computed from it as such, other storage not.
        let mut unfollowed = Vec::new();
        let sp = self.rules.sp as usize;
        for (index, (held, incoming)) in self.machine.iter_mut().zip(&other.machine).enumerate() {
            if held == incoming {
                continue;
            }
            // A stack pointer lowered on one way in, or by another amount,
            // is at or below the higher of the two; so is an address another
            // way in brings lower, as one stepping down through a buffer.
            let bounded = match (*held, *incoming) {
                (Value::Beneath(a), Value::Beneath(b) | Value::Frame(b))
                | (Value::Frame(a), Value::Beneath(b)) => Some(a.max(b)),
                (Value::Frame(a), Value::Frame(b)) if index == sp || b < a => Some(a.max(b)),
                _ => None,
            };
            // An address a loop moves up has no bound, but like one plus an
            // unknown index stays in the object it started in.
            let rises = matches!(
                (*held, bounded),
                (Value::Frame(at) | Value::Beneath(at), Some(top)) if top > at
            );
            if again && rises {
                unfollowed.push(*held);
                *held = Value::Other;
                changed = true;
                continue;
            }
            if let Some(top) = bounded {
                let joined = Value::Beneath(top);
                if *held != joined {
                    *held = joined;
                    changed = true;
                }
                continue;
            }
            unfollowed.extend([*held, *incoming]);
            let joined =
                if matches!(held, Value::Derived(_)) || matches!(incoming, Value::Derived(_)) {
                    Value::Derived(u64::MAX)
                } else {
                    Value::Other
                };
            if *held != joined {
                *held = joined;
                changed = true;
            }
        }
        for value in unfollowed {
            changed |= self.expose_value(value);
        }
        let mut incoming_value_pairs: Vec<(Value, Value)> = self
            .other_registers
            .keys()
            .chain(other.other_registers.keys())
            // Flag operands describe comparisons, never addresses used by memory operations.
            .filter(|index| {
                !vlk_ir::ir::FLAG_OPERANDS.contains(index)
                    && !vlk_ir::ir::FLAG_CARRIED.contains(index)
            })
            .map(|index| (self.register(*index), other.register(*index)))
            .collect();
        incoming_value_pairs.extend(self.slots.keys().chain(other.slots.keys()).map(|slot| {
            (
                self.slots
                    .get(slot)
                    .map_or(Value::Other, |(_, value)| *value),
                other
                    .slots
                    .get(slot)
                    .map_or(Value::Other, |(_, value)| *value),
            )
        }));
        let mut lost = other.lost;
        for (a, b) in incoming_value_pairs {
            if a == b {
                continue;
            }
            for value in [a, b] {
                if matches!(value, Value::Derived(_)) {
                    lost = true;
                } else {
                    changed |= self.expose_value(value);
                }
            }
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
        let listed: BTreeSet<RegisterIndex> = self
            .other_registers
            .keys()
            .chain(other.other_registers.keys())
            .copied()
            .collect();
        for index in listed {
            let held = self.register(index);
            if held != other.register(index) && held != Value::Other {
                self.set(index, Value::Other);
                changed = true;
            }
        }
        let before = self.slots.len();
        self.slots
            .retain(|at, value| other.slots.get(at) == Some(value));
        changed || before != self.slots.len()
    }

    fn forget_slots(&mut self, at: i64, width: u8) {
        let Some(end) = at.checked_add(i64::from(width)) else {
            self.slots.clear();
            return;
        };
        self.slots.retain(|slot, (width, _)| {
            *slot >= end
                || slot
                    .checked_add(i64::from(*width))
                    .is_some_and(|end| end <= at)
        });
    }

    fn expose(&mut self, expr: &Expr) {
        if let Expr::Select {
            lhs,
            rhs,
            then,
            els,
            ..
        } = expr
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
            .get(&at)
            .is_some_and(|(_, saved)| *saved == Value::Entry(*index))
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
    fn write_through(&mut self, addr: &Expr, width: u8, clobbered: &[RegisterIndex]) {
        match self.value(addr) {
            Value::Frame(at) => self.forget_slots(at, width),
            Value::Tagged(at, bits) => {
                for at in Self::tag_range(at, bits) {
                    self.forget_slots(at, width);
                }
            }
            Value::Beneath(top) => {
                let end = top.saturating_add(i64::from(width));
                self.slots.retain(|slot, _| *slot >= end);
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
    fn write_unplaced(&mut self, clobbered: &[RegisterIndex]) {
        if self.lost {
            self.slots.clear();
            return;
        }
        let exposed = &self.exposed;
        let below = self.exposed_below;
        self.slots.retain(|slot, (width, value)| {
            let end = slot.saturating_add(i64::from(*width));
            let save = end <= 0
                && matches!(
                    value,
                    Value::Entry(register)
                    | Value::Halves(Half::Of(register), Half::Zero)
                    | Value::High(register) if !clobbered.contains(register)
                );
            if save {
                exposed.range(*slot..end).next().is_none() && below.is_none_or(|top| *slot > top)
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
        clobbered: &[RegisterIndex],
    ) {
        let addressed = match (instruction.access(), inputs.first()) {
            (MachineAccess::None, _) => 0,
            (MachineAccess::Known(accessed), Some(_)) if !accessed.writes => 1,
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

    fn assign(&mut self, dest: RegRef, value: &Expr) {
        let computed = if dest.width == 64 && !matches!(value, Expr::Select { .. }) {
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
                    ..
                },
                Value::Frame(top) | Value::Beneath(top),
            ) if dest.index == self.rules.sp
                && !matches!(computed, Value::Frame(_) | Value::Beneath(_))
                && matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == self.rules.sp) =>
            {
                Some(Value::Beneath(top))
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
    fn call(&mut self, stmt: &Stmt, known: Option<Option<Registers>>, clobbered: &[RegisterIndex]) {
        let StmtKind::Call(Call {
            convention,
            outputs,
            clobbers,
            ..
        }) = &stmt.kind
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
        let physical = known
            .unwrap_or(*clobbers)
            .unwrap_or_else(|| convention.clobbered().iter().copied().collect());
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
                self.slots.retain(|slot, _| *slot >= end);
            }
            _ => self.slots.clear(),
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
    clobbers_knowing(blocks, convention, sp, &|_| None)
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
) -> Option<()> {
    let target = *starts.get(&target)?;
    let grew = match &mut entry_states[target] {
        Some(known) => known.join(state, target <= from),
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

pub(crate) fn clobbers_knowing(
    blocks: &[Block],
    convention: Convention,
    sp: RegisterIndex,
    known: &dyn Fn(u64) -> Option<Option<Registers>>,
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
        for stmt in &blocks[index].stmts {
            match &stmt.kind {
                StmtKind::Machine {
                    instruction,
                    inputs,
                    outputs,
                    ..
                } => state.run_machine(instruction, inputs, outputs, clobbered),
                StmtKind::Assign { dest, value, .. } => state.assign(*dest, value),
                // Touching a page of the stack stores what it already holds.
                StmtKind::Store {
                    addr,
                    value:
                        Expr::Load {
                            addr: from,
                            width: read,
                            ..
                        },
                    width,
                    ..
                } if from.as_ref() == addr && read == width => {}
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
                StmtKind::Call(Call { target, .. }) => {
                    state.call(stmt, target.and_then(known), clobbered);
                }
                StmtKind::Unsupported { writes, .. } => {
                    state.lost = true;
                    match writes {
                        Some(writes) => {
                            for register in writes {
                                state.set(*register, Value::Other);
                            }
                        }
                        None => state.machine = [Value::Other; MACHINE_REGISTER_COUNT],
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
                    let first = (0..).zip(state.machine.iter());
                    let others = state
                        .other_registers
                        .range(..Registers::LIMIT)
                        .map(|(index, held)| (*index, held));
                    for (index, held) in first.chain(others) {
                        if *held != State::entry_value(sp, index as usize) {
                            if state.lost && !clobbered.contains(&index) {
                                return None;
                            }
                            changed.insert(index);
                        }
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
            let Some(next) = blocks.get(index + 1) else {
                return None;
            };
            enter(
                &starts,
                &mut entry_states,
                &mut pending,
                index,
                next.start,
                &state,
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
