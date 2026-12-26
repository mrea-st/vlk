//! Whether the upper half of an xmm register is part of a value. An instruction on a scalar
//! keeps it, a move and a spill take it along, and what works on a whole register for the
//! low half alone leaves something there too: so only what is done with it tells.

use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::x86::{XMM0, vector_part};
use vlk_base::target::Isa;
use vlk_ir::ir::frame::{Address, Frame, State};
use vlk_ir::ir::visit::{children, children_mut};
use vlk_ir::ir::{
    BinOp, Block, CallOutput, Expr, FunctionIr, LaneOp, Operation, RegRef, Stmt, StmtKind,
    TEMP_BASE, VARIABLE_BASE,
};
use vlk_program::program::{Program, UpperUse};
use vlk_types::types::{CType, CallKind, Convention, Precision};

use super::{Made, Origin, Values};
use crate::registers::{RegisterMap, RegisterSet};

const LOW: RegisterIndex = XMM0;
const HIGH: RegisterIndex = XMM0 + 1;

/// What a function tells of the upper half of its result register.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shown {
    /// It holds nothing the function made.
    Nothing,
    /// It holds something the function made, for the result or beside another use.
    Open,
    Vector,
}

fn part(register: RegisterIndex) -> Option<RegisterIndex> {
    vector_part(register).map(|(_, part)| part)
}

/// Whether the slot is the upper half of the 16 bytes of an xmm register.
pub(super) fn upper(isa: Isa, register: RegisterIndex) -> bool {
    isa == Isa::X86_64 && part(register) == Some(1)
}

fn names_upper(stmt: &Stmt) -> bool {
    let mut names = false;
    vlk_ir::ir::visit::for_each_read(stmt, |register| names |= part(register) == Some(1));
    names
}

/// Whether `stmt` reads the upper half of an xmm register or sets one to something.
pub(super) fn uses_upper(stmt: &Stmt) -> bool {
    let undefined = |value: &Expr| {
        matches!(
            value,
            Expr::Apply {
                op: Operation::Undefined,
                ..
            }
        )
    };
    names_upper(stmt)
        || matches!(&stmt.kind, StmtKind::Assign { dest, value }
            if part(dest.index) == Some(1) && !undefined(value))
}

/// Where values that a function did not make itself, or makes for another, are in the upper
/// halves of registers.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Crossing {
    /// The registers, one bit for each, with what they held as the function was entered.
    entered: RegisterIndex,
    /// Whether the result register has what a call left there.
    called: bool,
    /// Whether the function set the result register to a constant.
    pub(super) constant: bool,
    /// Whether it set it to anything else.
    pub(super) made: bool,
}

/// What a function does with what is in the upper halves of registers.
#[derive(Default)]
pub(super) struct Crossings {
    pub(super) read: Crossing,
    pub(super) returned: Crossing,
}

impl Crossings {
    pub(super) fn takes(&self) -> bool {
        self.read.entered != 0
    }

    pub(super) fn of(blocks: &[Block], lows: &[RegisterIndex]) -> Self {
        let mut found = Self::default();
        if blocks.is_empty() {
            return found;
        }
        let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
        let entry = Crossing {
            entered: lows.iter().fold(0, |all, low| all | Self::bit(low + 1)),
            ..Crossing::default()
        };
        let mut entries = vec![None; blocks.len()];
        entries[0] = Some(entry);
        let mut pending = vec![0];
        while let Some(index) = pending.pop() {
            let mut state = entries[index].unwrap_or_default();
            for stmt in &blocks[index].stmts {
                found.pass(&mut state, stmt);
            }
            for &next in &successors[index] {
                let joined = entries[next].unwrap_or_default().or(state);
                if entries[next] != Some(joined) {
                    entries[next] = Some(joined);
                    pending.push(next);
                }
            }
        }
        found
    }

    fn bit(register: RegisterIndex) -> RegisterIndex {
        match vlk_arch::arch::x86::vector_part(register) {
            Some((number, 1)) if number < 16 => 1 << number,
            _ => 0,
        }
    }

    fn pass(&mut self, state: &mut Crossing, stmt: &Stmt) {
        let mut read = 0;
        vlk_ir::ir::visit::for_each_read(stmt, |register| read |= Self::bit(register));
        self.read.entered |= state.entered & read;
        self.read.called |= state.called && read & Self::bit(HIGH) != 0;
        match &stmt.kind {
            StmtKind::Call(_) => {
                *state = Crossing {
                    called: true,
                    ..Crossing::default()
                };
            }
            StmtKind::Ret { .. } => self.returned = self.returned.or(*state),
            StmtKind::Assign { dest, value } if part(dest.index) == Some(1) => {
                state.entered &= !Self::bit(dest.index);
                if dest.index == HIGH {
                    let unset = matches!(
                        value,
                        Expr::Apply {
                            op: Operation::Undefined,
                            ..
                        }
                    );
                    let constant = matches!(value, Expr::Const(..));
                    state.called = false;
                    state.constant = constant;
                    state.made = !constant && !unset;
                }
            }
            _ => {}
        }
    }
}

impl Crossing {
    fn or(self, other: Self) -> Self {
        Self {
            entered: self.entered | other.entered,
            called: self.called || other.called,
            constant: self.constant || other.constant,
            made: self.made || other.made,
        }
    }
}

/// Has every call but one of the system leave a value in the upper half of the result register.
pub(super) fn leave_upper(stmt: &mut Stmt) -> bool {
    let StmtKind::Call(call) = &mut stmt.kind else {
        return false;
    };
    if call.kind == CallKind::Syscall || call.convention.is_system_call() {
        return false;
    }
    let mut outputs = std::mem::take(&mut call.outputs);
    for register in [LOW, HIGH] {
        if !outputs.iter().any(|output| output.register == register) {
            outputs.push(CallOutput::whole(register));
        }
    }
    call.set_outputs(outputs);
    true
}

#[derive(Default)]
struct Slots {
    /// The registers stored, of xmm registers the halves, each with the place of the statement.
    kept: FxHashMap<Address, Vec<(usize, usize)>>,
    /// Those stored where the slot below has the low half.
    uppers: FxHashSet<Address>,
    /// Those of an integer register.
    integers: FxHashSet<Address>,
    /// The loads of eight bytes.
    loads: Vec<((usize, usize), Expr, Address)>,
    /// The other accesses, with their widths.
    others: Vec<(Address, u8)>,
    /// The addresses that serve more than one access.
    taken: FxHashSet<Address>,
}

impl Slots {
    fn read(&mut self, state: &State, at: (usize, usize), expr: &Expr) {
        if let Expr::Load { addr, width, .. } = expr {
            match state.value(addr).in_frame() {
                Some(address) if *width == 8 => {
                    self.loads.push((at, (**addr).clone(), address));
                }
                Some(address) => self.others.push((address, *width)),
                None => self.read(state, at, addr),
            }
            return;
        }
        if let Some(address) = state.value(expr).in_frame() {
            self.taken.insert(address);
            return;
        }
        for child in children(expr) {
            self.read(state, at, child);
        }
    }

    fn statement(&mut self, state: &State, at: (usize, usize), stmt: &Stmt, sp: RegisterIndex) {
        match &stmt.kind {
            StmtKind::Assign { dest, .. } if dest.index == sp => {}
            StmtKind::Store { addr, value, width } => {
                match state.value(addr).in_frame() {
                    Some(address) => match value {
                        Expr::Reg { index, .. }
                            if *width == 8 && part(*index).is_none_or(|part| part < 2) =>
                        {
                            self.kept.entry(address).or_default().push(at);
                            match part(*index) {
                                Some(1) => self.uppers.insert(address),
                                None => self.integers.insert(address),
                                _ => false,
                            };
                        }
                        _ => self.others.push((address, *width)),
                    },
                    None => self.read(state, at, addr),
                }
                self.read(state, at, value);
            }
            _ => {
                for operand in stmt.operands() {
                    self.read(state, at, operand);
                }
            }
        }
    }
}

/// Keeps in a register of its own each half that the function only stores in its frame and
/// loads from there, so that its uses show. A register is spilled whole for a scalar too. An
/// integer register pushed to align the stack is popped into one that then holds no value.
pub(super) fn keep_spills(ir: &mut FunctionIr) {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut slots = Slots::default();
    Frame::of(ir).visit(&ir.code.blocks, |state, place, stmt| {
        slots.statement(state, (place.block, place.position), stmt, sp);
    });
    let below = |address: Address| Address {
        offset: address.offset - 8,
        ..address
    };
    let alone = |address: Address| {
        !slots.taken.contains(&address)
            && slots
                .others
                .iter()
                .all(|(other, width)| address.apart(8, *other, *width))
    };
    let mut registers = FxHashMap::default();
    for &high in &slots.uppers {
        let low = below(high);
        if alone(high) && !slots.taken.contains(&low) {
            for address in [Some(high), Some(low).filter(|low| alone(*low))] {
                let next = VARIABLE_BASE + registers.len() as RegisterIndex;
                if let Some(address) = address {
                    registers.entry(address).or_insert(next);
                }
            }
        }
    }
    for &address in slots.integers.iter().filter(|address| alone(**address)) {
        let next = VARIABLE_BASE + registers.len() as RegisterIndex;
        registers.entry(address).or_insert(next);
    }
    for (address, register) in &registers {
        for &(block, position) in slots.kept.get(address).into_iter().flatten() {
            let stmt = &mut ir.code.blocks[block].stmts[position];
            if let StmtKind::Store { value, .. } = &stmt.kind {
                let dest = RegRef {
                    index: *register,
                    width: 64,
                };
                stmt.kind = Stmt::assign(dest, value.clone()).kind;
            }
        }
    }
    for ((block, position), from, address) in slots.loads {
        if let Some(register) = registers.get(&address) {
            for operand in ir.code.blocks[block].stmts[position].operands_mut() {
                load_register(operand, &from, *register);
            }
        }
    }
}

fn load_register(expr: &mut Expr, from: &Expr, register: RegisterIndex) {
    if matches!(expr, Expr::Load { addr, width: 8, .. } if **addr == *from) {
        *expr = Expr::reg(register, 64);
        return;
    }
    for child in children_mut(expr) {
        load_register(child, from, register);
    }
}

/// How the calls in `blocks`, a function's body, use what they leave in the two halves of the
/// result register, where one does. What the body returns counts for the upper half where it
/// `returns` one.
pub(crate) fn uses(program: &Program, addr: u64, blocks: &[Block], returns: bool) -> Vec<UpperUse> {
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    if program.image().isa != Isa::X86_64
        || !stmts().any(|stmt| matches!(stmt.kind, StmtKind::Call(_)))
        || !stmts().any(names_upper)
    {
        return Vec::new();
    }
    // A return reads what it lists.
    if !Crossings::of(blocks, &[]).read.called {
        return low_uses(program, blocks);
    }
    let mut ir = super::super::summary::whole(program.image(), addr, blocks);
    let mut calls = FxHashMap::default();
    let mut places = Vec::new();
    for (block, body) in ir.code.blocks.iter_mut().enumerate() {
        let mut position = 0;
        while position < body.stmts.len() {
            if let Some(values) = super::called(program, &mut body.stmts[position], 1) {
                calls.insert((block, position), values);
            }
            if leave_upper(&mut body.stmts[position]) {
                super::super::wide_calls::keep_outputs(&mut body.stmts, position);
                places.push((block, position));
            }
            position += 1;
        }
    }
    keep_spills(&mut ir);
    let Some(ssa) = crate::ssa::take(&mut ir) else {
        return Vec::new();
    };
    let mut values = Values::of(&ssa, &calls, &[]);
    values.unsure = values.left_over(program, 0..0);
    let used = values.observed(if returns { 0..2 } else { 0..0 });
    let found = places.into_iter().filter_map(|(block, position)| {
        let stmt = &ssa.ir.code.blocks[block].stmts[position];
        let uses = |register| {
            let mut outputs = stmt.call_outputs().iter();
            outputs.any(|output| output.register == register && used.contains(output.dest.index))
        };
        let found = UpperUse {
            at: stmt.at?,
            target: crate::lift::called(program.image(), stmt),
            low: uses(LOW),
            high: uses(HIGH),
        };
        (found.low || found.high).then_some(found)
    });
    found.collect()
}

/// The calls in `blocks` whose result is read, where none leaves an upper half that is.
fn low_uses(program: &Program, blocks: &[Block]) -> Vec<UpperUse> {
    let mut found = Vec::new();
    for (index, block) in blocks.iter().enumerate() {
        for (position, stmt) in block.stmts.iter().enumerate() {
            if let StmtKind::Call(_) = &stmt.kind
                && let Some(at) = stmt.at
                && super::super::results::read_after(blocks, vec![(index, position)], LOW)
            {
                found.push(UpperUse {
                    at,
                    target: crate::lift::called(program.image(), stmt),
                    low: true,
                    high: false,
                });
            }
        }
    }
    found
}

/// Names what of its register each float or vector takes that `blocks`, the code of the
/// function at `address`, pass to what neither code nor a declaration is known of. The calls
/// list the low half. `passes` is as for the values of the function.
pub(crate) fn pass(program: &Program, address: u64, blocks: &mut [Block], passes: u8) {
    let image = program.image();
    let isa = image.isa;
    let convention = crate::lift::convention_of(program, address);
    if !matches!(isa, Isa::AArch64 | Isa::X86_64)
        || convention == Convention::Win64
        || image.go_code(address)
    {
        return;
    }
    let lows = super::low_halves(convention);
    let passed = |stmt: &Stmt| -> Vec<RegisterIndex> {
        let args = stmt.call().and_then(|call| call.args.as_ref());
        let registers = args.into_iter().flatten().filter_map(|arg| match arg {
            Expr::Reg { index, .. } if lows.contains(index) => Some(*index),
            _ => None,
        });
        let registers: Vec<RegisterIndex> = registers.collect();
        if registers.is_empty() || !super::super::wide_calls::unknown(program, stmt) {
            return Vec::new();
        }
        registers
    };
    let sets_upper = |stmt: &Stmt| {
        let mut sets = false;
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            sets |= lows.iter().any(|low| low + 1 == register);
        });
        sets
    };
    let stmts = || blocks.iter().flat_map(|block| &block.stmts);
    if isa == Isa::AArch64 && !stmts().any(sets_upper)
        || !stmts().any(|stmt| !passed(stmt).is_empty())
    {
        return;
    }
    let mut ir = super::super::summary::whole(image, address, blocks);
    let mut calls = FxHashMap::default();
    let mut asked = Vec::new();
    for (block, body) in ir.code.blocks.iter_mut().enumerate() {
        let mut position = 0;
        while position < body.stmts.len() {
            let stmt = &mut body.stmts[position];
            let registers = passed(stmt);
            if !registers.is_empty()
                && let StmtKind::Call(call) = &mut stmt.kind
            {
                let slots = registers.iter();
                let slots = slots.flat_map(|low| super::whole_register(isa, *low));
                call.args = Some(slots.map(|slot| Expr::reg(slot, 64)).collect());
                asked.push(((block, position), registers));
            } else if let Some(values) = super::called(program, stmt, passes) {
                calls.insert((block, position), values);
            }
            if isa == Isa::X86_64 && leave_upper(&mut body.stmts[position]) {
                super::super::wide_calls::keep_outputs(&mut body.stmts, position);
            }
            position += 1;
        }
    }
    if isa == Isa::X86_64 {
        keep_spills(&mut ir);
    }
    let Some(ssa) = crate::ssa::take(&mut ir) else {
        return;
    };
    let mut values = Values::of(&ssa, &calls, &lows);
    values.asked = asked.iter().map(|(place, _)| *place).collect();
    values.used = values.observed(0..0);
    let constant = |addr, width: u8| {
        let bytes = image.read_vaddr(addr, u64::from(width.min(8)))?;
        Some(image.value(bytes))
    };
    let mut shown = Vec::new();
    for ((block, position), registers) in &asked {
        let call = ssa.ir.code.blocks[*block].stmts[*position].call();
        let args = call.and_then(|call| call.args.as_ref());
        let held: Vec<RegisterIndex> = args
            .into_iter()
            .flatten()
            .filter_map(|arg| match arg {
                Expr::Reg { index, .. } => Some(*index),
                _ => None,
            })
            .collect();
        let each = held.len() / registers.len();
        let mut slots = held.chunks(each).zip(registers).peekable();
        let of = std::iter::from_fn(|| {
            let (held, low) = slots.next()?;
            let next = slots.peek().map(|(next, _)| next[0]);
            values.listed = Some(held.to_vec());
            let shown = values.passed(super::whole_register(isa, *low), next, &constant);
            let single = isa == Isa::X86_64 && values.single(held[0]);
            Some((*low, shown, single))
        });
        shown.push(of.collect::<Vec<_>>());
    }
    let mut shown = shown.into_iter();
    for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        if passed(stmt).is_empty() {
            continue;
        }
        let (Some(shown), StmtKind::Call(call)) = (shown.next(), &mut stmt.kind) else {
            continue;
        };
        for (low, shown, single) in shown {
            let args = call.args.iter_mut().flatten();
            for arg in args.filter(|arg| matches!(arg, Expr::Reg { index, .. } if *index == low)) {
                match &shown {
                    Ok(Some(ty)) => {
                        let slots = super::slots(isa, low, ty).into_iter();
                        let slots = slots.map(|slot| Expr::reg(slot, 64)).collect();
                        *arg = Expr::apply(Operation::Results, slots);
                    }
                    Ok(None) if single => *arg = Expr::reg(low, 32),
                    Ok(None) => {}
                    Err(Undecided) => call.undecided = true,
                }
            }
        }
    }
}

/// The value `expr` has the upper 32 bits of, another being put in the lower ones.
fn kept_above(expr: &Expr) -> Option<RegisterIndex> {
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = expr
    else {
        return None;
    };
    [lhs, rhs].into_iter().find_map(|side| match side.as_ref() {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if matches!(**rhs, Expr::Const(0xffff_ffff_0000_0000, _)) => match **lhs {
            Expr::Reg { index, .. } => Some(index),
            _ => None,
        },
        _ => None,
    })
}

/// Nothing tells whether a register is passed whole.
struct Undecided;

/// Whether the callers of the function at `addr` use the upper half of what it leaves in the
/// result register; none where they use neither half.
pub(super) fn used_by_callers(program: &Program, addr: u64) -> Option<bool> {
    let mut found = None;
    for &caller in crate::lift::transfers::callers(program, addr)
        .iter()
        .chain([&addr])
    {
        let uses = program.facts().upper_uses.get_or(caller, || {
            let body = super::super::results::body(program, caller);
            let uses = body.map(|body| uses(program, caller, &body, false));
            Arc::from(uses.unwrap_or_default())
        });
        for used in uses.iter().filter(|used| used.target == Some(addr)) {
            if used.high {
                return Some(true);
            }
            found = Some(false);
        }
    }
    found
}

/// The value whose lowest bits those of `expr` are, moved but not changed, and how far up
/// they were in it.
fn lowest(expr: &Expr) -> Option<(RegisterIndex, u64)> {
    match expr {
        Expr::Reg { index, .. } => Some((*index, 0)),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (value, Expr::Const(mask, _)) | (Expr::Const(mask, _), value) if mask & 1 != 0 => {
                lowest(value)
            }
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => lowest(lhs).or_else(|| lowest(rhs)),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            rhs,
            ..
        } => match rhs.as_ref() {
            Expr::Const(by, _) => lowest(lhs).map(|(value, at)| (value, at + by)),
            _ => None,
        },
        Expr::Apply {
            op: Operation::InterleaveLow(_),
            args,
        } => lowest(&args[0]),
        Expr::Apply {
            op: Operation::InterleaveHigh(_),
            args,
        } => lowest(&args[0]).map(|(value, at)| (value, at + 32)),
        _ => None,
    }
}

/// A value that is only moved and masked.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Masked {
    Constant,
    /// One as an argument or memory had it, or its complement.
    Whole,
    /// Some of its bits, chosen by a constant.
    Cut,
    /// Two of them masked with each other, which no scalar is.
    Mixed,
}

impl Values<'_> {
    /// The instructions' values that `value` copies, over the paths that join.
    fn copied(&self, value: RegisterIndex) -> Vec<RegisterIndex> {
        let mut found = Vec::new();
        let mut seen = FxHashSet::default();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            match self.made.get(value) {
                Some(Made::Joined(args)) => pending.extend(*args),
                Some(Made::Computed(Expr::Reg { index, .. })) => pending.push(*index),
                _ => found.push(value),
            }
        }
        found
    }

    fn part_of(&self, value: RegisterIndex) -> Option<RegisterIndex> {
        part(self.ssa.register_of(value))
    }

    /// Whether the lowest bits of `value` come from another place of a register.
    fn moved(&self, mut value: RegisterIndex) -> bool {
        for _ in 0..8 {
            if self.part_of(value) == Some(1) {
                return true;
            }
            match self.made.get(value) {
                Some(Made::Computed(expr)) => match lowest(expr) {
                    Some((_, at)) if at != 0 => return true,
                    Some((from, _)) => value = from,
                    None => return false,
                },
                _ => return false,
            }
        }
        false
    }

    /// Whether the upper half is masked with a constant that no operation on a scalar has: not
    /// that of a sign. `constant` reads one from memory.
    fn masked_unlike_scalars(&self, constant: &dyn Fn(u64, u8) -> Option<u64>) -> bool {
        const SIGNS: [u64; 4] = [1 << 63, 0x8000_0000, 0x8000_0000_8000_0000, 0];
        let sign = |value: u64| {
            let other = [!value, !value & u64::from(u32::MAX)];
            SIGNS.contains(&value) || other.iter().any(|value| SIGNS.contains(value))
        };
        let masks = |value: RegisterIndex| {
            let mut seen = FxHashSet::default();
            let mut pending = Vec::new();
            let made = |value| match self.made.get(value) {
                Some(Made::Computed(expr)) => Some(*expr),
                _ => None,
            };
            pending.extend(made(value));
            while let Some(expr) = pending.pop() {
                let value = match expr {
                    Expr::Const(value, _) => Some(*value),
                    Expr::Load { addr, width, .. } => match addr.as_ref() {
                        Expr::Const(addr, _) => constant(*addr, *width),
                        _ => None,
                    },
                    Expr::Reg { index, .. } => {
                        pending.extend(made(*index).filter(|_| seen.insert(*index)));
                        None
                    }
                    Expr::Bin {
                        op: BinOp::Mul | BinOp::Shl | BinOp::Shr,
                        lhs,
                        ..
                    } => {
                        pending.push(lhs);
                        None
                    }
                    Expr::Bin { lhs, rhs, .. } => {
                        pending.extend([lhs.as_ref(), rhs.as_ref()]);
                        None
                    }
                    _ => None,
                };
                if value.is_some_and(|value| !sign(value)) {
                    return true;
                }
            }
            false
        };
        let mut highs = self.returned(1..2).peekable();
        highs.peek().is_some()
            && highs.all(|high| {
                self.masked_value(high, &mut FxHashMap::default()) == Some(Masked::Cut)
                    && self.copied(high).into_iter().any(|value| {
                        let masked = self.masked_value(value, &mut FxHashMap::default());
                        masked == Some(Masked::Cut) && masks(value)
                    })
            })
    }

    /// Whether `value` is made of nothing but upper halves the low one is made of too, as
    /// where the lanes of a vector are summed.
    fn of_uppers(&self, value: RegisterIndex, low: &RegisterSet) -> bool {
        let mut seen = FxHashSet::default();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            if low.contains(value) {
                if self.part_of(value) == Some(0) {
                    return false;
                }
                continue;
            }
            match self.made.get(value) {
                Some(Made::Computed(expr)) if !vlk_ir::ir::visit::reads_memory(expr) => {
                    vlk_ir::ir::visit::for_each_expr_read(expr, &mut |value| pending.push(value));
                }
                _ => return false,
            }
        }
        true
    }

    /// The bits of the low half that the function may return: of a float it computes last
    /// only those.
    pub(super) fn returned_bits(&self) -> u64 {
        let keeps_rest = |value: &RegisterIndex| {
            matches!(self.made.get(*value), Some(Made::Computed(Expr::Bin { op: BinOp::Or, lhs, rhs, .. }))
            if [lhs, rhs].into_iter().any(|side| {
                matches!(side.as_ref(), Expr::Bin { op: BinOp::And, rhs, .. }
                    if matches!(**rhs, Expr::Const(0xffff_ffff_0000_0000, _)))
            }))
        };
        let mut lows = self
            .returned(0..1)
            .flat_map(|low| self.copied(low))
            .peekable();
        if self.ssa.ir.isa == Isa::X86_64
            && lows.peek().is_some()
            && lows.all(|low| keeps_rest(&low))
        {
            u64::from(u32::MAX)
        } else {
            u64::MAX
        }
    }

    /// The operands of φ-functions that may be what is left in the register where a path has no
    /// value, each after the value of the φ-function: what one callee returned, joined with a
    /// value from elsewhere, or what a caller passed, where it is then only moved. That it
    /// goes to one of the registers `returned` of those a return lists is more than a move.
    pub(super) fn left_over(
        &self,
        program: &Program,
        returned: std::ops::Range<usize>,
    ) -> FxHashSet<(RegisterIndex, RegisterIndex)> {
        #[derive(Clone, Copy, PartialEq)]
        enum From {
            Callee(Option<u64>),
            Caller(RegisterIndex),
            Others,
        }
        let mut from = RegisterMap::for_values(self.ssa.origin.len());
        for (value, register) in self.entered.iter() {
            if upper(self.ssa.ir.isa, *register) {
                from.insert(value, From::Caller(*register));
            }
        }
        for stmt in self
            .ssa
            .ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
        {
            let callee = From::Callee(crate::lift::called(program.image(), stmt));
            for output in stmt.call_outputs() {
                from.insert(output.dest.index, callee);
            }
        }
        let phis = || self.ssa.phis.iter().flatten();
        let copies = || {
            self.made.iter().filter_map(|(value, made)| match made {
                Made::Computed(Expr::Reg { index, .. }) => Some((value, *index)),
                _ => None,
            })
        };
        let mut readers: RegisterMap<Vec<RegisterIndex>> = RegisterMap::default();
        for (value, source) in phis()
            .flat_map(|phi| phi.args.iter().map(|arg| (phi.value, *arg)))
            .chain(copies())
        {
            readers.or_default(source).push(value);
            let copies = matches!(
                self.made.get(source),
                Some(Made::Joined(_) | Made::Computed(Expr::Reg { .. }))
            );
            if !copies {
                from.or_insert_with(source, || From::Others);
            }
        }
        let mut pending: Vec<RegisterIndex> = from.iter().map(|(value, _)| value).collect();
        while let Some(source) = pending.pop() {
            let Some(&reached) = from.get(source) else {
                continue;
            };
            for value in readers.get(source).into_iter().flatten() {
                let known = from.get(*value).copied();
                let joined = match known {
                    Some(known) if known != reached => From::Others,
                    _ => reached,
                };
                if known != Some(joined) {
                    from.insert(*value, joined);
                    pending.push(*value);
                }
            }
        }
        let one = |value: &RegisterIndex| !matches!(from.get(*value), None | Some(From::Others));
        let worked_on = self.worked_on(returned);
        phis()
            .filter(|phi| !one(&phi.value))
            .flat_map(|phi| phi.args.iter().map(|arg| (phi.value, *arg)))
            .filter(|(value, arg)| match from.get(*arg) {
                Some(From::Callee(_)) => true,
                Some(From::Caller(_)) => !worked_on.contains(*value),
                _ => false,
            })
            .collect()
    }

    /// The values that an operation, or one of the registers `returned` of those a return
    /// lists, has the bits of.
    fn worked_on(&self, returned: std::ops::Range<usize>) -> RegisterSet {
        let mut pending: Vec<RegisterIndex> = self.returned(returned).collect();
        for stmt in self
            .ssa
            .ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
        {
            if matches!(stmt.kind, StmtKind::Ret { .. } | StmtKind::Call(_)) {
                continue;
            }
            for operand in stmt.operands() {
                if !matches!(operand, Expr::Reg { .. }) && self.kept(operand).is_none() {
                    vlk_ir::ir::visit::for_each_expr_read(operand, &mut |value| {
                        pending.push(value);
                    });
                }
            }
        }
        let mut found = RegisterSet::default();
        while let Some(value) = pending.pop() {
            if !found.insert(value) {
                continue;
            }
            match self.made.get(value) {
                Some(Made::Joined(args)) => pending.extend(*args),
                Some(Made::Computed(expr)) => {
                    let kept = self.kept(expr);
                    pending.extend(kept.into_iter().flat_map(|(values, _)| values));
                }
                Some(Made::Returned(_)) | None => {}
            }
        }
        found
    }

    /// Whether `low` is loaded from past where `high` is.
    fn loads_past(&self, low: RegisterIndex, high: RegisterIndex) -> bool {
        let loaded = |value: RegisterIndex| match self.made.get(value) {
            Some(Made::Computed(Expr::Load { addr, .. })) => {
                Some(vlk_ir::ir::memory::split_offset(addr))
            }
            _ => None,
        };
        matches!((loaded(low), loaded(high)), (Some((base, low)), Some((other, high)))
            if base == other && low > high)
    }

    /// Whether `value`, an upper half, is made of what no scalar is made of: more than the
    /// lanes of 32 bits of what the function was entered with, which are those of two floats
    /// in a low half as well, or what `low`, the values the low half is made of, are too.
    fn whole(&self, value: RegisterIndex, low: &[&Expr]) -> bool {
        let mut seen = FxHashSet::default();
        // Each with whether an operation reads it.
        let mut pending = vec![(value, false)];
        while let Some((value, operand)) = pending.pop() {
            if !seen.insert((value, operand)) {
                continue;
            }
            if let Some(Made::Computed(expr)) = self.made.get(value)
                && self.shows_whole(expr, operand, low, &mut pending)
            {
                return true;
            }
        }
        false
    }

    fn shows_whole(
        &self,
        expr: &Expr,
        operand: bool,
        low: &[&Expr],
        further: &mut Vec<(RegisterIndex, bool)>,
    ) -> bool {
        let mut any = |exprs: &[&Expr], operand: bool| {
            let mut exprs = exprs.iter();
            exprs.any(|expr| self.shows_whole(expr, operand, low, further))
        };
        match expr {
            Expr::Const(..) => false,
            Expr::Reg { index, .. } => {
                let register = self.ssa.register_of(*index);
                if part(register) == Some(1) || register >= TEMP_BASE {
                    further.push((*index, operand));
                    return false;
                }
                // Of a scalar put in each lane for an operation both halves are the same.
                !operand
            }
            Expr::Load { addr, .. } => {
                !(operand && matches!(**addr, Expr::Const(..))) && !low.contains(&expr)
            }
            // The upper lanes of low halves, and the signs that choose.
            Expr::Apply {
                op: Operation::InterleaveHigh(32) | Operation::Undefined,
                ..
            } => false,
            Expr::Apply {
                op: Operation::Lanes(LaneOp::ShiftRightSigned, bits),
                args,
            } if matches!(args[1], Expr::Const(by, _) if by + 1 == u64::from(*bits)) => {
                any(&[&args[0]], true)
            }
            Expr::Bin {
                op: BinOp::Shr,
                lhs,
                ..
            } if matches!(**lhs, Expr::Reg { index, .. } if self.part_of(index) == Some(0)) => {
                false
            }
            // Two floats or integers of a low half converted.
            Expr::Apply {
                op: Operation::FloatConvert { .. } | Operation::IntToFloat { .. },
                args,
            } => any(&[&args[0]], true),
            Expr::Apply { op, args } => {
                !of_singles(*op) || any(&args.iter().collect::<Vec<_>>(), true)
            }
            // Parts put together, or one of them.
            Expr::Bin {
                op: BinOp::Or | BinOp::Shl | BinOp::Shr,
                lhs,
                rhs,
                ..
            } => any(&[lhs, rhs], operand),
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(**rhs, Expr::Const(..)) => any(&[lhs], operand),
            _ => any(&children(expr).into_iter().collect::<Vec<_>>(), true),
        }
    }

    /// Whether the function makes a value for nothing but its return in one of the registers
    /// each return lists at `scalars`.
    fn makes_beside(&self, scalars: std::ops::Range<usize>) -> bool {
        let otherwise = self.observed(0..scalars.start);
        // What a register the convention gives no meaning held, or a slot of the frame.
        let popped = |value: &RegisterIndex| {
            let arguments = self.ssa.ir.declaration.convention.arguments();
            let scratch = |register: &RegisterIndex| {
                part(*register).is_none() && !arguments.contains(register)
            };
            self.ssa.register_of(*value) >= VARIABLE_BASE
                || self.entered.get(*value).is_some_and(scratch)
        };
        let mut seen = FxHashSet::default();
        let mut pending: Vec<RegisterIndex> = self.returned(scalars).collect();
        while let Some(value) = pending.pop() {
            if !seen.insert(value) || otherwise.contains(value) {
                continue;
            }
            match self.made.get(value) {
                Some(Made::Joined(args)) => pending.extend(*args),
                Some(Made::Computed(Expr::Apply {
                    op: Operation::Undefined,
                    ..
                })) => {}
                Some(Made::Computed(Expr::Reg { index, .. })) if popped(index) => {
                    pending.push(*index);
                }
                Some(Made::Computed(_)) if !self.constant(value) => return true,
                _ => {}
            }
        }
        false
    }

    /// How `expr` masks values from arguments and memory; none where it does more.
    fn masked(
        &self,
        expr: &Expr,
        seen: &mut FxHashMap<RegisterIndex, Option<Masked>>,
    ) -> Option<Masked> {
        match expr {
            Expr::Const(..) => Some(Masked::Constant),
            Expr::Reg { index, .. } => self.masked_value(*index, seen),
            Expr::Load { addr, .. } if matches!(**addr, Expr::Const(..)) => Some(Masked::Constant),
            Expr::Load { .. } => Some(Masked::Whole),
            // One lane of 32 bits in both.
            Expr::Bin {
                op: BinOp::Mul,
                lhs,
                rhs,
                ..
            } if matches!(**rhs, Expr::Const(0x1_0000_0001, _)) => self
                .masked(lhs, seen)
                .filter(|masked| *masked == Masked::Constant),
            Expr::Bin {
                op: op @ (BinOp::And | BinOp::Or | BinOp::Xor),
                lhs,
                rhs,
                ..
            } => {
                let (one, other) = (self.masked(lhs, seen)?, self.masked(rhs, seen)?);
                let whole = |expr: &Expr| matches!(expr, Expr::Const(u64::MAX, _));
                Some(match (one, other) {
                    // Which bits of two scalars, as of one and the sign of another.
                    (Masked::Mixed, Masked::Constant) | (Masked::Constant, Masked::Mixed) => {
                        Masked::Cut
                    }
                    (Masked::Mixed, _) | (_, Masked::Mixed) | (Masked::Whole, Masked::Whole) => {
                        Masked::Mixed
                    }
                    (Masked::Constant, Masked::Constant) => Masked::Constant,
                    (Masked::Whole, Masked::Constant) | (Masked::Constant, Masked::Whole)
                        if *op == BinOp::Xor && (whole(lhs) || whole(rhs)) =>
                    {
                        Masked::Whole
                    }
                    _ => Masked::Cut,
                })
            }
            Expr::Bin {
                op: BinOp::Shl | BinOp::Shr,
                lhs,
                ..
            } => self
                .masked(lhs, seen)
                .filter(|masked| *masked == Masked::Constant),
            _ => None,
        }
    }

    fn masked_value(
        &self,
        value: RegisterIndex,
        seen: &mut FxHashMap<RegisterIndex, Option<Masked>>,
    ) -> Option<Masked> {
        const MOST: usize = 256;
        if let Some(known) = seen.get(&value) {
            return *known;
        }
        if seen.len() == MOST {
            return None;
        }
        // Around a loop it adds nothing.
        seen.insert(value, Some(Masked::Constant));
        let masked = match self.made.get(value) {
            Some(Made::Computed(expr)) => self.masked(expr, seen),
            Some(Made::Joined(args)) => {
                let mut found = Some(Masked::Constant);
                for arg in *args {
                    found = match (found, self.masked_value(*arg, seen)) {
                        (Some(one), Some(other)) if one == other => Some(one),
                        (Some(Masked::Mixed), Some(_)) | (Some(_), Some(Masked::Mixed)) => {
                            Some(Masked::Mixed)
                        }
                        (Some(Masked::Constant), Some(other))
                        | (Some(other), Some(Masked::Constant)) => Some(other),
                        (Some(_), Some(_)) => Some(Masked::Cut),
                        _ => None,
                    };
                }
                found
            }
            Some(Made::Returned(_)) => None,
            None => Some(Masked::Whole),
        };
        seen.insert(value, masked);
        masked
    }

    /// Whether each of the halves `at` those a return lists is two values from arguments or
    /// memory masked with each other and nothing else, which only a vector is: a scalar is
    /// masked with a constant or by a comparison.
    fn masks_whole(&self) -> bool {
        let mut returned = self.returned(0..2).peekable();
        returned.peek().is_some()
            && returned.all(|value| {
                self.masked_value(value, &mut FxHashMap::default()) == Some(Masked::Mixed)
            })
    }

    /// What the function tells of the upper half of its result, which each return lists after
    /// the low one: whether it is `used` by its callers comes first. The registers of the
    /// other results are at `scalars`, with the integer first.
    pub(super) fn upper_half(
        &self,
        scalars: std::ops::Range<usize>,
        used: impl FnOnce() -> Option<bool>,
        constant: &dyn Fn(u64, u8) -> Option<u64>,
    ) -> Shown {
        let highs: Vec<_> = self
            .returned(1..2)
            .flat_map(|high| self.origins(high))
            .collect();
        let set = |(_, origin): &(RegisterIndex, Origin<'_>)| match origin {
            Origin::Made(_) | Origin::Called | Origin::Constant => true,
            Origin::Entry(register) => *register != HIGH || self.arguments.contains(&LOW),
            Origin::Unset => false,
        };
        if !highs.iter().all(set) {
            return Shown::Nothing;
        }
        match used() {
            Some(true) => return Shown::Vector,
            Some(false) => return Shown::Nothing,
            None => {}
        }
        let mut highs: Vec<(RegisterIndex, bool)> = highs
            .into_iter()
            .filter_map(|(value, origin)| match origin {
                Origin::Made(called) => Some((value, called.is_some())),
                _ => None,
            })
            .collect();
        highs.sort_unstable();
        highs.dedup();
        if self.makes_beside(scalars) {
            return Shown::Nothing;
        }
        if self.masks_whole() || self.masked_unlike_scalars(constant) {
            return Shown::Vector;
        }
        highs.retain(|(value, _)| {
            matches!(
                self.made.get(*value),
                Some(Made::Computed(Expr::Load { .. }))
            ) || !matches!(
                self.masked_value(*value, &mut FxHashMap::default()),
                Some(Masked::Constant | Masked::Cut)
            )
        });
        let lows: Vec<RegisterIndex> = self
            .returned(0..1)
            .flat_map(|low| self.copied(low))
            .collect();
        // What another half or an effect is made of is no sign of a result.
        let behind = self.behind(lows.clone());
        let definition = |value: RegisterIndex| match self.made.get(value) {
            Some(Made::Computed(expr)) => Some(*expr),
            _ => None,
        };
        let made: Vec<&Expr> = behind
            .iter()
            .filter(|value| !lows.contains(value))
            .filter_map(definition)
            .collect();
        let served = |value: &RegisterIndex| self.used.contains(*value);
        highs.retain(|(high, _)| {
            (!behind.contains(*high) || lows.contains(high) && !self.moved(*high))
                && !served(high)
                && definition(*high).is_none_or(|expr| !made.iter().any(|low| alike(expr, low)))
        });
        if highs.is_empty() || lows.iter().any(served) {
            return Shown::Nothing;
        }
        let vector = highs.iter().any(|&(high, called)| {
            if called {
                return true;
            }
            let copied = self.copied(high);
            let at = self.placed.get(high);
            // An instruction that leaves the low half alone serves the upper one. Another
            // makes both, and is the last to make the low one.
            let beside = self
                .placed
                .iter()
                .filter(|(value, place)| Some(*place) == at && self.part_of(*value) == Some(0));
            let mut beside = beside.peekable();
            let last = beside.peek().is_none() || beside.any(|(value, _)| lows.contains(&value));
            let twice = |low: &RegisterIndex| {
                let made = definition(*low).zip(definition(high));
                copied.contains(low) || made.is_some_and(|(low, high)| alike(low, high))
            };
            last && !lows.iter().any(twice)
                && !self.of_uppers(high, &behind)
                && !lows.iter().any(|low| self.loads_past(*low, high))
                && !lows.iter().any(|low| self.moved(*low))
                && self.whole(high, &made)
        });
        if vector { Shown::Vector } else { Shown::Open }
    }

    /// Whether `value`, the low half of a register, is a single put into it with nothing the
    /// function made in the 32 bits above, which the instruction kept.
    fn single(&self, value: RegisterIndex) -> bool {
        let mut seen = FxHashSet::default();
        // Each with whether a single was put into it.
        let mut pending = vec![(value, false)];
        while let Some((value, put)) = pending.pop() {
            if !seen.insert((value, put)) {
                continue;
            }
            let scalar = match self.made.get(value) {
                None => put && self.entered.get(value).is_some(),
                Some(Made::Returned(_)) => false,
                Some(Made::Joined(args)) => {
                    pending.extend(args.iter().map(|value| (*value, put)));
                    true
                }
                Some(Made::Computed(Expr::Reg { index, width: 64 })) => {
                    pending.push((*index, put));
                    true
                }
                Some(Made::Computed(expr)) => match kept_above(expr) {
                    Some(index) => {
                        pending.push((index, true));
                        true
                    }
                    None => match expr {
                        Expr::Load { width, .. } => *width == 4,
                        Expr::Const(value, _) => *value == 0,
                        Expr::Apply { op, .. } => op
                            .result_precision()
                            .is_some_and(|precision| put || precision == Precision::Single),
                        _ => false,
                    },
                },
            };
            if !scalar {
                return false;
            }
        }
        true
    }

    /// The type of the vector passed in `slots`, whose values are listed; none of a scalar.
    /// The call passes `next` in the low half of the next register.
    fn passed(
        &self,
        slots: Vec<RegisterIndex>,
        next: Option<RegisterIndex>,
        constant: &dyn Fn(u64, u8) -> Option<u64>,
    ) -> Result<Option<CType>, Undecided> {
        let vector = Some(CType::vector(16));
        let aarch64 = self.ssa.ir.isa == Isa::AArch64;
        if !aarch64 {
            let wide = self.wide_result(0, &slots, &|_| false, &|_| true);
            if wide.is_some() {
                return Ok(wide);
            }
        }
        let highs = || self.returned(1..2).flat_map(|high| self.origins(high));
        if highs().any(|(_, origin)| matches!(origin, Origin::Unset)) {
            return Ok(None);
        }
        let made: Vec<RegisterIndex> = highs()
            .filter(|(_, origin)| matches!(origin, Origin::Made(_)))
            .map(|(value, _)| value)
            .collect();
        // Both lanes of a vector may be passed, each as a scalar.
        let mut next = next.into_iter().flat_map(|next| self.origins(next));
        if next.any(|(value, _)| made.contains(&value)) {
            return Err(Undecided);
        }
        if aarch64 {
            // An instruction on a scalar clears the upper half, but the lowest lane of a
            // vector that serves otherwise is a scalar as well.
            if made.iter().any(|value| self.used.contains(*value)) {
                return Err(Undecided);
            }
            return Ok(vector.filter(|_| !made.is_empty()));
        }
        match self.upper_half(0..0, || None, constant) {
            Shown::Vector => Ok(vector),
            Shown::Open => Err(Undecided),
            Shown::Nothing => Ok(None),
        }
    }

    /// The registers of the arguments whose upper half the one of the result is made of.
    pub(super) fn upper_arguments(&self) -> Vec<RegisterIndex> {
        let behind = self.behind(self.returned(1..2).collect());
        let entered = |low: &RegisterIndex| {
            let value = self.ssa.entry.get(&(low + 1));
            value.is_some_and(|value| behind.contains(*value))
        };
        self.arguments.iter().copied().filter(entered).collect()
    }
}

/// Whether the expressions give the same, but for the order of two operands.
fn alike(one: &Expr, other: &Expr) -> bool {
    one == other
        || matches!((one, other), (
            Expr::Apply { op: op @ (Operation::FloatAdd(_) | Operation::FloatMul(_)), args: one },
            Expr::Apply { op: same, args: other },
        ) if op == same && one[0] == other[1] && one[1] == other[0])
}

fn of_singles(op: Operation) -> bool {
    match op {
        Operation::FloatAdd(precision)
        | Operation::FloatSub(precision)
        | Operation::FloatMul(precision)
        | Operation::FloatDiv(precision)
        | Operation::FloatSqrt(precision)
        | Operation::FloatNegate(precision)
        | Operation::FloatNegateNumber(precision)
        | Operation::FloatAbs(precision)
        | Operation::FloatMulAdd(precision)
        | Operation::FloatEqual(precision)
        | Operation::FloatLess(precision)
        | Operation::FloatLessEqual(precision)
        | Operation::FloatUnordered(precision)
        | Operation::FloatRound(precision, _)
        | Operation::FloatExtreme { precision, .. }
        | Operation::FloatChoice { precision, .. } => precision == Precision::Single,
        _ => false,
    }
}
