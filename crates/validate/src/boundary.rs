//! What a function's callers may see of its registers where it returns, found in the code as
//! it was lifted: the registers it does not give back as it found them, and what its callers
//! read of the results of their calls.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use vlk_arch::arch::RegisterIndex;

use crate::product::slots;
use crate::product::walk::{self, Graph, Way};
use vlk_ir::ir::cfg::{Cfg, backward};
use vlk_ir::ir::{
    BinOp, Block, Call, EXCEPTION, Expr, FunctionIr, Operation, SELECTOR, Select, Stmt, StmtKind,
    TEMP_BASE,
};
use vlk_types::types::Convention;

/// Whether a register the convention has the function keep, or the stack pointer, comes back
/// with the value it entered with.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Return {
    Changed,
    /// It may hold that value, which the walk does not follow.
    Unfollowed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Base {
    /// What the register had on entry.
    Register(RegisterIndex),
    /// The stack pointer on entry plus an offset, rounded down by a mask.
    Aligned(i64, u64),
    /// What the statement at a place of a block set the stack pointer to, from memory or
    /// a register a call wrote.
    Set(usize, usize),
}

/// The low `bits` of `base` plus `offset`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Entry {
    base: Base,
    offset: i64,
    bits: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Held {
    Entry(Entry),
    Constant(u64),
    Other,
    /// Made from an address in the frame, or one of several there.
    Moved(Return),
    Unknown,
}

impl Held {
    /// What holds where one path leaves `self` and another `other`.
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Moved(a), Self::Moved(b)) => Self::Moved(a.max(b)),
            (Self::Moved(_), _) => self,
            (_, Self::Moved(_)) => other,
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Entry(a), Self::Entry(b)) if (a.base, a.offset) == (b.base, b.offset) => {
                Self::Entry(Entry {
                    bits: a.bits.min(b.bits),
                    ..a
                })
            }
            (Self::Entry(_), Self::Entry(_)) => Self::Moved(Return::Changed),
            (Self::Constant(a), Self::Constant(b)) if a == b => self,
            _ => Self::Other,
        }
    }

    /// The low `bits` of it.
    fn narrowed(self, bits: u32) -> Self {
        match self {
            Self::Entry(entry) => Self::Entry(Entry {
                bits: entry.bits.min(bits),
                ..entry
            }),
            Self::Constant(value) if bits < 64 => Self::Constant(value & ((1 << bits) - 1)),
            other => other,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct State {
    /// A register not listed holds what it entered with.
    registers: BTreeMap<RegisterIndex, Held>,
    /// The stores to the frame, by their distance from what gives its addresses.
    slots: BTreeMap<(Base, i64), (u8, Held)>,
}

impl State {
    fn register(&self, register: RegisterIndex) -> Held {
        self.registers.get(&register).copied().unwrap_or({
            Held::Entry(Entry {
                base: Base::Register(register),
                offset: 0,
                bits: 64,
            })
        })
    }

    fn joined(&self, other: &Self) -> Self {
        let registers: BTreeSet<RegisterIndex> = self
            .registers
            .keys()
            .chain(other.registers.keys())
            .copied()
            .collect();
        Self {
            registers: registers
                .into_iter()
                .map(|register| {
                    let held = self.register(register).join(other.register(register));
                    (register, held)
                })
                .collect(),
            slots: self
                .slots
                .iter()
                .filter_map(|(at, (width, held))| {
                    let (other_width, other) = other.slots.get(at)?;
                    (width == other_width).then(|| (*at, (*width, held.join(*other))))
                })
                .collect(),
        }
    }
}

/// What the callers of a function may see of its registers.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Returned {
    /// The registers it does not give back.
    pub left: BTreeMap<RegisterIndex, Return>,
    /// Whether a store through an address the walk does not follow, or a call, comes while
    /// a slot of the frame holds what a register entered with.
    pub addressed_saves: bool,
    /// The instructions that set the stack pointer from memory to where it is taken to come
    /// back, with how far from its value on entry that is.
    pub own_return: BTreeMap<u64, i64>,
}

struct Walk<'a> {
    ir: &'a FunctionIr,
    sp: RegisterIndex,
    pointer: u32,
    clobbered: BTreeSet<RegisterIndex>,
    addressed_saves: std::cell::Cell<bool>,
    /// How far from the stack pointer on entry each place sets it that a return follows.
    placed: BTreeMap<(usize, usize), i64>,
    /// The state each block that returns does so with.
    returns: BTreeMap<usize, State>,
}

impl Walk<'_> {
    /// Notes that a statement may write to any slot of `state`.
    fn reach_slots(&self, state: &State) {
        let saved = state.slots.values().any(|(_, held)| {
            matches!(held, Held::Entry(Entry { base: Base::Register(register), .. })
                if !self.clobbered.contains(register))
        });
        self.addressed_saves
            .set(self.addressed_saves.get() || saved);
    }

    fn slot(&self, addr: &Expr, state: &State) -> Option<(Base, i64)> {
        match self.value(addr, state) {
            Held::Entry(entry) if entry.bits >= self.pointer => match entry.base {
                Base::Register(register) if register != self.sp => None,
                base => Some((base, entry.offset)),
            },
            _ => None,
        }
    }

    /// Where `mask` rounds the place `offset` past the stack pointer on entry down to, where
    /// the alignment on entry tells.
    fn rounded(&self, offset: i64, mask: u64) -> Option<i64> {
        let known = self.ir.frame.entry_alignment?;
        let unused = 64 - self.pointer;
        let multiple = (mask << unused).wrapping_neg() >> unused;
        let past = known.residue.wrapping_add_signed(offset) & multiple.wrapping_sub(1);
        (multiple.is_power_of_two() && multiple <= known.modulus)
            .then(|| offset.wrapping_sub_unsigned(past))
    }

    fn value(&self, expr: &Expr, state: &State) -> Held {
        match expr {
            Expr::Reg { index, width } => state.register(*index).narrowed(u32::from(*width)),
            Expr::Const(value, _) => Held::Constant(*value),
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                width,
                lhs,
                rhs,
            } => {
                let (entry, by) = match (self.value(lhs, state), self.value(rhs, state)) {
                    (Held::Entry(entry), Held::Constant(by)) => (entry, by),
                    (Held::Constant(by), Held::Entry(entry)) if *op == BinOp::Add => (entry, by),
                    (Held::Constant(a), Held::Constant(b)) => {
                        let value = if *op == BinOp::Add {
                            a.wrapping_add(b)
                        } else {
                            a.wrapping_sub(b)
                        };
                        return Held::Constant(value).narrowed(u32::from(*width));
                    }
                    _ => return self.computed(expr, state),
                };
                let by = if self.pointer == 32 {
                    i64::from(by as i32)
                } else {
                    by as i64
                };
                Held::Entry(Entry {
                    offset: if *op == BinOp::Add {
                        entry.offset.wrapping_add(by)
                    } else {
                        entry.offset.wrapping_sub(by)
                    },
                    ..entry
                })
                .narrowed(u32::from(*width))
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
                self.value(lhs, state).narrowed(32)
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if let (Expr::Const(mask, _), Held::Entry(entry)) =
                (rhs.as_ref(), self.value(lhs, state))
                && entry.base == Base::Register(self.sp) =>
            {
                if let Some(offset) = self.rounded(entry.offset, *mask) {
                    return Held::Entry(Entry { offset, ..entry });
                }
                Held::Entry(Entry {
                    base: Base::Aligned(entry.offset, *mask),
                    offset: 0,
                    ..entry
                })
            }
            Expr::SignExtend { value, width } => {
                let bits = u32::from(*width) * 8;
                match self.value(value, state).narrowed(bits) {
                    Held::Constant(value) => {
                        let above = 64_u32.saturating_sub(bits);
                        Held::Constant(((value << above).cast_signed() >> above).cast_unsigned())
                    }
                    held => held,
                }
            }
            Expr::Load { addr, width, .. } => match self.slot(addr, state) {
                Some(at) => match state.slots.get(&at) {
                    Some((stored, held)) if width <= stored && !self.ir.big_endian => {
                        held.narrowed(u32::from(*width) * 8)
                    }
                    Some((stored, held)) if width == stored => *held,
                    _ => Held::Unknown,
                },
                None => self.computed(expr, state),
            },
            _ => self.computed(expr, state),
        }
    }

    /// Another value than any register entered with, unless what it is computed from may be
    /// one the function keeps.
    fn computed(&self, expr: &Expr, state: &State) -> Held {
        let loaded = matches!(expr, Expr::Load { .. });
        vlk_ir::ir::visit::children(expr)
            .into_iter()
            .map(|child| match self.value(child, state) {
                Held::Moved(_) if loaded => Held::Unknown,
                Held::Entry(_) if loaded => Held::Other,
                Held::Entry(Entry { base, .. }) => match base {
                    Base::Register(register) if register != self.sp => {
                        if self.clobbered.contains(&register) {
                            Held::Other
                        } else {
                            Held::Unknown
                        }
                    }
                    _ => Held::Moved(Return::Unfollowed),
                },
                held => held,
            })
            .fold(Held::Other, Held::join)
    }

    /// What the stack pointer holds after the statement at `place` sets it to `held`: a
    /// value from memory, or from a register a call wrote, is where a return finds the
    /// address it goes back to.
    fn stack(&self, held: Held, place: (usize, usize)) -> Held {
        if !matches!(held, Held::Constant(_) | Held::Other | Held::Unknown) {
            return held;
        }
        let (base, offset) = match self.placed.get(&place) {
            Some(offset) => (Base::Register(self.sp), *offset),
            None => (Base::Set(place.0, place.1), 0),
        };
        Held::Entry(Entry {
            base,
            offset,
            bits: 64,
        })
    }

    fn apply(&self, stmt: &Stmt, place: (usize, usize), state: &mut State) {
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => {
                let held = self.value(value, state).narrowed(u32::from(dest.width));
                let held = if dest.index == self.sp {
                    self.stack(held, place)
                } else {
                    held
                };
                state.registers.insert(dest.index, held);
            }
            Stmt {
                kind: StmtKind::Store {
                    addr, value, width, ..
                },
                ..
            } => {
                let Some(at) = self.slot(addr, state) else {
                    self.reach_slots(state);
                    return;
                };
                let held = self.value(value, state).narrowed(u32::from(*width) * 8);
                let end = at.1.saturating_add(i64::from(*width));
                state.slots.retain(|&(base, other), (width, _)| {
                    base != at.0 || end <= other || other.saturating_add(i64::from(*width)) <= at.1
                });
                state.slots.insert(at, (*width, held));
            }
            Stmt {
                kind: StmtKind::Call(_),
                ..
            } => {
                self.reach_slots(state);
                for register in stmt
                    .call_clobbers()
                    .into_iter()
                    .chain(stmt.call_outputs().iter().map(|output| output.dest.index))
                {
                    state.registers.insert(register, Held::Other);
                }
            }
            Stmt {
                kind: StmtKind::Unsupported { writes: None, .. },
                ..
            } => {
                for register in 0..TEMP_BASE {
                    state.registers.insert(register, Held::Unknown);
                }
            }
            other => {
                for register in vlk_ir::ir::visit::statement_writes(other) {
                    state.registers.insert(register, Held::Other);
                }
            }
        }
    }
}

impl walk::Walk for Walk<'_> {
    type State = State;
    type Stop = Infallible;

    fn step(
        &mut self,
        state: &mut State,
        at: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Infallible> {
        if matches!(&stmt.kind, StmtKind::Ret { .. }) {
            self.returns.insert(at.0, state.clone());
        }
        self.apply(stmt, at, state);
        Ok(Way::On)
    }

    fn join(&self, known: &State, other: &State) -> Result<State, Infallible> {
        Ok(known.joined(other))
    }

    /// A jump through a table goes to an entry of it: the default the lift gives it is where
    /// the branch before it goes past the table. WebAssembly's own takes its default.
    fn takes(&self, stmt: &Stmt, target: u64) -> bool {
        match &stmt.kind {
            StmtKind::Switch { cases, .. }
                if self.ir.declaration.convention != Convention::Wasm =>
            {
                cases.iter().any(|(_, case)| *case == target)
            }
            _ => true,
        }
    }

    fn unwind(&self, before: &State, _: &State, call: &Stmt) -> State {
        let mut thrown = before.clone();
        for register in call
            .call_clobbers()
            .into_iter()
            .chain([EXCEPTION, SELECTOR])
        {
            thrown.registers.insert(register, Held::Other);
        }
        if let Some(call) = call.call()
            && let Held::Entry(entry) = thrown
                .registers
                .entry(self.sp)
                .or_insert(before.register(self.sp))
        {
            entry.offset = entry.offset.wrapping_add(call.pushed_args as i64);
        }
        thrown
    }
}

/// The registers besides the stack pointer that `convention` has a function keep for its
/// caller, as the documents of each ABI list them: this is no complement of
/// [`Convention::clobbered`], which the passes use, so that a mistake there shows. The
/// global and thread pointers and Go's xmm15, which hold one value throughout an image,
/// are left out.
#[expect(
    clippy::single_range_in_vec_init,
    reason = "Some conventions keep one run of registers."
)]
pub fn preserved(convention: Convention) -> Vec<RegisterIndex> {
    let parts: &[std::ops::RangeInclusive<RegisterIndex>] = match convention {
        // rbx, rbp and r12 to r15.
        Convention::SysV => &[3..=3, 5..=5, 12..=15],
        // And rsi, rdi and xmm6 to xmm15.
        Convention::Win64 => &[3..=3, 5..=7, 12..=15, 30..=49],
        // ebx, ebp, esi and edi.
        Convention::Cdecl
        | Convention::Stdcall
        | Convention::Fastcall
        | Convention::Thiscall
        | Convention::Regparm => &[3..=3, 5..=7],
        // rbp, and r14, which holds the goroutine.
        Convention::GoAmd64 => &[5..=5, 14..=14],
        Convention::GoAbi0 => &[5..=5],
        // Every general register but r11.
        Convention::GoWriteBarrier => &[0..=3, 5..=10, 12..=15],
        // x19 to x29, and the low halves of v8 to v15.
        Convention::Aapcs64 | Convention::AppleArm64 | Convention::WindowsArm64 => &[
            19..=29,
            48..=48,
            50..=50,
            52..=52,
            54..=54,
            56..=56,
            58..=58,
            60..=60,
            62..=62,
        ],
        // The goroutine in x28 and the frame pointer.
        Convention::GoArm64 | Convention::GoAbi0Arm64 => &[28..=29],
        // Every general register but x25, x27 and x30, and x16 and x17, which the
        // linker's veneers may change at any call.
        Convention::GoWriteBarrierArm64 => &[0..=15, 18..=24, 26..=26, 28..=29],
        // r4 to r11, and d8 to d15.
        Convention::Aapcs32 => &[4..=11, 72..=79],
        // Apple leaves r9 to the callee.
        Convention::AppleArm32 => &[4..=8, 10..=11, 72..=79],
        // s0 to s11, and fs0 to fs11.
        Convention::Lp64 | Convention::Ilp32 => &[15..=26, 40..=41, 50..=59],
        // s0 to s7 and fp, and f20 to f30.
        Convention::O32 => &[16..=23, 29..=29, 44..=49],
        // s0 to s7 and fp, and f24 to f31.
        Convention::N64 => &[16..=23, 29..=29, 58..=65],
        // r14 to r31, f14 to f31, cr2 to cr4, and v20 to v31.
        Convention::PowerPc | Convention::Elfv2 => &[11..=28, 50..=67, 76..=87, 172..=195],
        // A global alone is the module's: the stack pointer.
        Convention::Wasm => &[],
        // No function is entered by these.
        Convention::SyscallI386
        | Convention::SyscallX86
        | Convention::SyscallArm
        | Convention::SyscallMips
        | Convention::SyscallMips64
        | Convention::SyscallRiscv
        | Convention::SyscallPowerPc
        | Convention::SyscallPowerPc64 => &[],
    };
    parts.iter().cloned().flatten().collect()
}

/// The state each block that returns does so with.
fn returning(walk: &mut Walk) -> BTreeMap<usize, State> {
    walk.returns.clear();
    let ir = walk.ir;
    let index = vlk_ir::ir::cfg::index(&ir.code.blocks);
    let graph = Graph {
        blocks: &ir.code.blocks,
        landing_pads: &ir.code.landing_pads,
        index: &index,
    };
    let Ok(_) = walk::walk(walk, graph, (0, 0), State::default());
    std::mem::take(&mut walk.returns)
}

/// The registers of [`preserved`], and the stack pointer, that some return of `ir` leaves
/// with another value than they entered with, or with one not followed. No store through an
/// address the frame does not give is taken to reach the slots it keeps them in, and no
/// callee to write its caller's frame.
pub fn changed(ir: &FunctionIr) -> Returned {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut kept = preserved(ir.declaration.convention);
    kept.push(sp);
    let mut walk = Walk {
        ir,
        sp,
        pointer: u32::from(vlk_arch::arch::pointer_bits(ir.isa)),
        clobbered: ir.declaration.convention.clobbered().iter().collect(),
        addressed_saves: std::cell::Cell::new(false),
        placed: BTreeMap::new(),
        returns: BTreeMap::new(),
    };
    let mut found = BTreeMap::new();
    if ir.code.blocks.is_empty() {
        return Returned::default();
    }
    let returns = loop {
        let returns = returning(&mut walk);
        let mut placed: BTreeMap<(usize, usize), BTreeSet<i64>> = BTreeMap::new();
        for state in returns.values() {
            if let Held::Entry(entry) = state.register(sp)
                && let Base::Set(block, position) = entry.base
                && ir.code.blocks[block].stmts[position].at.is_some()
            {
                placed
                    .entry((block, position))
                    .or_default()
                    .insert(entry.offset.wrapping_neg());
            }
        }
        let known = walk.placed.len();
        walk.placed.extend(
            placed
                .into_iter()
                .filter(|(_, offsets)| offsets.len() == 1)
                .filter_map(|(place, offsets)| Some((place, offsets.into_iter().next()?))),
        );
        if walk.placed.len() == known {
            break returns;
        }
    };
    for state in returns.values() {
        for (&register, held) in &state.registers {
            if !kept.contains(&register) {
                continue;
            }
            // A 32-bit architecture's general registers are the first 32.
            let whole = if walk.pointer == 32 && register < 32 {
                32
            } else {
                64
            };
            let left = match held {
                Held::Entry(entry)
                    if entry.base == Base::Register(register) && entry.offset == 0 =>
                {
                    if entry.bits >= whole {
                        continue;
                    }
                    Return::Unfollowed
                }
                Held::Moved(left) => *left,
                Held::Unknown => Return::Unfollowed,
                Held::Entry(_) | Held::Constant(_) | Held::Other => Return::Changed,
            };
            let known = found.entry(register).or_insert(left);
            *known = left.min(*known);
        }
    }
    Returned {
        left: found,
        addressed_saves: walk.addressed_saves.get(),
        own_return: walk
            .placed
            .iter()
            .filter_map(|(&(block, position), &offset)| {
                Some((ir.code.blocks[block].stmts[position].at?, offset))
            })
            .collect(),
    }
}

/// Adds to `places` the register each place of the returns' values stands for, from returns
/// that still name the convention's result registers, or those it preserves in which a piece
/// of its callers leaves them a value.
pub fn result_places(ir: &FunctionIr, places: &mut Vec<Option<RegisterIndex>>) {
    let integers = ir.declaration.convention.integer_results();
    let floats = ir.declaration.convention.float_results();
    let clobbered = ir.declaration.convention.clobbered();
    for stmt in ir.code.blocks.iter().filter_map(|block| block.stmts.last()) {
        let StmtKind::Ret { value, .. } = &stmt.kind else {
            continue;
        };
        let values = returned_values(value);
        if places.len() < values.len() {
            places.resize(values.len(), None);
        }
        for (place, value) in places.iter_mut().zip(values) {
            if let Expr::Reg { index, .. } = value
                && (integers.iter().chain(floats).any(|result| result == index)
                    || *index < vlk_ir::ir::TEMP_BASE && !clobbered.contains(*index))
            {
                place.get_or_insert(*index);
            }
        }
    }
}

/// The values a return hands back, by place.
pub fn returned_values(value: &Expr) -> &[Expr] {
    match value {
        Expr::Apply {
            op: Operation::Results,
            args,
        } => args,
        value => std::slice::from_ref(value),
    }
}

/// The low bits read of a register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Read {
    pub bits: u32,
    /// Whether some read finds nothing but what calls leave there. Where a way on which the
    /// register was set meets the call's, the read may be of what the call only left over.
    pub sure: bool,
}

impl Read {
    pub fn join(&mut self, other: Self) {
        self.bits = self.bits.max(other.bits);
        self.sure |= other.sure;
    }
}

/// What is read of registers, by register.
pub type Wanted = BTreeMap<RegisterIndex, Read>;

fn want(wanted: &mut Wanted, register: RegisterIndex, read: Read) {
    if read.bits > 0 {
        wanted.entry(register).or_default().join(read);
    }
}

/// What computing the low `bits` of `expr` surely reads of registers. An operand of an
/// operation whose width does not say how much of it counts is read in its lowest bit.
fn operands(expr: &Expr, Read { bits, sure }: Read, pointer: u32, wanted: &mut Wanted) {
    let mut read = |expr: &Expr, bits| operands(expr, Read { bits, sure }, pointer, wanted);
    match expr {
        Expr::Reg { index, width } => {
            let bits = bits.min(u32::from(*width));
            want(wanted, *index, Read { bits, sure });
        }
        Expr::Const(..) => {}
        _ if bits == 0 => {}
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
            ..
        } => {
            let whole = u32::from(*width);
            match (op, rhs.as_ref()) {
                (BinOp::And, Expr::Const(mask, _)) => {
                    let kept = mask & vlk_ir::ir::semantics::mask(bits);
                    read(lhs, 64 - kept.leading_zeros())
                }
                (BinOp::Or, Expr::Const(mask, _)) => {
                    let kept = !mask & vlk_ir::ir::semantics::mask(bits);
                    read(lhs, 64 - kept.leading_zeros())
                }
                (BinOp::Mul, Expr::Const(by, _)) => {
                    read(lhs, bits.saturating_sub(by.trailing_zeros()));
                }
                (BinOp::Shl, Expr::Const(by, _)) => read(lhs, bits.saturating_sub(*by as u32 & 63)),
                (BinOp::Shr | BinOp::Sar, Expr::Const(by, _)) => {
                    read(lhs, whole.min(bits.saturating_add(*by as u32 & 63)));
                }
                (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor, _) => {
                    read(lhs, bits);
                    read(rhs, bits);
                }
                (BinOp::Shl | BinOp::Shr | BinOp::Sar, _) => {
                    read(lhs, 1);
                    read(rhs, 5);
                }
                _ => {
                    read(lhs, whole);
                    read(rhs, whole);
                }
            }
        }
        Expr::Load { addr, .. } => read(addr, pointer),
        Expr::SignExtend { value, width } => read(value, bits.min(u32::from(*width) * 8)),
        Expr::Select(select) => {
            let Select {
                width,
                lhs,
                rhs,
                then,
                els,
                ..
            } = &**select;
            let whole = u32::from(*width);
            read(lhs, whole);
            read(rhs, whole);
            read(then, bits);
            read(els, bits);
        }
        Expr::Apply {
            op: Operation::Undefined,
            ..
        } => {}
        Expr::Apply { args, .. } => {
            for arg in args {
                read(arg, 1);
            }
        }
    }
}

/// `blocks` with each select on what the only branch into its block tells by the value it
/// then gives: `bsf` keeps its destination where the source is zero, which code that
/// tested the source does not read.
fn decided(blocks: &[Block], predecessors: &vlk_ir::ir::cfg::Lists<usize>) -> Vec<Block> {
    let mut decided = blocks.to_vec();
    for (index, block) in decided.iter_mut().enumerate().skip(1) {
        let &[from] = &predecessors[index][..] else {
            continue;
        };
        let Some(StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            target,
        }) = blocks[from].stmts.last().map(|stmt| &stmt.kind)
        else {
            continue;
        };
        let cond = if *target == block.start {
            *cond
        } else if from + 1 == index {
            cond.invert()
        } else {
            continue;
        };
        if [lhs, rhs].into_iter().any(vlk_ir::ir::visit::reads_memory) {
            continue;
        }
        let mut compared = BTreeSet::new();
        crate::registers_read(lhs, &mut compared);
        crate::registers_read(rhs, &mut compared);
        for stmt in &mut block.stmts {
            for operand in stmt.operands_mut() {
                choose(operand, (cond, *width, lhs, rhs));
            }
            let mut written = false;
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                written |= compared.contains(&register);
            });
            if written {
                break;
            }
        }
    }
    for block in &mut decided {
        replaced(&mut block.stmts);
    }
    decided
}

/// Gives the value of each select by what the next statement to touch its register, a select
/// too, tells where it keeps that value: a `cmov` after `bsf` replaces the old destination.
fn replaced(stmts: &mut [Stmt]) {
    use vlk_ir::ir::visit::{
        reads_memory, reads_register, statement_reads_register, statement_writes_register,
    };
    for index in 0..stmts.len() {
        let (first, rest) = stmts.split_at_mut(index + 1);
        let StmtKind::Assign { dest, value, .. } = &mut first[index].kind else {
            continue;
        };
        let register = dest.index;
        let Some(next) = rest.iter().position(|stmt| {
            !matches!(stmt.kind, StmtKind::Assign { .. } | StmtKind::Store { .. })
                || statement_reads_register(stmt, register)
                || statement_writes_register(stmt, register)
        }) else {
            continue;
        };
        let StmtKind::Assign {
            dest: replacing,
            value: Expr::Select(select),
            ..
        } = &rest[next].kind
        else {
            continue;
        };
        let Select {
            cond,
            width,
            lhs,
            rhs,
            then,
            els,
        } = &**select;
        let keeps = [then, els].map(|value| reads_register(value, register));
        let mut compared = BTreeSet::new();
        crate::registers_read(lhs, &mut compared);
        crate::registers_read(rhs, &mut compared);
        if replacing.index != register
            || keeps[0] == keeps[1]
            || compared.contains(&register)
            || [lhs, rhs].into_iter().any(reads_memory)
            || rest[..next].iter().any(|stmt| {
                compared
                    .iter()
                    .any(|&register| statement_writes_register(stmt, register))
            })
        {
            continue;
        }
        let cond = if keeps[0] { *cond } else { cond.invert() };
        choose(value, (cond, *width, lhs, rhs));
    }
}

/// Replaces each select in `expr` that `known`, a comparison that holds, decides.
fn choose(expr: &mut Expr, known: (vlk_ir::ir::Cond, u8, &Expr, &Expr)) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        choose(child, known);
    }
    if let Some(Select {
        cond,
        width,
        lhs,
        rhs,
        then,
        els,
    }) = expr.as_select()
        && (*width, lhs, rhs) == (known.1, known.2, known.3)
    {
        let chosen = if *cond == known.0 {
            then
        } else if *cond == known.0.invert() {
            els
        } else {
            return;
        };
        *expr = chosen.clone();
    }
}

/// Where a register has what it holds from, but for one set by other code than a call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Origin {
    Call,
    /// A call on one way and other code on another.
    Either,
}

struct Origins;

impl walk::Walk for Origins {
    type State = BTreeMap<RegisterIndex, Origin>;
    type Stop = Infallible;

    fn step(
        &mut self,
        state: &mut Self::State,
        _: (usize, usize),
        stmt: &Stmt,
    ) -> Result<Way, Infallible> {
        if stmt.call().is_some() {
            let outputs = stmt.call_outputs().iter().map(|output| output.dest.index);
            let left = stmt.call_clobbers().into_iter().chain(outputs);
            state.extend(left.map(|register| (register, Origin::Call)));
        } else {
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                state.remove(&register);
            });
        }
        Ok(Way::On)
    }

    fn join(&self, known: &Self::State, other: &Self::State) -> Result<Self::State, Infallible> {
        let either = |state: &Self::State, other: &Self::State| {
            let origins = state.iter().map(|(&register, &origin)| {
                let same = other.get(&register) == Some(&origin);
                (register, if same { origin } else { Origin::Either })
            });
            origins.collect::<Self::State>()
        };
        let mut joined = either(known, other);
        joined.extend(either(other, known));
        Ok(joined)
    }
}

/// The low bits that the code after each direct call in `ir` reads of the registers
/// its convention returns results in, by callee and register. What another call, a machine
/// instruction or the function's own caller reads of them is not counted, and one the function
/// spills counts for what is read of it where it is loaded again. Go's assembly
/// functions return on the stack: the registers a call has their results in only count them.
pub fn results_read(ir: &FunctionIr) -> BTreeMap<u64, Wanted> {
    let pointer = u32::from(vlk_arch::arch::pointer_bits(ir.isa));
    let cfg = Cfg::of(ir);
    let spilled = slots::spilled(ir);
    let blocks = decided(
        spilled.as_ref().unwrap_or(&ir.code.blocks),
        &cfg.predecessors,
    );
    let index = vlk_ir::ir::cfg::index(&blocks);
    let graph = Graph {
        blocks: &blocks,
        landing_pads: &ir.code.landing_pads,
        index: &index,
    };
    let Ok(origins) = walk::walk(&mut Origins, graph, (0, 0), BTreeMap::new());
    let mut found: BTreeMap<u64, Wanted> = BTreeMap::new();
    backward(&cfg, &Wanted::new(), |block, entries, wanted| {
        for &next in &cfg.successors[block] {
            for (&register, &read) in &entries[next] {
                want(wanted, register, read);
            }
        }
        for stmt in blocks[block].stmts.iter().rev() {
            before(stmt, pointer, wanted, &mut found);
        }
        for (register, read) in wanted {
            read.sure &= origins[block]
                .as_ref()
                .is_none_or(|origins| origins.get(register) != Some(&Origin::Either));
        }
    });
    found
}

fn before(stmt: &Stmt, pointer: u32, wanted: &mut Wanted, found: &mut BTreeMap<u64, Wanted>) {
    let sure = |bits| Read { bits, sure: true };
    match stmt {
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        } => {
            let read = wanted.remove(&dest.index).unwrap_or_default();
            let bits = read.bits.min(u32::from(dest.width));
            operands(value, Read { bits, ..read }, pointer, wanted);
        }
        Stmt {
            kind: StmtKind::Store {
                addr, value, width, ..
            },
            ..
        } => {
            operands(addr, sure(pointer), pointer, wanted);
            operands(value, sure(u32::from(*width) * 8), pointer, wanted);
        }
        Stmt {
            kind: StmtKind::Brif {
                width, lhs, rhs, ..
            },
            ..
        } => {
            let whole = sure(u32::from(*width));
            operands(lhs, whole, pointer, wanted);
            operands(rhs, whole, pointer, wanted);
        }
        Stmt {
            kind: StmtKind::Switch { width, index, .. },
            ..
        } => operands(index, sure(u32::from(*width)), pointer, wanted),
        Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        } => operands(target, sure(pointer), pointer, wanted),
        Stmt {
            kind: StmtKind::Call(call),
            ..
        } => {
            let Call {
                target,
                through,
                convention,
                ..
            } = &**call;
            let outputs: Vec<(RegisterIndex, RegisterIndex)> = stmt
                .call_outputs()
                .iter()
                .map(|output| (output.register, output.dest.index))
                .collect();
            let clobbers = stmt.call_clobbers();
            for &register in convention
                .integer_results()
                .iter()
                .chain(convention.float_results())
            {
                let holding = match outputs.iter().find(|(source, _)| *source == register) {
                    Some((_, dest)) => *dest,
                    None if clobbers.contains(register) => register,
                    None => continue,
                };
                if let (Some(target), Some(&read)) = (target, wanted.get(&holding))
                    && !convention.go_assembly()
                {
                    want(found.entry(*target).or_default(), register, read);
                }
            }
            for register in clobbers.iter().chain(outputs.iter().map(|(_, dest)| *dest)) {
                wanted.remove(&register);
            }
            if let Some(through) = through {
                operands(through, sure(pointer), pointer, wanted);
            }
        }
        Stmt {
            kind: StmtKind::Ret { .. },
            ..
        }
        | Stmt {
            kind: StmtKind::Trap(_),
            ..
        }
        | Stmt {
            kind: StmtKind::ExceptionReturn,
            ..
        } => wanted.clear(),
        other => {
            for register in vlk_ir::ir::visit::statement_writes(other) {
                wanted.remove(&register);
            }
        }
    }
}

#[cfg(test)]
mod tests;
