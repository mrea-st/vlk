//! What a function's callers may see of its registers where it returns, found in the code as
//! it was lifted: the registers it does not give back as it found them, and what its callers
//! read of the results of their calls.

use std::collections::{BTreeMap, BTreeSet};

use vlk_ir::ir::{
    BinOp, Block, Call, EXCEPTION, Expr, FunctionIr, Operation, SELECTOR, Stmt, StmtKind, TEMP_BASE,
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
    Register(u16),
    /// The stack pointer on entry plus an offset, rounded down by a mask.
    Aligned(i64, u64),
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
    Other,
    Unknown,
}

impl Held {
    /// What holds where one path leaves `self` and another `other`.
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Entry(a), Self::Entry(b)) if (a.base, a.offset) == (b.base, b.offset) => {
                Self::Entry(Entry {
                    bits: a.bits.min(b.bits),
                    ..a
                })
            }
            _ => Self::Other,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct State {
    /// A register not listed holds what it entered with.
    registers: BTreeMap<u16, Held>,
    /// The stores to the frame, by their distance from what gives its addresses.
    slots: BTreeMap<(Base, i64), (u8, Held)>,
}

impl State {
    fn register(&self, register: u16) -> Held {
        self.registers.get(&register).copied().unwrap_or({
            Held::Entry(Entry {
                base: Base::Register(register),
                offset: 0,
                bits: 64,
            })
        })
    }

    fn joined(&self, other: &Self) -> Self {
        let registers: BTreeSet<u16> = self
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
    pub left: BTreeMap<u16, Return>,
    /// Whether a store through an address the walk does not follow, or a call, comes while
    /// a slot of the frame holds what a register entered with.
    pub addressed_saves: bool,
}

struct Walk<'a> {
    ir: &'a FunctionIr,
    sp: u16,
    pointer: u32,
    clobbered: BTreeSet<u16>,
    addressed_saves: std::cell::Cell<bool>,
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

    fn value(&self, expr: &Expr, state: &State) -> Held {
        let narrowed = |held, bits: u32| match held {
            Held::Entry(entry) => Held::Entry(Entry {
                bits: entry.bits.min(bits),
                ..entry
            }),
            other => other,
        };
        match expr {
            Expr::Reg { index, width } => narrowed(state.register(*index), u32::from(*width)),
            Expr::Bin {
                op: op @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
                ..
            } => {
                let (value, by) = match (lhs.as_ref(), rhs.as_ref()) {
                    (value, Expr::Const(by, _)) => (value, *by),
                    (Expr::Const(by, _), value) if *op == BinOp::Add => (value, *by),
                    _ => return self.computed(expr, state),
                };
                let by = if self.pointer == 32 {
                    i64::from(by as i32)
                } else {
                    by as i64
                };
                match self.value(value, state) {
                    Held::Entry(entry) => Held::Entry(Entry {
                        offset: if *op == BinOp::Add {
                            entry.offset.wrapping_add(by)
                        } else {
                            entry.offset.wrapping_sub(by)
                        },
                        ..entry
                    }),
                    other => other,
                }
            }
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => {
                narrowed(self.value(lhs, state), 32)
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
                Held::Entry(Entry {
                    base: Base::Aligned(entry.offset, *mask),
                    offset: 0,
                    ..entry
                })
            }
            Expr::SignExtend { value, width } => {
                narrowed(self.value(value, state), u32::from(*width))
            }
            Expr::Load { addr, width, .. } => match self.slot(addr, state) {
                Some(at) => match state.slots.get(&at) {
                    Some((stored, held)) if width <= stored && !self.ir.big_endian => {
                        narrowed(*held, u32::from(*width) * 8)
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
        let unsure = vlk_ir::ir::visit::children(expr).into_iter().any(|child| {
            match self.value(child, state) {
                Held::Unknown => true,
                Held::Other => false,
                Held::Entry(entry) => match entry.base {
                    Base::Register(register) => !loaded && !self.clobbered.contains(&register),
                    Base::Aligned(..) => !loaded,
                },
            }
        });
        if unsure { Held::Unknown } else { Held::Other }
    }

    fn step(&self, stmt: &Stmt, state: &mut State) {
        match stmt {
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            } => {
                let held = match self.value(value, state) {
                    Held::Entry(entry) => Held::Entry(Entry {
                        bits: entry.bits.min(u32::from(dest.width)),
                        ..entry
                    }),
                    other => other,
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
                let held = match self.value(value, state) {
                    Held::Entry(entry) => Held::Entry(Entry {
                        bits: entry.bits.min(u32::from(*width) * 8),
                        ..entry
                    }),
                    other => other,
                };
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

/// The states `block` leaves with, by the blocks it goes on to, with its state at a return.
fn leave(
    walk: &Walk,
    block: usize,
    mut state: State,
    index: &rustc_hash::FxHashMap<u64, usize>,
) -> (Vec<(usize, State)>, Option<State>) {
    let blocks = &walk.ir.blocks;
    let mut ways = Vec::new();
    let mut go = |target: &u64, state: &State| {
        ways.extend(index.get(target).map(|&target| (target, state.clone())));
    };
    for stmt in &blocks[block].stmts {
        if let Stmt {
            at,
            kind: StmtKind::Call(Call { pushed_args, .. }),
        } = stmt
        {
            let mut thrown = state.clone();
            for register in stmt
                .call_clobbers()
                .into_iter()
                .chain([EXCEPTION, SELECTOR])
            {
                thrown.registers.insert(register, Held::Other);
            }
            if let Held::Entry(entry) = &mut thrown
                .registers
                .entry(walk.sp)
                .or_insert(state.register(walk.sp))
            {
                entry.offset = entry.offset.wrapping_add(*pushed_args as i64);
            }
            for (pad, sites) in &walk.ir.landing_pads {
                if vlk_ir::ir::cfg::unwinds_into(blocks, block, *at, sites) {
                    go(pad, &thrown);
                }
            }
        }
        if matches!(&stmt.kind, StmtKind::Ret { .. }) {
            return (ways, Some(state));
        }
        for target in stmt.targets() {
            go(target, &state);
        }
        if !vlk_ir::ir::cfg::runs_on(Some(stmt)) {
            return (ways, None);
        }
        walk.step(stmt, &mut state);
    }
    if let Some(next) = blocks.get(block + 1) {
        go(&next.start, &state);
    }
    (ways, None)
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
pub fn preserved(convention: Convention) -> Vec<u16> {
    let parts: &[std::ops::RangeInclusive<u16>] = match convention {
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
        Convention::Aapcs64 | Convention::AppleArm64 => &[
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

/// The registers of [`preserved`], and the stack pointer, that some return of `ir` leaves
/// with another value than they entered with, or with one not followed. No store through an
/// address the frame does not give is taken to reach the slots it keeps them in, and no
/// callee to write its caller's frame.
pub fn changed(ir: &FunctionIr) -> Returned {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut kept = preserved(ir.convention);
    kept.push(sp);
    let walk = Walk {
        ir,
        sp,
        pointer: u32::from(vlk_arch::arch::pointer_bytes(ir.isa)) * 8,
        clobbered: ir.convention.clobbered().iter().copied().collect(),
        addressed_saves: std::cell::Cell::new(false),
    };
    let mut found = BTreeMap::new();
    if ir.blocks.is_empty() {
        return Returned::default();
    }
    let index = vlk_ir::ir::cfg::index(&ir.blocks);
    let mut entries: Vec<Option<State>> = vec![None; ir.blocks.len()];
    entries[0] = Some(State::default());
    let mut pending = BTreeSet::from([0]);
    let mut returns = BTreeMap::new();
    while let Some(block) = pending.pop_first() {
        let entry = entries[block].clone().expect("a block reached");
        let (ways, returned) = leave(&walk, block, entry, &index);
        returns.extend(returned.map(|state| (block, state)));
        for (target, state) in ways {
            let joined = match &entries[target] {
                Some(known) => known.joined(&state),
                None => state,
            };
            if entries[target].as_ref() != Some(&joined) {
                entries[target] = Some(joined);
                pending.insert(target);
            }
        }
    }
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
                Held::Unknown => Return::Unfollowed,
                Held::Entry(_) | Held::Other => Return::Changed,
            };
            let known = found.entry(register).or_insert(left);
            *known = left.min(*known);
        }
    }
    Returned {
        left: found,
        addressed_saves: walk.addressed_saves.get(),
    }
}

/// Adds to `places` the register each place of the returns' values stands for, from returns
/// that still name the convention's result registers.
pub fn result_places(ir: &FunctionIr, places: &mut Vec<Option<u16>>) {
    let results = ir.convention.results();
    for stmt in ir.blocks.iter().filter_map(|block| block.stmts.last()) {
        let StmtKind::Ret { value, .. } = &stmt.kind else {
            continue;
        };
        let values = returned_values(value);
        if places.len() < values.len() {
            places.resize(values.len(), None);
        }
        for (place, value) in places.iter_mut().zip(values) {
            if let Expr::Reg { index, .. } = value
                && results.contains(index)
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

/// The low bits read of registers, by register.
type Wanted = BTreeMap<u16, u32>;

fn want(wanted: &mut Wanted, register: u16, bits: u32) {
    if bits > 0 {
        let known = wanted.entry(register).or_default();
        *known = bits.max(*known);
    }
}

/// What computing the low `bits` of `expr` surely reads of registers. An operand of an
/// operation whose width does not say how much of it counts is read in its lowest bit.
fn operands(expr: &Expr, bits: u32, pointer: u32, wanted: &mut Wanted) {
    let mut read = |expr: &Expr, bits| operands(expr, bits, pointer, wanted);
    match expr {
        Expr::Reg { index, width } => want(wanted, *index, bits.min(u32::from(*width))),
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
        Expr::SignExtend { value, width } => read(value, bits.min(u32::from(*width))),
        Expr::Select {
            width,
            lhs,
            rhs,
            then,
            els,
            ..
        } => {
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

/// The low bits that the code after each direct call in `ir` surely reads of the registers
/// its convention returns results in, by callee and register. What another call, a machine
/// instruction or the function's own caller reads of them is not counted.
pub fn results_read(ir: &FunctionIr) -> BTreeMap<u64, Wanted> {
    let pointer = u32::from(vlk_arch::arch::pointer_bytes(ir.isa)) * 8;
    let blocks: &[Block] = &ir.blocks;
    let successors = vlk_ir::ir::cfg::Cfg::new(blocks, &ir.landing_pads).successors;
    let mut entries = vec![Wanted::new(); blocks.len()];
    let mut found: BTreeMap<u64, Wanted> = BTreeMap::new();
    let mut changing = true;
    while changing {
        changing = false;
        for block in (0..blocks.len()).rev() {
            let mut wanted = Wanted::new();
            for &next in &successors[block] {
                for (&register, &bits) in &entries[next] {
                    want(&mut wanted, register, bits);
                }
            }
            for stmt in blocks[block].stmts.iter().rev() {
                before(stmt, pointer, &mut wanted, &mut found);
            }
            if entries[block] != wanted {
                entries[block] = wanted;
                changing = true;
            }
        }
    }
    found
}

fn before(stmt: &Stmt, pointer: u32, wanted: &mut Wanted, found: &mut BTreeMap<u64, Wanted>) {
    match stmt {
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        } => {
            let bits = wanted.remove(&dest.index).unwrap_or(0);
            operands(value, bits.min(u32::from(dest.width)), pointer, wanted);
        }
        Stmt {
            kind: StmtKind::Store {
                addr, value, width, ..
            },
            ..
        } => {
            operands(addr, pointer, pointer, wanted);
            operands(value, u32::from(*width) * 8, pointer, wanted);
        }
        Stmt {
            kind: StmtKind::Brif {
                width, lhs, rhs, ..
            },
            ..
        } => {
            let whole = u32::from(*width);
            operands(lhs, whole, pointer, wanted);
            operands(rhs, whole, pointer, wanted);
        }
        Stmt {
            kind: StmtKind::Switch { width, index, .. },
            ..
        } => operands(index, u32::from(*width), pointer, wanted),
        Stmt {
            kind: StmtKind::BrIndirect { target, .. },
            ..
        } => operands(target, pointer, pointer, wanted),
        Stmt {
            kind:
                StmtKind::Call(Call {
                    target,
                    through,
                    convention,
                    ..
                }),
            ..
        } => {
            let outputs: Vec<(u16, u16)> = stmt
                .call_outputs()
                .iter()
                .map(|output| (output.register, output.dest.index))
                .collect();
            let clobbers = stmt.call_clobbers();
            for &register in convention.results() {
                let holding = match outputs.iter().find(|(source, _)| *source == register) {
                    Some((_, dest)) => *dest,
                    None if clobbers.contains(&register) => register,
                    None => continue,
                };
                if let (Some(target), Some(&bits)) = (target, wanted.get(&holding)) {
                    want(found.entry(*target).or_default(), register, bits);
                }
            }
            for register in clobbers.iter().chain(outputs.iter().map(|(_, dest)| dest)) {
                wanted.remove(register);
            }
            if let Some(through) = through {
                operands(through, pointer, pointer, wanted);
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
