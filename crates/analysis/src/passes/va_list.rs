//! Recovers `va_start` and each `va_arg` of a variadic function from the
//! code its compiler made of them, as [`vlk_ir::ir::va_list`] defines them.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

use vlk_base::target::{Format, Isa};
use vlk_ir::ir::va_list::{Arg, Descriptor, Start};
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, MachineInstruction, RegRef, Stmt, StmtKind};
use vlk_types::types::{CType, Convention};

mod addressed;
mod passed;
mod region;

pub(crate) use passed::with_frame_addresses;

const TOP: u16 = u16::MAX;
const STACK: u16 = u16::MAX - 1;
/// A value the entry blocks compute from memory outside the frame.
const UNKNOWN: u16 = u16::MAX - 2;
/// The argument an access reads.
const ARGUMENT: u16 = u16::MAX - 3;

/// What the program says of a function beyond its code.
pub struct Facts<'a> {
    pub format: Option<Format>,
    /// Whether its declaration takes arguments past its parameters.
    pub declared_variadic: bool,
    /// The position of the `va_list` a call's callee is declared to take.
    pub takes_list: &'a dyn Fn(&Stmt) -> Option<usize>,
}

#[derive(Clone, Copy)]
pub enum Layout {
    SysV,
    Aapcs64,
    PowerPc,
    /// A pointer to the arguments past the named ones, all of them on the
    /// stack from `start` past the stack pointer on entry.
    Stack {
        start: i64,
        word: u8,
    },
    /// A pointer into the area at `area` from the stack pointer on entry
    /// where the argument registers are saved, `word` bytes each, and the
    /// arguments past them follow.
    Pointer {
        area: i64,
        word: u8,
    },
}

impl Layout {
    fn ir(self) -> vlk_ir::ir::va_list::Layout {
        match self {
            Self::SysV => vlk_ir::ir::va_list::Layout::SysV,
            Self::Aapcs64 => vlk_ir::ir::va_list::Layout::Aapcs64,
            Self::PowerPc => vlk_ir::ir::va_list::Layout::PowerPc,
            Self::Stack { word, .. } | Self::Pointer { word, .. } => {
                vlk_ir::ir::va_list::Layout::Pointer { word }
            }
        }
    }

    fn descriptor(self) -> Descriptor {
        self.ir().descriptor()
    }

    /// Where the list starts on entry, from the stack pointer then: the
    /// arguments past the registers, or the save of the first unnamed
    /// register.
    fn incoming(self, named: i64) -> i64 {
        match self {
            Self::SysV | Self::PowerPc => 8,
            Self::Aapcs64 => 0,
            Self::Stack { start, .. } => start,
            Self::Pointer { area, word } => area + i64::from(word) * named,
        }
    }

    fn has_register_area(self) -> bool {
        matches!(self, Self::SysV | Self::Aapcs64 | Self::PowerPc)
    }
}

struct List {
    floating: bool,
    /// An integer that takes two registers, as a `long long` does in the
    /// 32-bit `PowerPC` list.
    pair: bool,
    layout: Layout,
    base: i64,
    sp: u16,
    named: i64,
}

impl List {
    /// Whether the frame offset `offset` lies in the list.
    fn holds(&self, offset: i64) -> bool {
        (self.base..self.base + self.layout.descriptor().size).contains(&offset)
    }

    fn offset(&self) -> Option<i64> {
        let Some(offset) = self.layout.descriptor().offsets[usize::from(self.floating)] else {
            return None;
        };
        self.base.checked_add(offset)
    }

    fn step(&self) -> i64 {
        self.layout.descriptor().steps[usize::from(self.floating)]
    }

    fn counter(&self, offset: i64) -> Expr {
        let bits = u32::from(self.layout.descriptor().counter) * 8;
        Expr::Const(offset as u64 & vlk_ir::ir::semantics::mask(bits))
    }

    /// The register count an argument starts at from count `offset`: a
    /// pair starts at an even one.
    fn aligned(&self, offset: i64) -> i64 {
        if self.pair {
            offset + (offset & 1)
        } else {
            offset
        }
    }

    /// Whether an argument at register count `offset` is in the registers.
    fn in_registers(&self, offset: i64) -> bool {
        let limit = self.layout.descriptor().limits[usize::from(self.floating)];
        self.layout.has_register_area() && self.aligned(offset) + i64::from(self.pair) < limit
    }

    /// The register count after the argument at count `offset`.
    fn after(&self, offset: i64) -> i64 {
        match (self.in_registers(offset), self.pair) {
            (true, true) => self.aligned(offset) + 2,
            (true, false) => offset + self.step(),
            (false, true) => self.layout.descriptor().limits[0],
            (false, false) => offset,
        }
    }

    /// The address of the argument at register count `offset`.
    fn saved(&self, offset: i64) -> Expr {
        let (bias, scale) = self.layout.descriptor().slots[usize::from(self.floating)];
        address(TOP, bias + self.aligned(offset) * scale)
    }

    /// The bytes an argument takes past the registers, and the alignment
    /// its address is rounded up to there.
    fn stack_slot(&self) -> (i64, Option<i64>) {
        if self.pair {
            return (8, Some(8));
        }
        self.layout.descriptor().stack_slots[usize::from(self.floating)]
    }

    /// The address of the next argument in the overflow area, and the
    /// overflow pointer past it.
    fn overflow(&self) -> (Expr, Expr) {
        self.overflow_from(Expr::reg(STACK, 64))
    }

    /// The same where the overflow pointer is `stack`.
    fn overflow_from(&self, stack: Expr) -> (Expr, Expr) {
        let descriptor = self.layout.descriptor();
        let (size, alignment) = self.stack_slot();
        let argument = match alignment {
            Some(alignment) => Expr::bin(
                BinOp::And,
                add(stack, Expr::Const(alignment as u64 - 1)),
                Expr::Const(
                    !(alignment as u64 - 1)
                        & vlk_ir::ir::semantics::mask(u32::from(descriptor.pointer) * 8),
                ),
            ),
            None => stack,
        };
        let next = add(argument.clone(), Expr::Const(size as u64));
        (argument, next)
    }

    /// The low 32 bits of `value`: all of an address on a 32-bit machine.
    fn low_word(&self, value: Expr) -> Expr {
        if self.layout.descriptor().pointer == 4 && address_like(&value, self.sp) {
            return value;
        }
        Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff))
    }

    fn argument_width(&self, width: u8) -> bool {
        if self.floating || self.pair {
            width == 8
        } else if self.layout.descriptor().pointer == 4 {
            width == 4
        } else {
            matches!(width, 4 | 8)
        }
    }

    /// Where an argument `width` bytes wide lies in the slot at `slot`: on a
    /// big-endian machine a narrower one ends where the slot does.
    fn argument_address(&self, slot: &Expr, width: u8, big_endian: bool) -> Expr {
        let size = self.stack_slot().0;
        match size - i64::from(width) {
            padding if big_endian && padding > 0 => add(slot.clone(), Expr::Const(padding as u64)),
            _ => slot.clone(),
        }
    }

    fn stack(&self) -> i64 {
        self.base + self.layout.descriptor().stack
    }

    fn fields(&self) -> Vec<(i64, u8)> {
        self.layout
            .descriptor()
            .fields
            .iter()
            .map(|(offset, width)| (self.base + offset, *width))
            .collect()
    }

    fn states(&self) -> Vec<i64> {
        let limit = self.layout.descriptor().limits[usize::from(self.floating)];
        match self.layout {
            Layout::SysV if self.floating => (48..=limit).step_by(16).collect(),
            Layout::SysV => (self.named * 8..=limit).step_by(8).collect(),
            Layout::Aapcs64 if self.floating => (-128..=limit).step_by(16).collect(),
            Layout::Aapcs64 => ((self.named - 8) * 8..=limit).step_by(8).collect(),
            Layout::PowerPc if self.floating => (0..=limit).collect(),
            Layout::PowerPc => (self.named..=limit).collect(),
            Layout::Stack { .. } | Layout::Pointer { .. } => vec![0],
        }
    }
}

fn address(sp: u16, offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64))
}

fn slot(expr: &Expr, sp: u16) -> Option<i64> {
    match expr {
        Expr::Reg { index, width: 64 } if *index == sp => Some(0),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let Expr::Const(offset) = rhs.as_ref() else {
                return None;
            };
            let Some(base) = slot(lhs, sp) else {
                return None;
            };
            base.checked_add(*offset as i64)
        }
        _ => None,
    }
}

/// Whether `expr` is a constant distance from the frame, the register save
/// area or the overflow area, or one rounded down from such.
fn address_like(expr: &Expr, sp: u16) -> bool {
    match expr {
        Expr::Reg { index, width: 64 } => *index == sp || *index == TOP || *index == STACK,
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => matches!(rhs.as_ref(), Expr::Const(_)) && address_like(lhs, sp),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            matches!(rhs.as_ref(), Expr::Const(mask)
                if *mask <= 0xffff_ffff && (!mask & 0xffff_ffff) & ((!mask & 0xffff_ffff) + 1) == 0)
                && address_like(lhs, sp)
        }
        _ => false,
    }
}

fn add(lhs: Expr, rhs: Expr) -> Expr {
    if matches!(lhs, Expr::Const(_)) && !matches!(rhs, Expr::Const(_)) {
        return add(rhs, lhs);
    }
    if let Expr::Bin {
        op: BinOp::Add,
        lhs: base,
        rhs: offset,
    } = &lhs
        && let (Expr::Const(a), Expr::Const(b)) = (offset.as_ref(), &rhs)
    {
        return Expr::bin(BinOp::Add, *base.clone(), Expr::Const(a.wrapping_add(*b)));
    }
    Expr::bin(BinOp::Add, lhs, rhs)
}

#[derive(Clone, Default)]
struct State {
    /// Registers a loop counts with, whose values stay symbolic: sums that
    /// read them, or the list, are kept in a canonical form modulo
    /// 2^`bits`, so that the steps of a pass cancel.
    symbols: FxHashSet<u16>,
    bits: u32,
    regs: BTreeMap<u16, Expr>,
    memory: BTreeMap<(i64, u8), Expr>,
    writes: FxHashSet<(i64, u8)>,
    registers: FxHashSet<u16>,
    argument: Option<Expr>,
    big_endian: bool,
}

impl State {
    fn new(ir: &FunctionIr) -> Self {
        Self {
            big_endian: ir.big_endian,
            ..Self::default()
        }
    }

    fn read(&self, offset: i64, width: u8) -> Option<Expr> {
        if let Some(value) = self.memory.get(&(offset, width)) {
            return Some(value.clone());
        }
        for (&(start, size), value) in &self.memory {
            let Some(end) = start.checked_add(i64::from(size)) else {
                continue;
            };
            let Some(read_end) = offset.checked_add(i64::from(width)) else {
                continue;
            };
            if offset >= start
                && read_end <= end
                && let Expr::Const(value) = value
            {
                let shift = if self.big_endian {
                    (end - read_end) * 8
                } else {
                    (offset - start) * 8
                };
                return Some(Expr::Const(
                    (value >> shift) & vlk_ir::ir::semantics::mask(u32::from(width) * 8),
                ));
            }
        }
        None
    }

    fn store(&mut self, offset: i64, width: u8, value: Expr) -> Option<()> {
        if !matches!(width, 1 | 2 | 4 | 8) {
            return None;
        }
        let Some(end) = offset.checked_add(i64::from(width)) else {
            return None;
        };
        self.memory.retain(|&(start, size), _| {
            start
                .checked_add(i64::from(size))
                .is_some_and(|stop| stop <= offset || start >= end)
        });
        self.memory.insert((offset, width), value);
        self.writes.insert((offset, width));
        Some(())
    }

    /// Whether `stmt` sets a register from registers that hold nothing the
    /// list's statements computed, without reading memory or the stack
    /// pointer.
    fn independent(&self, stmt: &Stmt, list: &List, opaque: &FxHashSet<u16>) -> bool {
        let StmtKind::Assign { dest, value, .. } = &stmt.kind else {
            return false;
        };
        let reads = vlk_ir::ir::visit::statement_reads(stmt);
        !reads.is_empty()
            && !vlk_ir::ir::visit::reads_memory(value)
            && !self.regs.contains_key(&dest.index)
            && reads.iter().all(|index| {
                *index != list.sp && (opaque.contains(index) || !self.regs.contains_key(index))
            })
    }

    /// Where the block the access stops in stores `stack` to the list's
    /// pointer after the stop, with nothing between that uses the list: the
    /// argument was read before the pointer moved past it.
    fn stored_back(
        &mut self,
        ir: &FunctionIr,
        list: &List,
        (block, stop): (usize, usize),
        stack: &Expr,
    ) -> Option<usize> {
        for (position, stmt) in ir.blocks[block].stmts.iter().enumerate().skip(stop) {
            if let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
                && slot(addr, list.sp) == Some(list.stack())
            {
                let next = self.eval(value, list, None)?;
                return (*width == list.layout.descriptor().pointer && next == *stack)
                    .then_some(position);
            }
            if matches!(&stmt.kind, StmtKind::Store { addr, .. } if slot(addr, list.sp).is_none())
                || position > stop
                    && stmt
                        .operands()
                        .into_iter()
                        .any(|expr| mentions_list(expr, list))
            {
                return None;
            }
            vlk_ir::ir::visit::for_each_write(stmt, |index| {
                self.regs.insert(index, Expr::reg(UNKNOWN, 64));
            });
        }
        None
    }

    fn eval(&mut self, expr: &Expr, list: &List, expected: Option<&Expr>) -> Option<Expr> {
        match expr {
            Expr::Const(_) => Some(expr.clone()),
            // A call takes the list as it stands, whatever it holds.
            list if vlk_ir::ir::va_list::is_list(list) => Some(list.clone()),
            Expr::Reg { index, width } => {
                if !matches!(width, 32 | 64) {
                    return None;
                }
                let value = self
                    .regs
                    .get(index)
                    .cloned()
                    .unwrap_or_else(|| expr.clone());
                if *width == 32
                    && let Expr::Const(value) = value
                {
                    return Some(Expr::Const(value & 0xffff_ffff));
                }
                Some(if *width == 32 {
                    list.low_word(value)
                } else {
                    value
                })
            }
            Expr::Bin { op, lhs, rhs } => {
                if list.pair
                    && self.argument.is_none()
                    && let Some(slot) = expected
                    && let Some((high, low)) = word_pair(expr)
                    && self.eval(high, list, None).as_ref() == Some(slot)
                    && self.eval(low, list, None) == Some(add(slot.clone(), Expr::Const(4)))
                {
                    let value = Expr::Load {
                        addr: Box::new(Expr::reg(ARGUMENT, 64)),
                        width: 8,
                        signed: false,
                    };
                    self.argument = Some(value.clone());
                    return Some(value);
                }
                let Some(lhs) = self.eval(lhs, list, expected) else {
                    return None;
                };
                let Some(rhs) = self.eval(rhs, list, expected) else {
                    return None;
                };
                if *op == BinOp::And && rhs == Expr::Const(0xffff_ffff) {
                    return Some(list.low_word(lhs));
                }
                let value = if *op == BinOp::Add {
                    add(lhs, rhs)
                } else {
                    Expr::bin(*op, lhs, rhs)
                };
                Some(
                    if self.bits != 0 && reads_any(&value, &self.symbols, STACK) {
                        canonical(&value, self.bits)
                    } else {
                        value
                    },
                )
            }
            Expr::Select {
                cond,
                lhs,
                rhs,
                then,
                els,
            } => {
                let bits = vlk_ir::ir::semantics::operand_width(lhs, rhs);
                let Some(Expr::Const(left)) = self.eval(lhs, list, expected) else {
                    return None;
                };
                let Some(Expr::Const(right)) = self.eval(rhs, list, expected) else {
                    return None;
                };
                let chosen = if vlk_ir::ir::semantics::holds(*cond, left, right, bits) {
                    then
                } else {
                    els
                };
                self.eval(chosen, list, expected)
            }
            Expr::SignExtend { value, width } => {
                if !matches!(width, 1 | 2 | 4 | 8) {
                    return None;
                }
                let Some(value) = self.eval(value, list, expected) else {
                    return None;
                };
                match value {
                    Expr::Const(value) => Some(Expr::Const(vlk_ir::ir::semantics::sign_extend(
                        value,
                        u32::from(*width) * 8,
                    ) as u64)),
                    _ => Some(Expr::SignExtend {
                        value: Box::new(value),
                        width: *width,
                    }),
                }
            }
            Expr::Load {
                addr,
                width,
                signed,
            } => {
                if !matches!(width, 1 | 2 | 4 | 8) {
                    return None;
                }
                let Some(addr) = self.eval(addr, list, expected) else {
                    return None;
                };
                if let Some(offset) = slot(&addr, list.sp) {
                    let value = self.read(offset, *width).unwrap_or(Expr::Load {
                        addr: Box::new(addr),
                        width: *width,
                        signed: *signed,
                    });
                    if *signed && let Expr::Const(value) = value {
                        return Some(Expr::Const(vlk_ir::ir::semantics::sign_extend(
                            value,
                            u32::from(*width) * 8,
                        ) as u64));
                    }
                    return Some(value);
                }
                if expected.is_some_and(|slot| {
                    list.argument_address(slot, *width, self.big_endian) == addr
                }) && list.argument_width(*width)
                    && self.argument.is_none()
                {
                    let value = Expr::Load {
                        addr: Box::new(Expr::reg(ARGUMENT, 64)),
                        width: *width,
                        signed: *signed,
                    };
                    self.argument = Some(value.clone());
                    return Some(value);
                }
                None
            }
            Expr::Apply { op, args } => {
                let mut values = Vec::new();
                for arg in args {
                    let Some(value) = self.eval(arg, list, expected) else {
                        return None;
                    };
                    values.push(value);
                }
                Some(Expr::apply(*op, values))
            }
        }
    }
}

/// Recovers `va_start` and each `va_arg` of a variadic function whose list
/// is complete and does not escape, and whose argument access paths agree
/// for every reachable register offset, including the exhausted state.
pub fn recover(ir: &mut FunctionIr, facts: &Facts<'_>) {
    super::checked("passes::va_list::recover", ir, |ir| {
        recover_unchecked(ir, facts);
    });
}

/// Where the stack parameters end, when they follow one another.
fn stack_parameters_end(ir: &FunctionIr) -> Option<i64> {
    let word = u64::from(vlk_arch::arch::pointer_bytes(ir.isa));
    ir.stack_params
        .iter()
        .try_fold(ir.convention.stack_arguments()?, |end, param| {
            (param.offset == end)
                .then(|| end.checked_add_unsigned(param.size.next_multiple_of(word)))?
        })
}

fn recover_unchecked(ir: &mut FunctionIr, facts: &Facts<'_>) -> Option<()> {
    if (!ir.variadic && !facts.declared_variadic) || ir.blocks.is_empty() {
        return None;
    }
    let named_on_stack = ir.convention == Convention::Cdecl;
    if ir.stack_params.is_empty() == named_on_stack || ir.params.is_empty() != named_on_stack {
        return None;
    }
    let layout = match (ir.isa, ir.convention, facts.format) {
        (_, Convention::Cdecl, _) => Layout::Stack {
            start: stack_parameters_end(ir)?,
            word: 4,
        },
        (Isa::X86_64, Convention::SysV, Some(Format::Elf | Format::MachO | Format::Raw))
            if !ir.big_endian =>
        {
            Layout::SysV
        }
        (Isa::AArch64, Convention::Aapcs64, Some(Format::Elf | Format::Raw)) if !ir.big_endian => {
            Layout::Aapcs64
        }
        (Isa::AArch64, Convention::AppleArm64, _) if !ir.big_endian => {
            Layout::Stack { start: 0, word: 8 }
        }
        (Isa::PowerPc, Convention::PowerPc, _) if ir.big_endian => Layout::PowerPc,
        // A big-endian 64-bit PowerPC ELF is most likely ELF v1, whose
        // parameter save area starts elsewhere.
        (Isa::PowerPc64, _, _) if ir.big_endian => return None,
        (_, convention, Some(Format::Elf | Format::Raw)) => {
            let (area, word) = crate::analysis::variadic::argument_save_area(convention)?;
            Layout::Pointer { area, word }
        }
        _ => return None,
    };
    if ir.params.iter().enumerate().any(|(position, param)| {
        ir.convention.arguments().get(position) != Some(&param.index)
            || !in_general_register(&param.ty)
    }) {
        return None;
    }
    if let Some(recovered) = passed::recover(ir, layout, facts) {
        *ir = recovered;
        return Some(());
    }
    if recover_reads(ir, layout, facts).is_some() {
        return Some(());
    }
    *ir = addressed::recover(ir, layout)?;
    Some(())
}

/// Turns each read of an argument into `va_arg`, when all can be told apart.
fn recover_reads(ir: &mut FunctionIr, layout: Layout, facts: &Facts<'_>) -> Option<()> {
    if !recoverable_shape(ir) {
        return None;
    }
    let mut candidate = ir.clone();
    candidate.variadic = true;
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    let mut used = FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
        used.extend(writes);
        used.extend(reads);
    }
    if [TOP, STACK, UNKNOWN, ARGUMENT]
        .iter()
        .any(|placeholder| used.contains(placeholder))
    {
        return None;
    }
    propagate_frame_addresses(&mut candidate, layout, sp);
    if matches!(layout, Layout::PowerPc) {
        join_word_pairs(&mut candidate, sp, &mut used);
    }
    let guarded =
        crate::analysis::variadic::register_saves(&candidate).is_some_and(|saves| saves.guard);
    let init_blocks = if guarded { 3 } else { 1 };
    let cfg = vlk_ir::ir::cfg::Cfg::of(&candidate);
    if !cfg.predecessors[0].is_empty() {
        return None;
    }
    if init_blocks == 3 {
        let mut first = cfg.successors[0].clone();
        first.sort_unstable();
        if first != [1, 2]
            || cfg.successors[1] != [2]
            || cfg.predecessors[1].len() != 1
            || cfg.predecessors[2].len() != 2
        {
            return None;
        }
    }
    let mut candidates = vec![candidate];
    if init_blocks == 1 && matches!(layout, Layout::Stack { .. } | Layout::Pointer { .. }) {
        // Such a function shows no sign of its own: only its declaration
        // marks it variadic.
        let declared = facts.declared_variadic || ir.variadic;
        let saved = declared
            .then(|| read_registers_from_saves(&candidates[0], layout, sp, &mut used))
            .flatten();
        let whole = saved.as_ref().unwrap_or(&candidates[0]);
        let split = split_setups(whole, layout, facts, declared, sp, &mut used);
        candidates.extend(split);
    }
    for (way, candidate) in candidates.iter().enumerate() {
        let saves = crate::analysis::variadic::register_saves(candidate);
        if !matches!(layout, Layout::Stack { .. }) && saves.is_none() {
            continue;
        }
        let Some(initial) = initial_state(ir, candidate, layout, sp, init_blocks) else {
            continue;
        };
        let incoming = address(sp, layout.incoming(ir.params.len() as i64));
        for (&(stack, width), value) in &initial.memory {
            if width != layout.descriptor().pointer || *value != incoming {
                continue;
            }
            let Some(base) = stack.checked_sub(layout.descriptor().stack) else {
                continue;
            };
            // Keep every subsequent field and extent calculation in range.
            if base.checked_add(32).is_none() {
                continue;
            }
            // The classes of argument one list may hand out.
            let class = |floating, pair| List {
                floating,
                pair,
                layout,
                base,
                sp,
                named: ir.params.len() as i64,
            };
            let list = class(false, false);
            let mut classes = vec![class(false, false), class(true, false)];
            if matches!(layout, Layout::PowerPc) {
                classes.push(class(false, true));
            }
            let Some(areas) = initial_areas(candidate, &initial, &list) else {
                continue;
            };
            let Some(start) = start(candidate, &list, saves.as_ref(), areas) else {
                continue;
            };
            let frame = setup_frame(&initial, &list);
            // One read at a time first; then those of a turn together.
            for together in [false, true] {
                let mut rewritten = candidate.clone();
                read_from_list(&mut rewritten, &list);
                let Some(copies) = passed::hand_on(&mut rewritten, &list, facts) else {
                    continue;
                };
                // What only served to read the list or to pass it on would stand
                // between the statements of an access.
                super::dce::dce_flow(&mut rewritten);
                let mut fresh = used.clone();
                let mut count = 0;
                while together && region::recover(&mut rewritten, &classes, init_blocks, &mut fresh)
                {
                    count += 1;
                }
                while (init_blocks - 1..rewritten.blocks.len()).any(|start| {
                    classes.iter().any(|list| {
                        recover_access(
                            &mut rewritten,
                            list,
                            (init_blocks, start),
                            &frame,
                            &mut fresh,
                        )
                    })
                }) {
                    count += 1;
                }
                // An access in the setup's last block moves the saves after it.
                let moved = crate::analysis::variadic::register_saves(&rewritten);
                if count == 0
                    || saves.is_some() != moved.is_some()
                    || !place_start(
                        &mut rewritten,
                        &list,
                        moved.as_ref(),
                        init_blocks,
                        start.clone(),
                    )
                {
                    continue;
                }
                super::dce::dce_flow(&mut rewritten);
                let saved_ranges: Vec<_> = saves
                    .as_ref()
                    .into_iter()
                    .flat_map(|saves| &saves.stores)
                    .filter_map(|(block, position)| {
                        match &candidate.blocks[*block].stmts[*position].kind {
                            StmtKind::Store { addr, width, .. } => {
                                slot(addr, sp).map(|offset| (offset, *width))
                            }
                            _ => None,
                        }
                    })
                    .collect();
                // A slot that holds the address of the list or of the saves, as
                // unoptimized code keeps one, goes when nothing reads it.
                let mut addressed = saved_ranges.clone();
                addressed
                    .extend(u8::try_from(layout.descriptor().size).map(|size| (list.base, size)));
                // So does one that holds the address of an argument.
                let incoming = layout.incoming(list.named);
                addressed.extend(
                    rewritten
                        .blocks
                        .iter()
                        .flat_map(|block| &block.stmts)
                        .filter_map(|stmt| match &stmt.kind {
                            StmtKind::Store { value, .. } | StmtKind::Assign { value, .. } => {
                                slot(value, sp)
                                    .filter(|at| *at >= incoming)
                                    .map(|at| (at, 1))
                            }
                            _ => None,
                        }),
                );
                drop_unused_addresses(&mut rewritten, sp, &addressed);
                if passed::used_after_call(&rewritten) {
                    continue;
                }
                let own: Vec<_> = saved_ranges.iter().chain(&copies).copied().collect();
                // Nothing but the list's own statements may still observe the
                // saved registers, the list or its address.
                if rewritten
                    .blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .filter(|stmt| !vlk_ir::ir::va_list::is_list_access(stmt))
                    .any(|stmt| {
                        stmt.operands()
                            .into_iter()
                            .filter(|expr| !vlk_ir::ir::va_list::is_list(expr))
                            .any(|expr| {
                                references_ranges(expr, sp, &own) || mentions_list(expr, &list)
                            })
                    })
                {
                    continue;
                }
                if way > 0 {
                    let rest = rewritten.blocks.remove(1);
                    rewritten.blocks[0].stmts.extend(rest.stmts);
                }
                sign_unextended_arguments(&mut rewritten);
                *ir = rewritten;
                return Some(());
            }
        }
    }
    None
}

/// Where a value `width` bytes wide lies in a slot of `size` bytes.
fn padding(size: i64, width: u8, big_endian: bool) -> i64 {
    if big_endian {
        (size - i64::from(width)).max(0)
    } else {
        0
    }
}

/// `ir` with each register past its parameters saved on entry and read from
/// there. A compiler that sees which arguments a function takes reads them
/// where they arrive, and then drops the saves nothing reads. None unless it
/// reads the first few of these registers, writes none of them, and uses
/// their save area for nothing else.
fn read_registers_from_saves(
    ir: &FunctionIr,
    layout: Layout,
    sp: u16,
    used: &mut FxHashSet<u16>,
) -> Option<FunctionIr> {
    let Layout::Pointer { area, word } = layout else {
        return None;
    };
    let size = i64::from(word);
    let named = ir.params.len();
    let registers = ir.convention.arguments().get(named..)?;
    let saves: Vec<Stmt> = (named as i64..)
        .zip(registers)
        .map(|(position, register)| {
            set_slot(area + size * position, Expr::reg(*register, 64), word, sp)
        })
        .collect();
    let saves_register = |stmt: &Stmt| {
        saves.iter().position(|save| {
            matches!((save, stmt), (
                Stmt { kind: StmtKind::Store { addr: to, value: Expr::Reg { index: saved, .. }, .. }, .. },
                Stmt { kind: StmtKind::Store { addr, value: Expr::Reg { index, width: bits }, width, .. }, .. },
            ) if *width == word
                && *bits >= 8 * word
                && index == saved
                && slot(addr, sp) == slot(to, sp))
        })
    };
    let slots: Vec<(i64, u8)> = (0..registers.len() as i64)
        .map(|position| (area + size * (named as i64 + position), word))
        .collect();
    let mut rest = ir.clone();
    let mut kept = Vec::new();
    rest.blocks[0].stmts.retain(|stmt| {
        let save = saves_register(stmt);
        kept.extend(save.map(|position| (slots[position].0, registers[position])));
        save.is_none()
    });
    // Where the code saves them all, it may use the area as `va_start` leaves
    // it.
    let whole = kept.len() == registers.len();
    if !whole {
        for stmt in rest.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            for expr in stmt.operands_mut() {
                read_kept_registers(expr, &kept, (word, ir.big_endian), sp);
            }
        }
    }
    let uses_area = rest
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            if whole {
                matches!(&stmt.kind, StmtKind::Store { addr, .. }
                    if references_ranges(addr, sp, &slots))
            } else {
                stmt.operands().into_iter().any(|expr| {
                    references_ranges(expr, sp, &slots) || reads_slots(expr, sp, &slots)
                })
            }
        });
    if uses_area || read_after_write(&rest, registers) {
        return None;
    }
    let bits = used_bits(&rest);
    let read = registers
        .iter()
        .take_while(|register| bits.contains_key(register))
        .count();
    if read == 0
        || registers[read..]
            .iter()
            .any(|register| bits.contains_key(register))
    {
        return None;
    }
    let mut entry = saves;
    let mut values = Vec::new();
    for (register, (at, _)) in registers[..read].iter().zip(slots) {
        let width = if bits[register] >> 32 == 0 { 4 } else { word };
        let value = fresh_register(used)?;
        entry.push(Stmt::assign(
            RegRef {
                index: value,
                width: 64,
            },
            Expr::Load {
                addr: Box::new(address(sp, at + padding(size, width, ir.big_endian))),
                width,
                signed: false,
            },
        ));
        values.push((*register, value));
    }
    for stmt in rest.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for expr in stmt.operands_mut() {
            rename_reads(expr, &values);
        }
    }
    rest.blocks[0].stmts.splice(0..0, entry);
    Some(rest)
}

/// Whether a statement may read one of `registers` after another has written
/// it.
fn read_after_write(ir: &FunctionIr, registers: &[u16]) -> bool {
    let mut written: Vec<FxHashSet<u16>> = vec![FxHashSet::default(); ir.blocks.len()];
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    let mut pending: Vec<usize> = (0..ir.blocks.len()).collect();
    while let Some(block) = pending.pop() {
        let mut now = written[block].clone();
        for stmt in &ir.blocks[block].stmts {
            if vlk_ir::ir::visit::statement_reads(stmt)
                .iter()
                .any(|register| now.contains(register))
            {
                return true;
            }
            now.extend(
                vlk_ir::ir::visit::statement_writes(stmt)
                    .into_iter()
                    .filter(|register| registers.contains(register)),
            );
        }
        for next in &successors[block] {
            let before = written[*next].len();
            written[*next].extend(&now);
            if written[*next].len() > before {
                pending.push(*next);
            }
        }
    }
    false
}

/// Reads the registers `kept` holds the slots of in place of their slots.
fn read_kept_registers(
    expr: &mut Expr,
    kept: &[(i64, u16)],
    (word, big_endian): (u8, bool),
    sp: u16,
) {
    if let Expr::Load {
        addr,
        width: width @ (4 | 8),
        signed,
    } = expr
        && let Some(offset) = slot(addr, sp)
        && let Some((_, register)) = kept
            .iter()
            .find(|(at, _)| at + padding(i64::from(word), *width, big_endian) == offset)
    {
        let value = Expr::reg(*register, *width * 8);
        *expr = if *signed {
            Expr::SignExtend {
                value: Box::new(value),
                width: *width,
            }
        } else {
            value
        };
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        read_kept_registers(child, kept, (word, big_endian), sp);
    }
}

fn rename_reads(expr: &mut Expr, names: &[(u16, u16)]) {
    if let Expr::Reg { index, .. } = expr
        && let Some((_, name)) = names.iter().find(|(register, _)| register == index)
    {
        *index = *name;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        rename_reads(child, names);
    }
}

/// `ir` for each slot its first block may keep a pointer list in, where that
/// block also reads arguments: the setup ends before the first of them, and
/// the rest of the block, on its own, finds the argument at `first` through
/// the slot. A slot the compiler only set past the arguments it had read is
/// set to the first one there, which nothing could tell from what it held.
fn split_setups(
    ir: &FunctionIr,
    layout: Layout,
    facts: &Facts<'_>,
    declared: bool,
    sp: u16,
    used: &mut FxHashSet<u16>,
) -> Vec<FunctionIr> {
    let descriptor = layout.descriptor();
    let pointer = descriptor.pointer;
    let step = descriptor.stack_slots[0].0;
    let first = layout.incoming(ir.params.len() as i64);
    let stmts = &ir.blocks[0].stmts;
    let initial = |stmt: &Stmt, at: i64| {
        matches!(&stmt.kind, StmtKind::Store { addr, value, width, .. }
            if *width == pointer && slot(addr, sp) == Some(at) && slot(value, sp) == Some(first))
    };
    let Some(from) = stmts.iter().position(|stmt| match stmt {
        Stmt {
            kind: StmtKind::Assign { value, .. },
            ..
        } => slot(value, sp).is_none() && mentions_arguments(value, first, sp),
        Stmt {
            kind: StmtKind::Store { value, .. },
            ..
        } => slot(value, sp) != Some(first) && mentions_arguments(value, first, sp),
        stmt => stmt
            .operands()
            .into_iter()
            .any(|expr| mentions_arguments(expr, first, sp)),
    }) else {
        return Vec::new();
    };
    let starts: FxHashSet<u64> = ir.blocks.iter().map(|block| block.start).collect();
    let Some(start) = (ir.blocks[0].start..).find(|start| !starts.contains(start)) else {
        return Vec::new();
    };
    let mut slots: Vec<i64> = stmts[from..]
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Store { addr, width, .. } if *width == pointer => {
                slot(addr, sp).filter(|at| *at <= -i64::from(pointer))
            }
            _ => None,
        })
        .collect();
    slots.sort_unstable();
    slots.dedup();
    let mut found = Vec::new();
    for at in slots {
        let set = stmts[..from].iter().rev().find(|stmt| {
            matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
            if slot(addr, sp).is_none_or(|start| {
                start < at + i64::from(pointer) && start + i64::from(*width) > at
            }))
        });
        if set.is_some_and(|stmt| !initial(stmt, at)) {
            continue;
        }
        let Some(list) = fresh_register(used) else {
            break;
        };
        let mut split = ir.clone();
        let rest = split.blocks[0].stmts.split_off(from);
        if set.is_none() {
            split.blocks[0]
                .stmts
                .push(set_slot(at, address(sp, first), pointer, sp));
        }
        split
            .blocks
            .insert(1, vlk_ir::ir::Block { start, stmts: rest });
        read_arguments_from(&mut split, list, at, (pointer, first), sp);
        found.push(split);
    }
    // Where the compiler kept no slot, one below the frame takes a list that
    // each read moves past its argument. A call may take it from there.
    let mut whole = passed::with_frame_addresses(ir, sp);
    read_arguments_once(&mut whole.blocks[0].stmts, first, sp, used);
    let takes = |stmt: &Stmt, position: usize| match (facts.takes_list)(stmt) {
        Some(list) => list == position,
        None => passed::any_callee(ir.convention, layout),
    };
    // The setup lasts while only its addresses are stored.
    let from = whole.blocks[0]
        .stmts
        .iter()
        .position(|stmt| match stmt {
            Stmt {
                kind: StmtKind::Assign { value, .. },
                ..
            }
            | Stmt {
                kind: StmtKind::Store { value, .. },
                ..
            } => slot(value, sp).is_none() && mentions_arguments(value, first, sp),
            stmt => stmt
                .operands()
                .into_iter()
                .any(|expr| mentions_arguments(expr, first, sp)),
        })
        .unwrap_or(from);
    if declared
        && let Some(order) = reads_in_order(&whole, from, (step, first), sp, &takes)
        && let Some(at) = below_frame(ir, sp)
        && let Some(list) = fresh_register(used)
    {
        let mut split = whole.clone();
        let mut rest = split.blocks[0].stmts.split_off(from);
        for (position, argument) in &order.passed {
            if let StmtKind::Call(Call {
                args: Some(args), ..
            }) = &mut rest[position - from].kind
            {
                args[*argument] = Expr::Load {
                    addr: Box::new(address(sp, at)),
                    width: pointer,
                    signed: false,
                };
            }
        }
        for (count, position) in order.reads.iter().enumerate().rev() {
            let next = first + step * (count as i64 + 1);
            rest.insert(
                position - from,
                set_slot(at, address(sp, next), pointer, sp),
            );
        }
        split.blocks[0]
            .stmts
            .push(set_slot(at, address(sp, first), pointer, sp));
        split
            .blocks
            .insert(1, vlk_ir::ir::Block { start, stmts: rest });
        read_arguments_from(&mut split, list, at, (pointer, first), sp);
        found.push(split);
    }
    found
}

fn set_slot(at: i64, value: Expr, width: u8, sp: u16) -> Stmt {
    Stmt::store(address(sp, at), value, width)
}

/// Reads each argument that `stmts`, a block, loads more than once into a
/// register first, where nothing on the way may write it: code that passes
/// an argument on the stack stores there what the call takes.
fn read_arguments_once(stmts: &mut Vec<Stmt>, first: i64, sp: u16, used: &mut FxHashSet<u16>) {
    fn loads<'a>(expr: &'a Expr, first: i64, sp: u16, found: &mut Vec<&'a Expr>) {
        if let Expr::Load { addr, .. } = expr
            && let Some(offset) = slot(addr, sp)
        {
            if offset >= first {
                found.push(expr);
            }
            return;
        }
        for child in vlk_ir::ir::visit::children(expr) {
            loads(child, first, sp, found);
        }
    }
    fn replace(expr: &mut Expr, load: &Expr, register: u16) {
        if expr == load {
            *expr = Expr::reg(register, 64);
            return;
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            replace(child, load, register);
        }
    }
    let mut position = 0;
    while position < stmts.len() {
        let mut found = Vec::new();
        for operand in stmts[position].operands() {
            loads(operand, first, sp, &mut found);
        }
        let again = found.into_iter().cloned().find_map(|load| {
            let end = stmts[position..]
                .iter()
                .position(|stmt| match &stmt.kind {
                    StmtKind::Store { addr, .. } => slot(addr, sp).is_none_or(|at| at >= first),
                    StmtKind::Assign { .. } => false,
                    _ => true,
                })
                .map_or(stmts.len(), |end| position + end + 1);
            let mut reads = Vec::new();
            for operand in stmts[position..end].iter().flat_map(Stmt::operands) {
                loads(operand, first, sp, &mut reads);
            }
            (reads.into_iter().filter(|read| **read == load).count() > 1).then_some((load, end))
        });
        if let Some((load, end)) = again {
            let Some(register) = fresh_register(used) else {
                return;
            };
            for operand in stmts[position..end].iter_mut().flat_map(Stmt::operands_mut) {
                replace(operand, &load, register);
            }
            stmts.insert(
                position,
                Stmt::assign(
                    RegRef {
                        index: register,
                        width: 64,
                    },
                    load,
                ),
            );
        }
        position += 1;
    }
}

/// The statements of the first block that take a list no slot keeps.
#[derive(Default)]
struct Order {
    /// Those that read an argument.
    reads: Vec<usize>,
    /// The calls that take the list past those read before, and as which
    /// argument.
    passed: Vec<(usize, usize)>,
}

/// Where the first block, from `from` on, reads the arguments from `first`
/// on, each `step` bytes past the last, once and in order, and hands on the
/// address of the next one; none when anything else in the function reads
/// them or uses their addresses. `takes` tells whether a call may take a list
/// as an argument.
fn reads_in_order(
    ir: &FunctionIr,
    from: usize,
    (step, first): (i64, i64),
    sp: u16,
    takes: &dyn Fn(&Stmt, usize) -> bool,
) -> Option<Order> {
    fn collect(expr: &Expr, first: i64, sp: u16, found: &mut Vec<Option<(i64, u8)>>) {
        if let Expr::Load { addr, width, .. } = expr
            && let Some(offset) = slot(addr, sp)
        {
            if offset >= first {
                found.push(Some((offset, *width)));
            }
            return;
        }
        match slot(expr, sp) {
            Some(offset) if offset >= first => found.push(None),
            Some(_) => {}
            None => {
                for child in vlk_ir::ir::visit::children(expr) {
                    collect(child, first, sp, found);
                }
            }
        }
    }
    let mut order = Order::default();
    for (block, contents) in ir.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if block == 0 && position < from {
                continue;
            }
            let mut found = Vec::new();
            let mut given = None;
            match stmt {
                // A variable that keeps the address, which goes when nothing
                // reads it.
                Stmt {
                    kind: StmtKind::Assign { value, .. },
                    ..
                } if slot(value, sp).is_some() => {}
                Stmt {
                    kind: StmtKind::Store { addr, value, .. },
                    ..
                } if slot(addr, sp).is_some_and(|at| at < first) && slot(value, sp).is_some() => {}
                Stmt {
                    kind:
                        StmtKind::Call(Call {
                            args: Some(args),
                            through,
                            ..
                        }),
                    ..
                } => {
                    for (argument, expr) in args.iter().enumerate() {
                        match slot(expr, sp) {
                            Some(at) if at >= first && given.is_none() && takes(stmt, argument) => {
                                given = Some((argument, at));
                            }
                            _ => collect(expr, first, sp, &mut found),
                        }
                    }
                    for expr in through.iter() {
                        collect(expr, first, sp, &mut found);
                    }
                }
                stmt => {
                    for expr in stmt.operands() {
                        collect(expr, first, sp, &mut found);
                    }
                }
            }
            match found.as_slice() {
                [] => {}
                [Some((offset, width))]
                    if block == 0
                        && i64::from(*width) <= step
                        && *offset
                            == first
                                + step * order.reads.len() as i64
                                + padding(step, *width, ir.big_endian) =>
                {
                    order.reads.push(position);
                }
                _ => return None,
            }
            if let Some((argument, at)) = given {
                if block != 0 || at != first + step * order.reads.len() as i64 {
                    return None;
                }
                order.passed.push((position, argument));
            }
        }
    }
    (!order.reads.is_empty()).then_some(order)
}

fn lowest_slot(expr: &Expr, sp: u16) -> Option<i64> {
    slot(expr, sp).or_else(|| {
        vlk_ir::ir::visit::children(expr)
            .into_iter()
            .filter_map(|expr| lowest_slot(expr, sp))
            .min()
    })
}

/// Where a slot for a pointer fits below every frame address of `ir`.
fn below_frame(ir: &FunctionIr, sp: u16) -> Option<i64> {
    let lowest = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(Stmt::operands)
        .filter_map(|expr| lowest_slot(expr, sp))
        .fold(0, i64::min);
    Some(lowest.checked_sub(8)? & !7)
}

/// Reads the pointer from its slot at `at` where the second block begins,
/// and gives the addresses of arguments from there on as so far past it.
fn read_arguments_from(
    ir: &mut FunctionIr,
    list: u16,
    at: i64,
    (pointer, first): (u8, i64),
    sp: u16,
) {
    for stmt in ir.blocks[1..].iter_mut().flat_map(|block| &mut block.stmts) {
        for expr in stmt.operands_mut() {
            find_arguments_from(expr, list, first, sp);
        }
    }
    ir.blocks[1].stmts.insert(
        0,
        Stmt::assign(
            RegRef {
                index: list,
                width: 64,
            },
            Expr::Load {
                addr: Box::new(address(sp, at)),
                width: pointer,
                signed: false,
            },
        ),
    );
}

fn mentions_arguments(expr: &Expr, first: i64, sp: u16) -> bool {
    match slot(expr, sp) {
        Some(offset) => offset >= first,
        None => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|expr| mentions_arguments(expr, first, sp)),
    }
}

/// Reads the addresses from `first` past `sp` on as so far past `register`.
fn find_arguments_from(expr: &mut Expr, register: u16, first: i64, sp: u16) {
    match slot(expr, sp) {
        Some(offset) if offset >= first => {
            let start = Expr::reg(register, 64);
            *expr = match offset - first {
                0 => start,
                past => add(start, Expr::Const(past as u64)),
            };
        }
        Some(_) => {}
        None => {
            for child in vlk_ir::ir::visit::children_mut(expr) {
                find_arguments_from(child, register, first, sp);
            }
        }
    }
}

/// The register a recovered argument is read into: one the function does
/// not use.
fn fresh_register(used: &mut FxHashSet<u16>) -> Option<u16> {
    let register =
        (vlk_ir::ir::VARIABLE_BASE..vlk_ir::ir::VALUE_BASE).find(|index| !used.contains(index))?;
    used.insert(register);
    Some(register)
}

/// `va_start` for `list` in place of the saves of the argument registers and
/// of the stores that set the list up: its inputs are the list, where the
/// arguments past the registers start, the save areas `areas` the list
/// points to, and the registers the function saves. None when the saves are
/// not exactly those it makes.
fn start(
    ir: &FunctionIr,
    list: &List,
    saves: Option<&crate::analysis::variadic::RegisterSaves>,
    areas: Vec<Expr>,
) -> Option<Stmt> {
    let mut stores = Vec::new();
    let mut guard = None;
    if let Some(saves) = saves {
        for (block, position) in &saves.stores {
            let StmtKind::Store {
                addr, value, width, ..
            } = &ir.blocks[*block].stmts[*position].kind
            else {
                return None;
            };
            stores.push((slot(addr, list.sp)?, *width, value.clone()));
        }
        if saves.guard {
            let Some(Stmt {
                kind:
                    StmtKind::Brif {
                        lhs: Expr::Bin { lhs, .. },
                        ..
                    },
                ..
            }) = ir.blocks[0].stmts.last()
            else {
                return None;
            };
            guard = Some(lhs.as_ref().clone());
        }
    }
    let saved = |register: u16| {
        stores
            .iter()
            .find(|(_, _, value)| matches!(value, Expr::Reg { index, .. } if *index == register))
            .map(|(_, _, value)| value.clone())
    };
    let arguments = ir.convention.arguments();
    let first = arguments
        .iter()
        .position(|register| saved(*register).is_some())
        .unwrap_or(arguments.len());
    let mut inputs = vec![
        address(list.sp, list.base),
        address(list.sp, list.layout.incoming(list.named)),
    ];
    inputs.extend(areas);
    for register in &arguments[first..] {
        inputs.push(saved(*register)?);
    }
    let floats = match list.layout {
        Layout::SysV | Layout::Aapcs64 | Layout::PowerPc if saves.is_some() => {
            let halves = if matches!(list.layout, Layout::PowerPc) {
                1
            } else {
                2
            };
            for register in ir.convention.float_arguments() {
                for half in 0..halves {
                    inputs.push(saved(register + half)?);
                }
            }
            ir.convention.float_arguments().len()
        }
        _ => 0,
    };
    inputs.extend(guard.clone());
    let start = Stmt::machine(
        MachineInstruction::VaStart(Start {
            layout: list.layout.ir(),
            named: u8::try_from(list.named).ok()?,
            named_floats: 0,
            first: u8::try_from(first).ok()?,
            floats: u8::try_from(floats).ok()?,
            guarded: guard.is_some(),
            again: false,
        }),
        inputs,
        Vec::new(),
    );
    // Its saves, without the stores that set up the list, are the
    // function's own.
    let expanded = vlk_ir::ir::va_list::expansion(&start, ir.big_endian)?;
    let fields = list.layout.descriptor().fields.len();
    let made = &expanded[..expanded.len().checked_sub(fields)?];
    if made.len() != stores.len()
        || !made.iter().all(|stmt| {
            let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
            else {
                return false;
            };
            let value = match value {
                Expr::Select { els, .. } if guard.is_some() => els.as_ref(),
                value => value,
            };
            slot(addr, list.sp)
                .is_some_and(|offset| stores.contains(&(offset, *width, value.clone())))
        })
    {
        return None;
    }
    Some(start)
}

/// Puts `start` where the last store that sets up the list was, in place of
/// the saves and of those stores, when nothing between them reads what they
/// write or changes what they save.
/// Whether `stmt` stores to a field of the list, or to both counts at once.
fn sets_up(list: &List, stmt: &Stmt) -> bool {
    let descriptor = list.layout.descriptor();
    matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
        if slot(addr, list.sp).is_some_and(|offset| list.fields().iter().any(|(field, size)|
            offset >= *field && offset.checked_add(i64::from(*width)).is_some_and(|end| end <= field + i64::from(*size))
        ) || descriptor.counters.is_some_and(|(at, size)| *width == size && offset == list.base + at)))
}

fn place_start(
    ir: &mut FunctionIr,
    list: &List,
    saves: Option<&crate::analysis::variadic::RegisterSaves>,
    init_blocks: usize,
    start: Stmt,
) -> bool {
    let sets_up = |stmt: &Stmt| sets_up(list, stmt);
    let mut removed: Vec<(usize, usize)> = saves
        .into_iter()
        .flat_map(|saves| saves.stores.iter().copied())
        .collect();
    if saves.is_some_and(|saves| saves.guard) {
        removed.push((0, ir.blocks[0].stmts.len() - 1));
    }
    for (block, contents) in ir.blocks.iter().enumerate().take(init_blocks) {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if sets_up(stmt) && !removed.contains(&(block, position)) {
                removed.push((block, position));
            }
        }
    }
    removed.sort_unstable();
    let (Some(&first), Some(&last)) = (removed.first(), removed.last()) else {
        return false;
    };
    let StmtKind::Machine { inputs, .. } = &start.kind else {
        return false;
    };
    let mut saved = FxHashSet::default();
    for input in inputs {
        vlk_ir::ir::visit::collect_reads(input, &mut saved);
    }
    let written: Vec<(i64, u8)> = vlk_ir::ir::va_list::expansion(&start, ir.big_endian)
        .into_iter()
        .flatten()
        .filter_map(|stmt| match stmt.kind {
            StmtKind::Store { addr, width, .. } => {
                slot(&addr, list.sp).map(|offset| (offset, width))
            }
            _ => None,
        })
        .collect();
    for (block, contents) in ir.blocks.iter().enumerate().take(last.0 + 1) {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if (block, position) <= first
                || (block, position) >= last
                || removed.contains(&(block, position))
            {
                continue;
            }
            let (writes, _) = vlk_ir::ir::visit::statement_registers(stmt);
            if writes.iter().any(|register| saved.contains(register))
                || stmt
                    .operands()
                    .into_iter()
                    .any(|expr| reads_slots(expr, list.sp, &written))
                || matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
                    if slot(addr, list.sp).is_none_or(|offset| written.iter().any(|(start, size)|
                        offset < start + i64::from(*size) && offset + i64::from(*width) > *start)))
            {
                return false;
            }
        }
    }
    let at = ir.blocks[last.0].stmts[last.1].origin();
    ir.blocks[last.0].stmts[last.1] = start.with_origin(at);
    for &(block, position) in removed.iter().rev() {
        if (block, position) != last {
            ir.blocks[block].stmts.remove(position);
        }
    }
    true
}

/// Whether a parameter of type `ty` takes one general register.
fn in_general_register(ty: &CType) -> bool {
    ty.is_pointer() || matches!(ty.integer(), Some((32 | 64, _)))
}

/// Whether a function that returns `ty` returns nothing or one number.
fn plain_result(ty: &CType) -> bool {
    *ty == CType::Void || ty.integer().is_some() || ty.is_sse_float()
}

/// Whether the function has a shape recovery handles: only plain
/// statements, parameters in general registers, a number or nothing as the
/// result, and branches that stay inside it.
fn recoverable_shape(ir: &FunctionIr) -> bool {
    if !ir.landing_pads.is_empty()
        || !plain_result(&ir.ret_type)
        || ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            !matches!(
                &stmt.kind,
                StmtKind::Assign { .. }
                    | StmtKind::Store { .. }
                    | StmtKind::Br { .. }
                    | StmtKind::Brif { .. }
                    | StmtKind::Ret { .. }
                    | StmtKind::Call(Call { args: Some(_), .. })
            )
        })
    {
        return false;
    }
    if ir.declared_signature.as_ref().is_some_and(|signature| {
        !plain_result(&signature.ret)
            || !signature
                .params
                .iter()
                .all(|(_, ty)| in_general_register(ty))
    }) {
        return false;
    }
    for (index, block) in ir.blocks.iter().enumerate() {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Br { target, .. } | StmtKind::Brif { target, .. }
                    if !ir.blocks.iter().any(|block| block.start == *target) =>
                {
                    return false;
                }
                StmtKind::Ret {
                    value:
                        Expr::Apply {
                            op: vlk_ir::ir::Operation::Results,
                            ..
                        },
                    ..
                } => return false,
                _ => {}
            }
        }
        if index + 1 == ir.blocks.len()
            && !matches!(
                block.stmts.last(),
                Some(
                    Stmt {
                        kind: StmtKind::Ret { .. },
                        ..
                    } | Stmt {
                        kind: StmtKind::Br { .. },
                        ..
                    }
                )
            )
        {
            return false;
        }
    }
    true
}

/// Replaces in `candidate` the reads of each register that the entry
/// blocks of `ir` set once to a frame address with that address, and writes
/// every frame address in one form.
fn propagate_frame_addresses(candidate: &mut FunctionIr, layout: Layout, sp: u16) {
    normalize_addresses(candidate, sp);
    if matches!(layout, Layout::Pointer { .. }) {
        let address = vlk_arch::arch::pointer_bytes(candidate.isa) * 8;
        let arguments = candidate.convention.arguments();
        forward(&mut candidate.blocks[0].stmts, arguments, (sp, address));
    }
    // Propagate frame addresses only when their definition is unique.
    let ir = candidate.clone();
    let mut aliases = Vec::new();
    let entry_blocks = if matches!(layout, Layout::SysV) { 3 } else { 1 };
    let entry_contents = ir.blocks.iter().enumerate().take(entry_blocks);
    for (block, contents) in entry_contents {
        if block == 1 && matches!(layout, Layout::SysV) {
            continue;
        }
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.width == 64
                && slot(value, sp).is_some()
                && ir
                    .blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .filter(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, dest.index))
                    .count()
                    == 1
            {
                if ir
                    .blocks
                    .iter()
                    .enumerate()
                    .take(block + 1)
                    .any(|(b, contents)| {
                        contents.stmts.iter().enumerate().any(|(p, stmt)| {
                            (b < block || p < position)
                                && vlk_ir::ir::visit::statement_reads(stmt).contains(&dest.index)
                        })
                    })
                {
                    continue;
                }
                aliases.push((dest.index, value.clone()));
            }
        }
    }
    for stmt in candidate
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        vlk_ir::ir::visit::replace_reads(stmt, &aliases);
    }
    normalize_addresses(candidate, sp);
}

/// Reads each register of `held` as its value, where the read takes at least
/// the `address` bits of an address.
fn replace_whole(expr: &mut Expr, held: &[(u16, Expr)], address: u8) {
    if let Expr::Reg { index, width } = expr {
        if *width >= address
            && let Some((_, value)) = held.iter().find(|(register, _)| register == index)
        {
            *expr = value.clone();
        }
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        replace_whole(child, held, address);
    }
}

/// Reads the registers `stmts`, a block, sets to frame addresses, and to one
/// of `arguments` that nothing wrote before, as what they are set to, up to
/// the next write of either. `address` is the bits of an address.
fn forward(stmts: &mut [Stmt], arguments: &[u16], (sp, address): (u16, u8)) {
    let mut held: Vec<(u16, Expr)> = Vec::new();
    let mut written: FxHashSet<u16> = FxHashSet::default();
    for stmt in stmts {
        for expr in stmt.operands_mut() {
            replace_whole(expr, &held, address);
            if let Some(offset) = slot(expr, sp) {
                *expr = self::address(sp, offset);
            }
        }
        let writes = vlk_ir::ir::visit::statement_writes(stmt);
        held.retain(|(register, value)| {
            !writes.contains(register)
                && !matches!(value, Expr::Reg { index, .. } if writes.contains(index))
        });
        written.extend(writes);
        if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
            && dest.width >= address
            && (slot(value, sp).is_some()
                || matches!(value, Expr::Reg { index, width }
                    if *width >= address
                        && arguments.contains(index)
                        && !written.contains(index)))
        {
            held.push((dest.index, value.clone()));
        }
    }
}

/// The registers and frame bytes as the first blocks of `candidate` leave
/// them, or nothing when a statement there is not understood.
fn initial_state(
    ir: &FunctionIr,
    candidate: &FunctionIr,
    layout: Layout,
    sp: u16,
    init_blocks: usize,
) -> Option<State> {
    let mut initial = State::new(candidate);
    let dummy = List {
        floating: false,
        pair: false,
        layout,
        base: 0,
        sp,
        named: ir.params.len() as i64,
    };
    for block in candidate.blocks.iter().take(init_blocks) {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    let value = initial
                        .eval(value, &dummy, None)
                        .unwrap_or(Expr::reg(UNKNOWN, 64));
                    let value = match dest.width {
                        32 => dummy.low_word(value),
                        64 => value,
                        _ => return None,
                    };
                    initial.regs.insert(dest.index, value);
                }
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let Some(addr) = initial.eval(addr, &dummy, None) else {
                        return None;
                    };
                    let Some(offset) = slot(&addr, sp) else {
                        return None;
                    };
                    let value = initial
                        .eval(value, &dummy, None)
                        .unwrap_or(Expr::reg(UNKNOWN, 64));
                    if initial.store(offset, *width, value).is_none() {
                        return None;
                    }
                }
                StmtKind::Brif { .. } | StmtKind::Br { .. } => {}
                _ => return None,
            }
        }
    }
    Some(initial)
}

/// The save areas `saves` fills, as `va_start` takes them, when it saves
/// every register past the named ones.
fn save_areas(
    ir: &FunctionIr,
    saves: Option<&crate::analysis::variadic::RegisterSaves>,
    list: &List,
) -> Option<Vec<Expr>> {
    if matches!(list.layout, Layout::Stack { .. }) {
        return Some(Vec::new());
    }
    let saves = saves?;
    if saves.unnamed != ir.convention.arguments()[ir.params.len()..] {
        return None;
    }
    let saved = |register| {
        saves.stores.iter().find_map(|(block, position)| {
            match &ir.blocks[*block].stmts[*position].kind {
                StmtKind::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    ..
                } if *index == register => slot(addr, list.sp),
                _ => None,
            }
        })
    };
    let area = |offset: i64| address(list.sp, offset);
    match list.layout {
        // The list starts at the save of the first unnamed register.
        Layout::Stack { .. } | Layout::Pointer { .. } => Some(Vec::new()),
        // No named argument is a float, and the save area starts with r3.
        Layout::PowerPc => Some(vec![area(saved(ir.convention.arguments()[0])?)]),
        Layout::SysV => {
            let gp = saved(*saves.unnamed.first()?)?.checked_sub(list.named * 8)?;
            let fp = saved(ir.convention.float_arguments()[0])?;
            (gp.checked_add(48) == Some(fp)).then(|| vec![area(gp)])
        }
        Layout::Aapcs64 => {
            let gp = saved(*saves.unnamed.first()?)?;
            let fp = saved(ir.convention.float_arguments()[0])?;
            Some(vec![
                area(gp.checked_add((8 - list.named) * 8)?),
                area(fp.checked_add(128)?),
            ])
        }
    }
}

/// The save areas the list the entry blocks set up points to, as
/// `va_start` takes them, when that list is the one `va_start` makes.
fn initial_areas(ir: &FunctionIr, initial: &State, list: &List) -> Option<Vec<Expr>> {
    if matches!(list.layout, Layout::Stack { .. }) {
        return Some(Vec::new());
    }
    let saves = crate::analysis::variadic::register_saves(ir)?;
    let areas = save_areas(ir, Some(&saves), list)?;
    if saves.stores.iter().any(|(block, position)| {
        let StmtKind::Store {
            addr, value, width, ..
        } = &ir.blocks[*block].stmts[*position].kind
        else {
            return true;
        };
        let Some(offset) = slot(addr, list.sp) else {
            return true;
        };
        initial.read(offset, *width) != State::default().eval(value, list, None)
    }) {
        return None;
    }
    let descriptor = list.layout.descriptor();
    let counts = match list.layout {
        Layout::SysV => [list.named * 8, 48],
        Layout::Aapcs64 => [(list.named - 8) * 8, -128],
        Layout::PowerPc => [list.named, 0],
        Layout::Stack { .. } | Layout::Pointer { .. } => return Some(areas),
    };
    let counted = descriptor.offsets.iter().zip(counts).all(|(field, count)| {
        field.is_some_and(|field| {
            initial.read(list.base + field, descriptor.counter) == Some(list.counter(count))
        })
    });
    let pointed = areas.iter().zip(descriptor.tops).all(|(area, field)| {
        initial.read(list.base + field, descriptor.pointer).as_ref() == Some(area)
    });
    (counted && pointed).then_some(areas)
}

fn mentions_list(expr: &Expr, list: &List) -> bool {
    if let Some(offset) = slot(expr, list.sp)
        && offset >= list.base
        && offset < list.base + list.layout.descriptor().size
    {
        return true;
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .any(|expr| mentions_list(expr, list))
}

struct Access {
    positions: FxHashSet<(usize, usize)>,
    stop: (usize, usize),
    replacement: Stmt,
    writes: FxHashSet<(i64, u8)>,
    registers: FxHashSet<u16>,
    /// Statements on the way that stay.
    kept: FxHashSet<(usize, usize)>,
    /// The definitions outside the expansion that only it reads.
    dropped: Vec<(usize, usize)>,
}

fn trace(
    ir: &FunctionIr,
    list: &List,
    start: (usize, usize),
    offset: i64,
    seed: Option<&Seed>,
) -> Option<Access> {
    let mut state = State::new(ir);
    if let Some(seed) = seed {
        state.memory.extend(seed.frame.iter().cloned());
        state.regs.extend(seed.values.iter().cloned());
        state.symbols = seed.symbols.clone();
        state.bits = seed.bits;
    }
    let descriptor = list.layout.descriptor();
    state
        .memory
        .insert((list.stack(), descriptor.pointer), Expr::reg(STACK, 64));
    if let Some(field) = list.offset() {
        state
            .memory
            .insert((field, descriptor.counter), list.counter(offset));
    }
    let top_field = list.base + descriptor.tops[usize::from(list.floating)];
    let in_register = list.in_registers(offset);
    if list.layout.has_register_area() {
        state
            .memory
            .insert((top_field, descriptor.pointer), Expr::reg(TOP, 64));
    }
    let (overflow, past_overflow) = list.overflow();
    let expected = if in_register {
        list.saved(offset)
    } else {
        overflow
    };
    let mut positions = FxHashSet::default();
    // Statements on the way that neither read nor write what the list's
    // statements compute stay as they are.
    let mut kept = FxHashSet::default();
    let mut opaque = FxHashSet::default();
    let (mut block, mut skip) = start;
    for _ in 0..32 {
        let mut next = block.checked_add(1);
        let Some(contents) = ir.blocks.get(block) else {
            return None;
        };
        for (position, stmt) in contents.stmts.iter().enumerate().skip(skip) {
            if seed.is_some_and(|seed| seed.setup.contains(&(block, position))) {
                kept.insert((block, position));
                continue;
            }
            if state.argument.is_none() && state.independent(stmt, list, &opaque) {
                vlk_ir::ir::visit::for_each_write(stmt, |index| {
                    opaque.insert(index);
                });
                kept.insert((block, position));
                continue;
            }
            if vlk_ir::ir::visit::statement_reads(stmt)
                .iter()
                .any(|index| opaque.contains(index))
            {
                return None;
            }
            let mut replacement = stmt.clone();
            let mut failed = false;
            for operand in replacement.operands_mut() {
                match state.eval(operand, list, Some(&expected)) {
                    Some(value) => *operand = value,
                    None => {
                        failed = true;
                        break;
                    }
                }
            }
            if failed {
                return None;
            }
            if state.argument.is_some() {
                if let Some(field) = list.offset()
                    && state.read(field, descriptor.counter)
                        != Some(list.counter(list.after(offset)))
                {
                    return None;
                }
                let stack = if in_register {
                    Expr::reg(STACK, 64)
                } else {
                    past_overflow
                };
                if state.read(list.stack(), descriptor.pointer).as_ref() != Some(&stack) {
                    let stored = state.stored_back(ir, list, (block, position), &stack)?;
                    positions.insert((block, stored));
                }
                return Some(Access {
                    positions,
                    kept,
                    stop: (block, position),
                    replacement,
                    writes: state.writes,
                    registers: state.registers,
                    dropped: seed
                        .map(|seed| seed.definitions.clone())
                        .unwrap_or_default(),
                });
            }
            if !positions.insert((block, position)) {
                return None;
            }
            match replacement.kind {
                StmtKind::Assign { dest, value, .. } if matches!(dest.width, 32 | 64) => {
                    let value = if dest.width == 32 {
                        list.low_word(value)
                    } else {
                        value
                    };
                    state.regs.insert(dest.index, value);
                    state.registers.insert(dest.index);
                }
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let Some(offset) = slot(&addr, list.sp) else {
                        return None;
                    };
                    if list.fields().iter().any(|(field, size)| {
                        offset
                            .checked_add(i64::from(width))
                            .is_none_or(|end| offset < field + i64::from(*size) && end > *field)
                    }) && !((Some(offset) == list.offset() && width == descriptor.counter)
                        || (offset == list.stack() && width == descriptor.pointer))
                    {
                        return None;
                    }
                    let value = match value {
                        Expr::Const(value) => {
                            Expr::Const(value & vlk_ir::ir::semantics::mask(u32::from(width) * 8))
                        }
                        value => value,
                    };
                    if state.store(offset, width, value).is_none() {
                        return None;
                    }
                }
                StmtKind::Br { target, .. } => {
                    next = ir.blocks.iter().position(|block| block.start == target);
                    break;
                }
                StmtKind::Brif {
                    cond,
                    lhs: Expr::Const(lhs),
                    rhs: Expr::Const(rhs),
                    target,
                    ..
                } => {
                    let bits = match &stmt.kind {
                        StmtKind::Brif { lhs, rhs, .. } => {
                            vlk_ir::ir::semantics::operand_width(lhs, rhs)
                        }
                        _ => 64,
                    };
                    if vlk_ir::ir::semantics::holds(cond, lhs, rhs, bits) {
                        next = ir.blocks.iter().position(|block| block.start == target);
                    }
                    break;
                }
                _ => return None,
            }
        }
        let Some(next) = next else {
            return None;
        };
        block = next;
        skip = 0;
    }
    None
}

/// Adds to `positions` each block that only branches into the expansion
/// between `start` and `stop`: a path no valid offset takes can still
/// enter it, and the checks for outside predecessors must count it.
fn add_empty_paths(
    ir: &FunctionIr,
    start: usize,
    stop: (usize, usize),
    positions: &mut FxHashSet<(usize, usize)>,
) {
    let mut targets: FxHashSet<u64> = positions
        .iter()
        .filter(|(block, _)| *block != start)
        .map(|(block, _)| ir.blocks[*block].start)
        .chain(std::iter::once(ir.blocks[stop.0].start))
        .collect();
    loop {
        let before = positions.len();
        for (block, contents) in ir.blocks.iter().enumerate() {
            if block == 0 || block == start || block == stop.0 {
                continue;
            }
            if let [
                Stmt {
                    kind: StmtKind::Br { target, .. },
                    ..
                },
            ] = contents.stmts.as_slice()
                && targets.contains(target)
            {
                positions.insert((block, 0));
                targets.insert(contents.start);
            }
        }
        if positions.len() == before {
            break;
        }
    }
}

impl Access {
    /// Whether a statement outside the expansion reads a register or a
    /// stack slot that only the expansion defines.
    fn used_outside(&self, ir: &FunctionIr, list: &List, live: &[bool]) -> bool {
        // Every deleted definition must be used entirely inside the
        // expansion. The list is left as `va_arg` leaves it, for the next
        // access to read.
        let temporaries: Vec<_> = self
            .writes
            .iter()
            .filter(|(offset, _)| !list.fields().iter().any(|(field, _)| field == offset))
            .copied()
            .collect();
        for (b, block) in ir.blocks.iter().enumerate() {
            if !live[b] {
                continue;
            }
            for (p, stmt) in block.stmts.iter().enumerate() {
                if self.positions.contains(&(b, p)) || self.dropped.contains(&(b, p)) {
                    continue;
                }
                let stmt = if (b, p) == self.stop {
                    &self.replacement
                } else {
                    stmt
                };
                if (b, p) == self.stop
                    && vlk_ir::ir::visit::statement_reads(stmt)
                        .iter()
                        .any(|index| self.registers.contains(index))
                {
                    return true;
                }
                if stmt
                    .operands()
                    .into_iter()
                    .any(|expr| references_ranges(expr, list.sp, &temporaries))
                {
                    return true;
                }
                if stmt
                    .operands()
                    .into_iter()
                    .any(|expr| reads_slots(expr, list.sp, &temporaries))
                {
                    return true;
                }
            }
        }
        // A register the replacement writes holds the argument from there.
        self.registers.iter().any(|register| {
            !vlk_ir::ir::visit::statement_writes_register(&self.replacement, *register)
                && self.read_after_stop(ir, *register)
        })
    }

    /// The blocks control may still reach once the expansion replaces the
    /// access from block `start`: the branches it takes in go with it, and
    /// `start` leads where it stops.
    fn live_blocks(&self, ir: &FunctionIr, start: usize) -> Vec<bool> {
        // A jump to where the code does not say may reach any block.
        if ir.blocks.iter().any(|block| {
            matches!(
                block.stmts.last(),
                Some(Stmt {
                    kind: StmtKind::BrIndirect { .. },
                    ..
                })
            )
        }) {
            return vec![true; ir.blocks.len()];
        }
        let mut successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
        for (block, next) in successors.iter_mut().enumerate() {
            let len = ir.blocks[block].stmts.len();
            if len > 0
                && self.positions.contains(&(block, len - 1))
                && (block, len - 1) != self.stop
            {
                next.clear();
            }
        }
        successors[start].push(self.stop.0);
        vlk_ir::ir::cfg::reach(&successors)
    }

    /// Whether a statement that stays reads `register` as the expansion
    /// leaves it, on some path from where it stops.
    fn read_after_stop(&self, ir: &FunctionIr, register: u16) -> bool {
        let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
        let mut seen = FxHashSet::default();
        let mut pending = vec![(self.stop.0, self.stop.1 + 1)];
        while let Some((block, from)) = pending.pop() {
            let mut killed = false;
            for (position, stmt) in ir.blocks[block].stmts.iter().enumerate().skip(from) {
                if self.positions.contains(&(block, position))
                    || self.dropped.contains(&(block, position))
                {
                    continue;
                }
                if (block, position) == self.stop {
                    killed = true;
                    break;
                }
                if vlk_ir::ir::visit::statement_reads(stmt).contains(&register) {
                    return true;
                }
                if vlk_ir::ir::visit::statement_writes_register(stmt, register) {
                    killed = true;
                    break;
                }
            }
            if !killed {
                for next in &successors[block] {
                    if seen.insert(*next) {
                        pending.push((*next, 0));
                    }
                }
            }
        }
        false
    }
}

/// Whether a block that stays live enters the removed blocks or the stop
/// other than through them or `start`.
fn entered_from_outside(
    ir: &FunctionIr,
    start: usize,
    stop: usize,
    removed: &FxHashSet<usize>,
    live: &[bool],
) -> bool {
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    removed
        .iter()
        .copied()
        .chain(std::iter::once(stop))
        .any(|block| {
            block == start
                || block == 0
                || successors.iter().enumerate().any(|(pred, next)| {
                    live[pred] && pred != start && !removed.contains(&pred) && next.contains(&block)
                })
        })
}

/// What registers hold on entry to each pass of a loop that walks the list.
#[derive(Clone)]
struct Seed {
    /// Registers with their values in terms of the list pointer and the
    /// registers of `symbols`.
    values: Vec<(u16, Expr)>,
    symbols: FxHashSet<u16>,
    bits: u32,
    /// Where the registers are set before the loop.
    definitions: Vec<(usize, usize)>,
    /// Frame slots outside the list with the values they hold where the
    /// access starts.
    frame: Vec<((i64, u8), Expr)>,
    /// Stores of the setup on the way, which stay.
    setup: Vec<(usize, usize)>,
}

fn reads_any(expr: &Expr, registers: &FxHashSet<u16>, also: u16) -> bool {
    match expr {
        Expr::Reg { index, .. } => *index == also || registers.contains(index),
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads_any(child, registers, also)),
    }
}

/// `expr` modulo 2^bits as a sum of its terms, the list pointer first and
/// the constant last.
fn canonical(expr: &Expr, bits: u32) -> Expr {
    let form = crate::passes::induction::affine(expr, bits);
    let mut terms = form.terms;
    terms.sort_by_key(|(atom, _)| !matches!(atom, Expr::Reg { index, .. } if *index == STACK));
    let mut sum: Option<Expr> = None;
    for (atom, coefficient) in terms {
        let atom = match atom {
            Expr::Reg { index: STACK, .. } => Expr::reg(STACK, 64),
            atom => atom,
        };
        let term = if coefficient == 1 {
            atom
        } else {
            Expr::bin(BinOp::Mul, atom, Expr::Const(coefficient))
        };
        sum = Some(match sum {
            None => term,
            Some(sum) => Expr::bin(BinOp::Add, sum, term),
        });
    }
    match (sum, form.constant) {
        (None, constant) => Expr::Const(constant),
        (Some(sum), 0) => sum,
        (Some(sum), constant) => Expr::bin(BinOp::Add, sum, Expr::Const(constant)),
    }
}

/// The seed for a loop headed by `header` that stores the list pointer
/// back on every pass: the store, in the header, writes a sum of registers
/// that each pass steps by constants, so on entry to each pass the list
/// holds that sum less one pass's steps. The registers of the sum are set
/// in the block that enters the loop, and there that sum is the pointer
/// read from the list.
fn loop_seed(ir: &FunctionIr, list: &List, header: usize) -> Option<Seed> {
    use crate::passes::induction::{Affine, affine};
    let Layout::Pointer { word, .. } = list.layout else {
        return None;
    };
    let bits = u32::from(word) * 8;
    let field = list.stack();
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let (body, latches, entries) = loop_blocks(&cfg, header);
    let ([latch], [entry]) = (latches.as_slice(), entries.as_slice()) else {
        return None;
    };
    let dominates = |a: usize, b: usize| cfg.dominators().dominates(a, b);
    let touches_field = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store { addr, width, .. } => slot(addr, list.sp).is_none_or(|offset| {
            offset < field + i64::from(word) && offset + i64::from(*width) > field
        }),
        StmtKind::Call(_) | StmtKind::Machine { .. } | StmtKind::Unsupported { .. } => true,
        _ => false,
    };
    let stores: Vec<(usize, usize)> = body
        .iter()
        .flat_map(|block| {
            ir.blocks[*block]
                .stmts
                .iter()
                .enumerate()
                .filter(|(_, stmt)| touches_field(stmt))
                .map(move |(position, _)| (*block, position))
        })
        .collect();
    let [(store_block, store_at)] = stores.as_slice() else {
        return None;
    };
    let StmtKind::Store {
        addr, value, width, ..
    } = &ir.blocks[*store_block].stmts[*store_at].kind
    else {
        return None;
    };
    if *store_block != header
        || *width != word
        || slot(addr, list.sp) != Some(field)
        || vlk_ir::ir::visit::reads_memory(value)
    {
        return None;
    }
    let writes = |register: u16, inside: bool| -> Vec<(usize, usize)> {
        let mut found = Vec::new();
        for (block, contents) in ir.blocks.iter().enumerate() {
            if body.contains(&block) != inside {
                continue;
            }
            for (position, stmt) in contents.stmts.iter().enumerate() {
                vlk_ir::ir::visit::for_each_write(stmt, |written| {
                    if written == register {
                        found.push((block, position));
                    }
                });
            }
        }
        found
    };
    let stored = affine(value, bits);
    // The sum less one pass's steps.
    let mut previous = stored.constant;
    for (atom, coefficient) in &stored.terms {
        let Expr::Reg { index, .. } = atom else {
            return None;
        };
        match writes(*index, true).as_slice() {
            [] => {}
            [(block, position)] => {
                let StmtKind::Assign { dest, value, .. } = &ir.blocks[*block].stmts[*position].kind
                else {
                    return None;
                };
                let step = affine(value, bits);
                if u32::from(dest.width) < bits
                    || !matches!(step.terms.as_slice(), [(Expr::Reg { index: stepped, .. }, 1)] if stepped == index)
                    || !dominates(*block, *latch)
                    || (*block == header && *position < *store_at)
                {
                    return None;
                }
                previous = previous.wrapping_sub(coefficient.wrapping_mul(step.constant));
            }
            _ => return None,
        }
    }
    // On entry, each register of the sum holds what the entering block
    // set from the pointer it read from the list.
    let read = Expr::Load {
        addr: Box::new(address(list.sp, field)),
        width: word,
        signed: false,
    };
    let mut entered = Affine {
        terms: Vec::new(),
        constant: previous,
    };
    let mut solved = None;
    let mut symbols = FxHashSet::default();
    for (atom, coefficient) in &stored.terms {
        let Expr::Reg { index, .. } = atom else {
            return None;
        };
        let set_at = writes(*index, false);
        let [(block, position)] = set_at.as_slice() else {
            return None;
        };
        let StmtKind::Assign { dest, value, .. } = &ir.blocks[*block].stmts[*position].kind else {
            return None;
        };
        if *block != *entry
            || u32::from(dest.width) < bits
            || ir.blocks[*block].stmts[position + 1..]
                .iter()
                .any(&touches_field)
        {
            return None;
        }
        let mut set = affine(value, bits);
        for (atom, _) in &mut set.terms {
            if let Expr::Load { addr, width, .. } = atom
                && *width == word
                && slot(addr, list.sp) == Some(field)
            {
                *atom = read.clone();
            }
        }
        if set.terms.iter().any(|(atom, _)| *atom != read) {
            return None;
        }
        if set.terms.is_empty() {
            symbols.insert(*index);
        } else if *coefficient == 1 && solved.is_none() {
            solved = Some((*index, (*block, *position)));
        } else {
            return None;
        }
        for (atom, part) in set.terms {
            entered.terms.push((atom, part.wrapping_mul(*coefficient)));
        }
        entered.constant = entered
            .constant
            .wrapping_add(set.constant.wrapping_mul(*coefficient));
    }
    let read_once: u64 = entered
        .terms
        .iter()
        .map(|(_, part)| *part)
        .fold(0, u64::wrapping_add);
    let mask = vlk_ir::ir::semantics::mask(bits);
    if read_once & mask != 1 || entered.constant & mask != 0 {
        return None;
    }
    let (register, definition) = solved?;
    // The register is the list pointer less the rest of the sum.
    let mut value = Expr::reg(STACK, 64);
    for (atom, coefficient) in &stored.terms {
        if matches!(atom, Expr::Reg { index, .. } if *index == register) {
            continue;
        }
        value = Expr::bin(
            BinOp::Sub,
            value,
            Expr::bin(BinOp::Mul, atom.clone(), Expr::Const(*coefficient)),
        );
    }
    value = Expr::bin(BinOp::Sub, value, Expr::Const(previous));
    Some(Seed {
        values: vec![(register, canonical(&value, bits))],
        symbols,
        bits,
        definitions: vec![definition],
        frame: Vec::new(),
        setup: Vec::new(),
    })
}

/// The blocks of the loop headed by `header`, the blocks of it that branch
/// back to the header, and the blocks outside it that enter it.
fn loop_blocks(
    cfg: &vlk_ir::ir::cfg::Cfg,
    header: usize,
) -> (FxHashSet<usize>, Vec<usize>, Vec<usize>) {
    let (successors, predecessors) = (&cfg.successors, &cfg.predecessors);
    let reach = |edges: &[Vec<usize>]| {
        let mut seen = FxHashSet::default();
        let mut pending = edges[header].clone();
        while let Some(block) = pending.pop() {
            if seen.insert(block) {
                pending.extend(edges[block].iter().copied());
            }
        }
        seen
    };
    let forward = reach(successors);
    let body: FxHashSet<usize> = reach(predecessors)
        .into_iter()
        .filter(|block| forward.contains(block))
        .collect();
    let (latches, entries) = predecessors[header]
        .iter()
        .copied()
        .partition(|block| body.contains(block));
    (body, latches, entries)
}

/// What a register holds of the list: the field at an offset from the stack
/// pointer and of a width in bytes, plus `past`, modulo the field's width.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Held {
    field: (i64, u8),
    past: u64,
}

/// What each register holds of the list; under `true` when it has no bit
/// set above the field's width either.
type Known = FxHashMap<(u16, bool), Held>;

impl Held {
    fn bits(self) -> u32 {
        u32::from(self.field.1) * 8
    }

    fn mask(self) -> u64 {
        vlk_ir::ir::semantics::mask(self.bits())
    }

    fn moved(self, by: u64) -> Self {
        Held {
            past: self.past.wrapping_add(by) & self.mask(),
            ..self
        }
    }

    /// The same value read from the list.
    fn read(self, sp: u16) -> Expr {
        let (offset, width) = self.field;
        let load = Expr::Load {
            addr: Box::new(address(sp, offset)),
            width,
            signed: false,
        };
        if self.past == 0 {
            return load;
        }
        let past = vlk_ir::ir::semantics::sign_extend(self.past, self.bits());
        let moved = Expr::bin(BinOp::Add, load, Expr::Const(past as u64));
        if self.bits() == 64 {
            moved
        } else {
            Expr::bin(BinOp::And, moved, Expr::Const(self.mask()))
        }
    }
}

/// What `expr` holds of the list, where registers hold what `known` says,
/// and whether it has no bit set above the field's width.
fn held(expr: &Expr, list: &List, known: &Known) -> Option<(Held, bool)> {
    match expr {
        Expr::Load {
            addr,
            width,
            signed,
        } => {
            let field = (slot(addr, list.sp)?, *width);
            list.fields()
                .contains(&field)
                .then_some((Held { field, past: 0 }, !signed || *width == 8))
        }
        Expr::SignExtend { value, width } => {
            let (held, _) = held(value, list, known)?;
            (*width >= held.field.1).then_some((held, held.bits() == 64))
        }
        Expr::Reg { index, width } => {
            let exact = known.get(&(*index, true));
            let held = *exact.or_else(|| known.get(&(*index, false)))?;
            let width = u32::from(*width);
            (width >= held.bits()).then_some((held, exact.is_some() || width == held.bits()))
        }
        Expr::Bin { op, lhs, rhs } => {
            let Expr::Const(constant) = **rhs else {
                return None;
            };
            let (held, exact) = held(lhs, list, known)?;
            match op {
                BinOp::Add => Some((held.moved(constant), held.bits() == 64)),
                BinOp::And if constant & held.mask() == held.mask() => {
                    Some((held, exact || constant == held.mask()))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// What the registers hold of the list after `stmt`. `addressed` says that
/// a store may reach the list through an address the code took of it.
fn step_held(stmt: &Stmt, list: &List, addressed: bool, known: &mut Known) {
    let set = |known: &mut Known, register: u16, held: Held, exact: bool| {
        known.insert((register, false), held);
        if exact {
            known.insert((register, true), held);
        }
    };
    match stmt {
        Stmt {
            kind: StmtKind::Assign { dest, value, .. },
            ..
        } => {
            let width = u32::from(dest.width);
            let now = held(value, list, known).filter(|(held, _)| width >= held.bits());
            known.retain(|(register, _), _| *register != dest.index);
            if let Some((held, exact)) = now {
                set(known, dest.index, held, exact || width == held.bits());
            }
        }
        Stmt {
            kind: StmtKind::Store {
                addr, value, width, ..
            },
            ..
        } => {
            let Some(offset) = slot(addr, list.sp) else {
                if addressed {
                    known.clear();
                }
                return;
            };
            let field = (offset, *width);
            let stored = held(value, list, known).filter(|(held, _)| held.field == field);
            known.retain(|_, held| {
                let (start, size) = held.field;
                if offset >= start + i64::from(size) || offset + i64::from(*width) <= start {
                    return true;
                }
                // The field moves, and what it held lies that far back.
                let Some((stored, _)) = stored else {
                    return false;
                };
                *held = held.moved(stored.past.wrapping_neg());
                true
            });
            if let Expr::Reg { index, width: read } = value
                && *index != list.sp
                && u32::from(*read) >= u32::from(*width) * 8
                && list.fields().contains(&field)
                && !known.contains_key(&(*index, false))
            {
                set(known, *index, Held { field, past: 0 }, *width == 8);
            }
        }
        stmt => vlk_ir::ir::visit::for_each_write(stmt, |index| {
            known.retain(|(register, _), _| *register != index);
        }),
    }
}

/// Whether a store whose address does not say so may reach the list.
fn list_reached(ir: &FunctionIr, list: &List) -> bool {
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| match stmt {
            // The fields point to arguments, and one may point just past the
            // saved ones, where the list may start.
            Stmt {
                kind: StmtKind::Store { addr, value, .. },
                ..
            } => match slot(addr, list.sp) {
                Some(offset) => !list.holds(offset) && takes_address(value, list),
                None => takes_address(addr, list) || takes_address(value, list),
            },
            stmt => stmt
                .operands()
                .into_iter()
                .any(|expr| takes_address(expr, list)),
        })
}

/// Reads each field of the list from the list where a register holds it, as
/// optimized code keeps fields in registers over several arguments: every
/// access then reads and writes the list alone.
fn read_from_list(ir: &mut FunctionIr, list: &List) {
    let addressed = list_reached(ir, list);
    let entry = vlk_ir::ir::cfg::forward(
        &mut vlk_ir::ir::cfg::analysis(
            |known: &mut Known, _, stmt| step_held(stmt, list, addressed, known),
            vlk_ir::ir::cfg::agree,
        ),
        &ir.blocks,
        &vlk_ir::ir::cfg::Cfg::of(ir),
        [(0, Known::default())],
    );
    let used = used_bits(ir);
    let mut leaving = Vec::new();
    for (block, known) in ir.blocks.iter_mut().zip(&entry) {
        let mut known = known.clone().unwrap_or_default();
        for stmt in &mut block.stmts {
            let original = stmt.clone();
            for (operand, kept) in stmt
                .operands_mut()
                .into_iter()
                .zip(kept_bits(&original, &used))
            {
                replace_held(operand, kept, list, &known);
            }
            if let (
                Stmt {
                    kind: StmtKind::Brif { cond, lhs, rhs, .. },
                    ..
                },
                Stmt {
                    kind:
                        StmtKind::Brif {
                            lhs: left,
                            rhs: right,
                            ..
                        },
                    ..
                },
            ) = (&*stmt, &original)
                && !same_comparison(*cond, (left, right), (lhs, rhs))
            {
                *stmt = original.clone();
            }
            step_held(&original, list, addressed, &mut known);
        }
        leaving.push(known);
    }
    // Where only some of the ways into a block leave a register holding a
    // field, those ways set it from the list last.
    let live = vlk_ir::ir::cfg::live_in(ir);
    let successors = vlk_ir::ir::cfg::Cfg::of(ir).successors;
    for (index, known) in leaving.into_iter().enumerate() {
        let mut lost: Vec<(u16, Held)> = known
            .iter()
            .filter(|((register, exact), held)| {
                (*exact || used.get(register).copied().unwrap_or(0) & !held.mask() == 0)
                    && successors[index].iter().any(|next| {
                        live[*next].contains(register)
                            && entry[*next]
                                .as_ref()
                                .is_none_or(|entry| !entry.contains_key(&(*register, false)))
                    })
            })
            .map(|((register, _), held)| (*register, *held))
            // Unless the block already reads it so.
            .filter(|(register, now)| {
                let last = ir.blocks[index]
                    .stmts
                    .iter()
                    .rev()
                    .find(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, *register));
                !matches!(last, Some(Stmt { kind: StmtKind::Assign { value, .. }, .. })
                    if held(value, list, &Known::default()).is_some_and(|(read, _)| read == *now))
            })
            .collect();
        lost.sort_unstable_by_key(|(register, _)| *register);
        lost.dedup();
        let stmts = &mut ir.blocks[index].stmts;
        let end = match stmts.last() {
            Some(
                Stmt {
                    kind: StmtKind::Assign { .. },
                    ..
                }
                | Stmt {
                    kind: StmtKind::Store { .. },
                    ..
                },
            )
            | None => stmts.len(),
            Some(_) => stmts.len() - 1,
        };
        stmts.splice(
            end..end,
            lost.into_iter()
                .map(|(index, held)| Stmt::assign(RegRef { index, width: 64 }, held.read(list.sp))),
        );
    }
}

/// The bits of each operand of `stmt` that count, where `used` gives those
/// of each register that anything reads.
fn kept_bits(stmt: &Stmt, used: &FxHashMap<u16, u64>) -> Vec<u64> {
    use vlk_ir::ir::semantics::mask;
    match stmt {
        Stmt {
            kind: StmtKind::Assign { dest, .. },
            ..
        } => {
            let used = used.get(&dest.index).copied().unwrap_or(0);
            vec![used & mask(u32::from(dest.width))]
        }
        Stmt {
            kind: StmtKind::Store { value, width, .. },
            ..
        } => stmt
            .operands()
            .into_iter()
            .map(|operand| {
                if std::ptr::eq(operand, value) {
                    mask(u32::from(*width) * 8)
                } else {
                    u64::MAX
                }
            })
            .collect(),
        stmt => stmt.operands().into_iter().map(|_| u64::MAX).collect(),
    }
}

/// The bits of `expr`'s operands that count where only `kept` of `expr` do.
fn kept_below(expr: &Expr, kept: u64) -> u64 {
    use vlk_ir::ir::semantics::mask;
    // The bits a carry or a shift can bring into those kept.
    let below = mask(64 - kept.leading_zeros());
    match expr {
        Expr::Bin { op, rhs, .. } => match (op, rhs.as_ref()) {
            (BinOp::And, Expr::Const(constant)) => kept & constant,
            (BinOp::And | BinOp::Or | BinOp::Xor, _) => kept,
            (BinOp::Add | BinOp::Sub | BinOp::Mul, _) => below,
            (BinOp::Shl, Expr::Const(by)) if *by < 64 => kept >> by,
            _ => u64::MAX,
        },
        Expr::SignExtend { width, .. } => mask(u32::from(*width) * 8),
        _ => u64::MAX,
    }
}

/// The bits of each register that something reads, through the registers
/// they pass on to.
fn used_bits(ir: &FunctionIr) -> FxHashMap<u16, u64> {
    fn collect(expr: &Expr, kept: u64, used: &mut FxHashMap<u16, u64>) {
        if let Expr::Reg { index, width } = expr {
            *used.entry(*index).or_default() |=
                kept & vlk_ir::ir::semantics::mask(u32::from(*width));
            return;
        }
        let below = kept_below(expr, kept);
        for child in vlk_ir::ir::visit::children(expr) {
            collect(child, below, used);
        }
    }
    let mut used = FxHashMap::default();
    loop {
        let before = used.clone();
        for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
            let kept = kept_bits(stmt, &used);
            for (operand, kept) in stmt.operands().into_iter().zip(kept) {
                collect(operand, kept, &mut used);
            }
        }
        if used == before {
            return used;
        }
    }
}

/// Reads from the list what the registers of `expr` hold of it, where only
/// the bits `kept` of `expr` count.
fn replace_held(expr: &mut Expr, kept: u64, list: &List, known: &Known) {
    if matches!(expr, Expr::Reg { .. }) {
        if let Some((held, exact)) = held(expr, list, known)
            && (exact || kept & !held.mask() == 0)
        {
            *expr = held.read(list.sp);
        }
        return;
    }
    let original = expr.clone();
    let below = kept_below(expr, kept);
    for child in vlk_ir::ir::visit::children_mut(expr) {
        replace_held(child, below, list, known);
    }
    // A signed operation reads the sign at its operands' width.
    let same = match (&*expr, &original) {
        (
            Expr::Select { cond, lhs, rhs, .. },
            Expr::Select {
                lhs: left,
                rhs: right,
                ..
            },
        ) => same_comparison(*cond, (left, right), (lhs, rhs)),
        (
            Expr::Bin {
                op: BinOp::Sar | BinOp::DivS | BinOp::ModS,
                ..
            },
            _,
        ) => vlk_ir::ir::semantics::width(expr) == vlk_ir::ir::semantics::width(&original),
        _ => true,
    };
    if !same {
        *expr = original;
    }
}

/// Whether `cond` of `after` holds where it does of `before`, whose operands
/// have the same values.
fn same_comparison(cond: vlk_ir::ir::Cond, before: (&Expr, &Expr), after: (&Expr, &Expr)) -> bool {
    let bits = vlk_ir::ir::semantics::operand_width(before.0, before.1);
    super::copies::comparison_preserved(cond, bits, after.0, after.1)
}

/// Whether `expr` uses an address in the list for more than a load from it.
fn takes_address(expr: &Expr, list: &List) -> bool {
    if let Expr::Load { addr, .. } = expr
        && slot(addr, list.sp).is_some()
    {
        return false;
    }
    slot(expr, list.sp).is_some_and(|offset| list.holds(offset))
        || vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|expr| takes_address(expr, list))
}

/// Recovers an access that starts in block `start`, past the `setup`
/// blocks that set up the list and leave `frame` in the frame.
fn recover_access(
    ir: &mut FunctionIr,
    list: &List,
    (setup, start): (usize, usize),
    frame: &[((i64, u8), Expr)],
    fresh: &mut FxHashSet<u16>,
) -> bool {
    let states = list.states();
    let known = Seed {
        values: Vec::new(),
        symbols: FxHashSet::default(),
        bits: 0,
        definitions: Vec::new(),
        frame: frame.to_vec(),
        setup: Vec::new(),
    };
    // An access may start in the last block of the setup, among the stores
    // that finish it, where it reads none of their slots before them: it
    // sees the list as the setup leaves it.
    if start + 1 == setup {
        if !matches!(
            list.layout,
            Layout::SysV | Layout::Aapcs64 | Layout::PowerPc
        ) {
            return false;
        }
        let stmts = &ir.blocks[start].stmts;
        let Some(last) = stmts.iter().rposition(|stmt| sets_up(list, stmt)) else {
            return false;
        };
        // The stores past the start stay where they are: each to the frame,
        // and to a slot nothing before it there reads.
        let count = states[0];
        let starts: Vec<(usize, Vec<(usize, usize)>)> = (0..=last + 1)
            .rev()
            .filter_map(|from| {
                let stores: Vec<usize> = (from..stmts.len())
                    .filter(|q| matches!(&stmts[*q].kind, StmtKind::Store { .. }))
                    .collect();
                let fixed = stores.iter().all(|&q| {
                    let StmtKind::Store { addr, width, .. } = &stmts[q].kind else {
                        return false;
                    };
                    let Some(offset) = slot(addr, list.sp) else {
                        return false;
                    };
                    let written = [(offset, *width)];
                    !stmts[from..q].iter().any(|stmt| {
                        stmt.operands()
                            .into_iter()
                            .any(|expr| reads_slots(expr, list.sp, &written))
                    })
                });
                fixed.then(|| (from, stores.iter().map(|q| (start, *q)).collect()))
            })
            .collect();
        return starts.into_iter().any(|(from, setup)| {
            let seed = Seed {
                setup,
                ..known.clone()
            };
            recover_access_from(ir, list, (start, from), fresh, Some(&seed), &[count])
        });
    }
    // An access starts anywhere in a block, such as past another one.
    (0..ir.blocks[start].stmts.len())
        .rev()
        .any(|position| recover_access_from(ir, list, (start, position), fresh, None, &states))
        // A loop may keep a pointer list in a register.
        || loop_seed(ir, list, start).is_some_and(|seed| {
            recover_access_from(ir, list, (start, 0), fresh, Some(&seed), &states)
        })
        // Nothing on the way changes what the setup leaves in the frame
        // either, such as a copy of the count.
        || known_count(ir, list, setup, start).is_some_and(|count| {
            recover_access_from(ir, list, (start, 0), fresh, Some(&known), &[count])
        })
}

/// The frame slots outside the list that the setup leaves holding a
/// constant or an address in the frame, which stay so while nothing writes
/// them.
fn setup_frame(initial: &State, list: &List) -> Vec<((i64, u8), Expr)> {
    let size = list.layout.descriptor().size;
    initial
        .memory
        .iter()
        .filter(|((offset, width), value)| {
            let end = offset + i64::from(*width);
            (end <= list.base || *offset >= list.base + size)
                && (matches!(value, Expr::Const(_)) || slot(value, list.sp).is_some())
        })
        .map(|(key, value)| (*key, value.clone()))
        .collect()
}

/// The register count of the list's class where block `start` begins,
/// when that is the count the list was set up with: no path from the
/// `setup` blocks to it changes the list, or may, and it runs at most once.
/// Code that knows the count, as an optimizer makes of the first access,
/// is then read in that count alone.
fn known_count(ir: &FunctionIr, list: &List, setup: usize, start: usize) -> Option<i64> {
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let reach = |from: usize, edges: &[Vec<usize>]| {
        let mut seen = FxHashSet::default();
        let mut pending = edges[from].clone();
        while let Some(block) = pending.pop() {
            if seen.insert(block) {
                pending.extend(edges[block].iter().copied());
            }
        }
        seen
    };
    let before = reach(start, &cfg.predecessors);
    if before.contains(&start) {
        return None;
    }
    let changes_list = |stmt: &Stmt| {
        matches!(
            &stmt.kind,
            StmtKind::Store { .. }
                | StmtKind::Call(_)
                | StmtKind::Machine { .. }
                | StmtKind::Unsupported { .. }
        )
    };
    if before
        .iter()
        .filter(|block| **block >= setup)
        .any(|block| ir.blocks[*block].stmts.iter().any(changes_list))
    {
        return None;
    }
    // The states start with the one the list is set up in.
    list.states().first().copied()
}

fn recover_access_from(
    ir: &mut FunctionIr,
    list: &List,
    from: (usize, usize),
    fresh: &mut FxHashSet<u16>,
    seed: Option<&Seed>,
    states: &[i64],
) -> bool {
    let start = from.0;
    let mut accesses = Vec::new();
    for &offset in states {
        let Some(access) = trace(ir, list, from, offset, seed) else {
            return false;
        };
        accesses.push(access);
    }
    let Some(first) = accesses.first() else {
        return false;
    };
    if accesses.iter().any(|access| {
        access.stop != first.stop
            || access
                .replacement
                .operands()
                .into_iter()
                .ne(first.replacement.operands())
    }) {
        return false;
    }
    let mut positions: FxHashSet<_> = accesses
        .iter()
        .flat_map(|access| access.positions.iter().copied())
        .collect();
    if positions.is_empty() {
        return false;
    }
    let registers: FxHashSet<_> = accesses
        .iter()
        .flat_map(|access| access.registers.iter().copied())
        .collect();
    let writes: FxHashSet<_> = accesses
        .iter()
        .flat_map(|access| access.writes.iter().copied())
        .collect();
    let stop = first.stop;
    let replacement = first.replacement.clone();
    // A pointer list reads integers and doubles alike; the use tells them
    // apart.
    if matches!(list.layout, Layout::Stack { .. } | Layout::Pointer { .. })
        && reads_double(ir, &replacement, ARGUMENT) != list.floating
    {
        return false;
    }
    let within = stop.0 == start;
    if !within {
        add_empty_paths(ir, start, stop, &mut positions);
    }
    let kept: FxHashSet<_> = accesses
        .iter()
        .flat_map(|access| access.kept.iter().copied())
        .collect();
    if kept.iter().any(|position| positions.contains(position)) {
        return false;
    }
    let dropped = seed
        .map(|seed| seed.definitions.clone())
        .unwrap_or_default();
    // The seeded registers go with the expansion, which alone sets and reads
    // them.
    if let Some(seed) = seed {
        let seeded: FxHashSet<u16> = seed.values.iter().map(|(register, _)| *register).collect();
        let elsewhere = ir.blocks.iter().enumerate().any(|(b, block)| {
            block.stmts.iter().enumerate().any(|(p, stmt)| {
                if positions.contains(&(b, p)) {
                    return false;
                }
                let mut written = false;
                vlk_ir::ir::visit::for_each_write(stmt, |index| {
                    written |= seeded.contains(&index);
                });
                (written && !dropped.contains(&(b, p)))
                    || ((b, p) != stop
                        && vlk_ir::ir::visit::statement_reads(stmt)
                            .iter()
                            .any(|index| seeded.contains(index)))
            })
        });
        if elsewhere
            || vlk_ir::ir::visit::statement_reads(&replacement)
                .iter()
                .any(|index| seeded.contains(index))
        {
            return false;
        }
    }
    let expansion = Access {
        positions,
        kept,
        stop,
        replacement,
        writes,
        registers,
        dropped,
    };
    let live = expansion.live_blocks(ir, start);
    if expansion.used_outside(ir, list, &live) {
        return false;
    }
    let Access {
        positions,
        replacement,
        ..
    } = expansion;
    let removed: FxHashSet<_> = positions
        .iter()
        .map(|(block, _)| *block)
        .filter(|block| *block != start && *block != stop.0)
        .collect();
    for &block in &removed {
        if ir.blocks[block]
            .stmts
            .iter()
            .enumerate()
            .any(|(position, _)| !positions.contains(&(block, position)))
        {
            return false;
        }
    }
    if !within && entered_from_outside(ir, start, stop.0, &removed, &live) {
        return false;
    }
    let Some((width, signed)) = argument_read(&replacement) else {
        return false;
    };
    // Where only the bits it was read with are used, the argument is read
    // as the signed type it most likely has.
    let signed = signed || (width < 8 && only_low_bits(&replacement, width));
    let Some(dest) = fresh_register(fresh) else {
        return false;
    };
    let read = Stmt {
        at: replacement.origin(),
        kind: StmtKind::Machine {
            instruction: MachineInstruction::VaArg(Arg {
                layout: list.layout.ir(),
                float: list.floating,
                width,
                signed,
            }),
            inputs: vec![address(list.sp, list.base)],
            outputs: vec![RegRef {
                index: dest,
                width: 64,
            }],
        },
    };
    let mut replacement = replacement;
    for operand in replacement.operands_mut() {
        take_argument(operand, dest);
    }
    let target = ir.blocks[stop.0].start;
    ir.blocks[stop.0].stmts[stop.1] = replacement;
    let mut positions = positions;
    if let Some(seed) = seed {
        positions.extend(seed.definitions.iter().copied());
    }
    let before_stop = positions
        .iter()
        .filter(|(block, position)| *block == stop.0 && *position < stop.1)
        .count();
    for (block, contents) in ir.blocks.iter_mut().enumerate() {
        let mut p = 0;
        contents.stmts.retain(|_| {
            let keep = !positions.contains(&(block, p));
            p += 1;
            keep
        });
    }
    ir.blocks[stop.0].stmts.insert(stop.1 - before_stop, read);
    if !within {
        ir.blocks[start].stmts.push(Stmt::branch(target));
    }
    // The blocks only the branches the expansion takes in lead to go too.
    let mut block_index = 0;
    ir.blocks.retain(|_| {
        let keep = live[block_index] && !removed.contains(&block_index);
        block_index += 1;
        keep
    });
    true
}

/// Reads as signed each narrow argument whose uses, all of them, need no
/// bit above its width: the extension is then unobservable, and the signed
/// type is the one an argument promoted to `int` most likely has.
fn sign_unextended_arguments(ir: &mut FunctionIr) {
    fn narrow_reads(ir: &mut FunctionIr) -> impl Iterator<Item = (&mut Arg, u16)> {
        ir.blocks
            .iter_mut()
            .flat_map(|block| &mut block.stmts)
            .filter_map(|stmt| match &mut stmt.kind {
                StmtKind::Machine {
                    instruction: MachineInstruction::VaArg(arg),
                    outputs,
                    ..
                } if !arg.signed && !arg.float && arg.width < 8 => {
                    Some((arg, outputs.first()?.index))
                }
                _ => None,
            })
    }
    if narrow_reads(ir).next().is_none() {
        return;
    }
    let Some(mut ssa) = crate::ssa::build(ir) else {
        return;
    };
    let returns: Vec<u64> = ir
        .ret_type
        .integer()
        .map(|(bits, _)| vlk_ir::ir::semantics::mask(bits))
        .into_iter()
        .collect();
    let demand = crate::ssa::demanded_bits(&ssa, Some(&returns), &Default::default());
    let low: Vec<bool> = narrow_reads(&mut ssa.ir)
        .map(|(arg, output)| {
            let width = u32::from(arg.width) * 8;
            demand.get(&output).copied().unwrap_or(0) & !vlk_ir::ir::semantics::mask(width) == 0
        })
        .collect();
    let mut reads: Vec<_> = narrow_reads(ir).collect();
    if reads.len() != low.len() {
        return;
    }
    for ((arg, _), low) in reads.iter_mut().zip(low) {
        arg.signed |= low;
    }
}

/// Whether `stmt` uses no more of the argument than its low `width` bytes.
fn only_low_bits(stmt: &Stmt, width: u8) -> bool {
    fn reads_argument(expr: &Expr) -> bool {
        matches!(expr, Expr::Reg { index, .. } if *index == ARGUMENT)
            || vlk_ir::ir::visit::children(expr)
                .into_iter()
                .any(reads_argument)
    }
    // Whether the low bits of `expr` depend on the argument only through
    // its low bits.
    fn low(expr: &Expr) -> bool {
        match expr {
            _ if !reads_argument(expr) => true,
            Expr::Load { addr, .. } => **addr == Expr::reg(ARGUMENT, 64),
            Expr::Bin {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor,
                lhs,
                rhs,
            } => low(lhs) && low(rhs),
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            } => low(lhs) && !reads_argument(rhs),
            _ => false,
        }
    }
    let bits = u32::from(width) * 8;
    let mask = vlk_ir::ir::semantics::mask(bits);
    match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => {
            low(value)
                && (u32::from(dest.width) <= bits
                    || matches!(value, Expr::Bin { op: BinOp::And, rhs, .. }
                        if matches!(**rhs, Expr::Const(kept) if kept & !mask == 0)))
        }
        StmtKind::Store {
            value,
            width: stored,
            ..
        } => *stored <= width && low(value),
        _ => false,
    }
}

fn argument_read(stmt: &Stmt) -> Option<(u8, bool)> {
    fn find(expr: &Expr) -> Option<(u8, bool)> {
        if let Expr::Load {
            addr,
            width,
            signed,
        } = expr
            && **addr == Expr::reg(ARGUMENT, 64)
        {
            return Some((*width, *signed));
        }
        vlk_ir::ir::visit::children(expr).into_iter().find_map(find)
    }
    stmt.operands().into_iter().find_map(find)
}

fn word(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    }
}

/// The addresses of the high and the low word of a 64-bit value read a
/// word at a time on a big-endian machine, as [`join_word_pairs`] writes it.
fn word_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    let Expr::Bin {
        op: BinOp::Shl,
        lhs: high,
        rhs: shift,
    } = lhs.as_ref()
    else {
        return None;
    };
    match (high.as_ref(), shift.as_ref(), rhs.as_ref()) {
        (
            Expr::Load {
                addr: high,
                width: 4,
                signed: false,
            },
            Expr::Const(32),
            Expr::Load {
                addr: low,
                width: 4,
                signed: false,
            },
        ) => Some((high, low)),
        _ => None,
    }
}

/// The address four bytes past `addr`, in the two forms a 32-bit machine
/// computes it.
fn next_word(addr: &Expr) -> [Expr; 2] {
    let next = Expr::bin(BinOp::Add, addr.clone(), Expr::Const(4));
    [
        Expr::bin(BinOp::And, next.clone(), Expr::Const(0xffff_ffff)),
        next,
    ]
}

fn collect_words(expr: &Expr, found: &mut Vec<Expr>) {
    if let Expr::Load {
        addr,
        width: 4,
        signed: false,
    } = expr
    {
        found.push(addr.as_ref().clone());
    }
    for child in vlk_ir::ir::visit::children(expr) {
        collect_words(child, found);
    }
}

fn replace_expr(expr: &mut Expr, from: &Expr, to: &Expr) {
    if expr == from {
        *expr = to.clone();
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        replace_expr(child, from, to);
    }
}

/// Reads at once each 64-bit value that a block reads a word at a time,
/// the high word at an address outside the frame and the low word four
/// bytes on, with nothing written between: a 32-bit big-endian machine
/// reads a `long long` taken from the list so.
fn join_word_pairs(ir: &mut FunctionIr, sp: u16, used: &mut FxHashSet<u16>) {
    for block in 0..ir.blocks.len() {
        let mut position = 0;
        while position < ir.blocks[block].stmts.len() {
            // A pair joined is read by a statement put before this one,
            // which comes next.
            join_word_pair(ir, sp, block, position, used);
            position += 1;
        }
    }
}

/// Joins the first pair whose first word statement `position` reads.
fn join_word_pair(
    ir: &mut FunctionIr,
    sp: u16,
    block: usize,
    position: usize,
    used: &mut FxHashSet<u16>,
) {
    let stmts = &ir.blocks[block].stmts;
    let mut words = Vec::new();
    for operand in stmts[position].operands() {
        collect_words(operand, &mut words);
    }
    for addr in &words {
        // `addr` is either word of the pair: the high word and the forms the
        // low one may take, then the words whichever it is not may be.
        let mut candidates = vec![(addr.clone(), next_word(addr).to_vec(), true)];
        let low = match addr {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) => lhs.as_ref(),
            low => low,
        };
        if let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } = low
            && matches!(rhs.as_ref(), Expr::Const(4))
        {
            candidates.push((lhs.as_ref().clone(), vec![lhs.as_ref().clone()], false));
        }
        for (high, partners, is_high) in candidates {
            if slot(&high, sp).is_some() || vlk_ir::ir::visit::reads_memory(&high) {
                continue;
            }
            let mut reads = FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(&high, &mut reads);
            let mut found = None;
            for (at, stmt) in stmts.iter().enumerate().skip(position) {
                let mut here = Vec::new();
                for operand in stmt.operands() {
                    collect_words(operand, &mut here);
                }
                if let Some(partner) = partners.iter().find(|partner| here.contains(partner)) {
                    found = Some((at, partner.clone()));
                    break;
                }
                let mut written = false;
                vlk_ir::ir::visit::for_each_write(stmt, |index| written |= reads.contains(&index));
                if !matches!(&stmt.kind, StmtKind::Assign { .. }) || written {
                    break;
                }
            }
            let Some((last, partner)) = found else {
                continue;
            };
            let low = if is_high { partner } else { addr.clone() };
            let Some(joined) = fresh_register(used) else {
                return;
            };
            let value = Expr::reg(joined, 64);
            let high_word = Expr::bin(BinOp::Shr, value.clone(), Expr::Const(32));
            let low_word = Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff));
            let stmts = &mut ir.blocks[block].stmts;
            for stmt in &mut stmts[position..=last] {
                for operand in stmt.operands_mut() {
                    replace_expr(operand, &word(high.clone()), &high_word);
                    replace_expr(operand, &word(low.clone()), &low_word);
                }
            }
            let at = stmts[position].origin();
            stmts.insert(
                position,
                Stmt {
                    at,
                    kind: StmtKind::Assign {
                        dest: RegRef {
                            index: joined,
                            width: 64,
                        },
                        value: Expr::bin(
                            BinOp::Or,
                            Expr::bin(BinOp::Shl, word(high), Expr::Const(32)),
                            word(low),
                        ),
                    },
                },
            );
            return;
        }
    }
}

/// `expr` with the argument it reads taken from `register`.
fn take_argument(expr: &mut Expr, register: u16) {
    if let Expr::Load { addr, .. } = expr
        && **addr == Expr::reg(ARGUMENT, 64)
    {
        *expr = Expr::reg(register, 64);
        return;
    }
    for child in vlk_ir::ir::visit::children_mut(expr) {
        take_argument(child, register);
    }
}

/// Whether `stmt` takes the argument at `register` as a double: into a
/// variable of that type, or as an operand of an operation on doubles.
fn reads_double(ir: &FunctionIr, stmt: &Stmt, register: u16) -> bool {
    fn operand(expr: &Expr, register: u16) -> bool {
        if let Expr::Apply { op, args } = expr
            && op.argument_precision() == Some(vlk_types::types::Precision::Double)
            && args.iter().any(|arg| argument(arg, register))
        {
            return true;
        }
        vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|expr| operand(expr, register))
    }
    fn argument(expr: &Expr, register: u16) -> bool {
        matches!(expr, Expr::Load { addr, width: 8, .. }
            if matches!(addr.as_ref(), Expr::Reg { index, .. } if *index == register))
    }
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind
        && argument(value, register)
    {
        return crate::analysis::variables::types(ir)
            .get(&dest.index)
            .is_some_and(|ty| ty.is_sse_float());
    }
    stmt.operands()
        .into_iter()
        .any(|expr| operand(expr, register))
}

fn reads_slots(expr: &Expr, sp: u16, writes: &[(i64, u8)]) -> bool {
    if let Expr::Load { addr, width, .. } = expr
        && slot(addr, sp).is_some_and(|offset| {
            writes.iter().any(|(start, size)| {
                offset
                    .checked_add(i64::from(*width))
                    .is_none_or(|end| offset < start + i64::from(*size) && end > *start)
            })
        })
    {
        return true;
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .any(|expr| reads_slots(expr, sp, writes))
}

/// Writes each frame address of the function as the stack pointer on entry
/// and an offset.
fn normalize_addresses(ir: &mut FunctionIr, sp: u16) {
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let alignment = ir.convention.entry_alignment();
    for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for expr in stmt.operands_mut() {
            normalize_frame(expr, sp, (alignment, narrow));
        }
    }
}

fn normalize_frame(
    expr: &mut Expr,
    sp: u16,
    entry: (Option<vlk_types::types::EntryAlignment>, bool),
) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        normalize_frame(child, sp, entry);
    }
    let (alignment, narrow) = entry;
    if let Expr::Bin { op, lhs, rhs } = expr
        && let Expr::Const(constant) = rhs.as_ref()
        && let Some(offset) = slot(lhs, sp)
    {
        match op {
            BinOp::And if narrow && *constant == 0xffff_ffff => *expr = address(sp, offset),
            // Setting bits the alignment leaves clear adds them.
            BinOp::Or
                if alignment.is_some_and(|alignment| {
                    // The modulus is a power of two.
                    let low = (offset as u64).wrapping_add(alignment.residue);
                    *constant < alignment.modulus && low & constant == 0
                }) =>
            {
                *expr = address(sp, offset + *constant as i64);
            }
            _ => {}
        }
    }
    if let Some(offset) = slot(expr, sp) {
        *expr = address(sp, offset);
    }
}

fn references_ranges(expr: &Expr, sp: u16, ranges: &[(i64, u8)]) -> bool {
    if let Some(offset) = slot(expr, sp)
        && ranges.iter().any(|(start, width)| {
            offset >= *start
                && start
                    .checked_add(i64::from(*width))
                    .is_some_and(|end| offset < end)
        })
    {
        return true;
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .any(|expr| references_ranges(expr, sp, ranges))
}

/// Drops the stores to frame slots of values that address the ranges
/// `addressed`, where nothing reads the slots.
fn drop_unused_addresses(ir: &mut FunctionIr, sp: u16, addressed: &[(i64, u8)]) {
    // Registers set once to such an address, as unoptimized code keeps one
    // on its way to a slot.
    let mut assignments: rustc_hash::FxHashMap<u16, Vec<&Expr>> = Default::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            assignments.entry(dest.index).or_default().push(value);
        } else {
            vlk_ir::ir::visit::for_each_write(stmt, |index| {
                assignments.entry(index).or_default().clear();
            });
        }
    }
    let carriers: Vec<(u16, Expr)> = assignments
        .into_iter()
        .filter_map(|(register, values)| match values.as_slice() {
            [value]
                if references_ranges(value, sp, addressed) && {
                    let mut reads = FxHashSet::default();
                    vlk_ir::ir::visit::collect_reads(value, &mut reads);
                    reads.iter().all(|register| *register == sp)
                } =>
            {
                Some((register, (*value).clone()))
            }
            _ => None,
        })
        .collect();
    let mut omitted = ir.clone();
    let mut slots = FxHashSet::default();
    for block in &mut omitted.blocks {
        block.stmts.retain(|stmt| {
            let StmtKind::Store {
                addr, value, width, ..
            } = &stmt.kind
            else {
                return true;
            };
            let Some(offset) = slot(addr, sp) else {
                return true;
            };
            if offset >= 0
                || offset
                    .checked_add(i64::from(*width))
                    .is_none_or(|end| end > 0)
                || !references_ranges(
                    &vlk_ir::ir::visit::substitute_values(value.clone(), &carriers),
                    sp,
                    addressed,
                )
            {
                return true;
            }
            slots.insert((offset, *width));
            false
        });
    }
    let read = |ir: &FunctionIr, register: u16| {
        ir.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&register))
    };
    let unread: FxHashSet<u16> = carriers
        .iter()
        .map(|(register, _)| *register)
        .filter(|register| !read(&omitted, *register))
        .collect();
    for block in &mut omitted.blocks {
        block.stmts.retain(
            |stmt| !matches!(&stmt.kind, StmtKind::Assign { dest, .. } if unread.contains(&dest.index)),
        );
    }
    if slots.is_empty() || crate::passes::memory::frame_address_escapes(&omitted, sp) {
        return;
    }
    let ranges: Vec<_> = slots.iter().copied().collect();
    if omitted
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            stmt.operands()
                .into_iter()
                .any(|expr| references_ranges(expr, sp, &ranges) || reads_slots(expr, sp, &ranges))
        })
    {
        return;
    }
    *ir = omitted;
}

#[cfg(test)]
mod tests;
