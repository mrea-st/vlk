//! Recovers the argument lists of a variadic function, each with its `va_start` or
//! `va_copy`, `va_arg` and `va_end`, from the code its compiler made of them, as
//! [`vlk_ir::ir::va_list`] defines them. All lists point to the same saves of the
//! argument registers, so these go only when every list is recovered.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use super::remembered::Remembered;
use crate::passes::register_saves::RegisterSaves;
use vlk_base::target::{Format, Isa};
use vlk_ir::ir::va_list::{Arg, Start};
use vlk_ir::ir::{
    BinOp, Call, Expr, FunctionIr, MachineInstruction, Origin, RegRef, Select, Stmt, StmtKind,
};
use vlk_types::types::variadic::{ListLayout, Variadic};
use vlk_types::types::{AbiLocation, CType, Convention, Passing, RegisterClass, ValueAbi};

mod addressed;
mod contents;
mod counts;
mod ends;
pub(crate) mod kept;
mod passed;
mod region;
mod registers;
mod setups;
mod unmoved;
mod ways;

pub(crate) use kept::{is_kept, keep, release};
pub(crate) use passed::with_frame_addresses;

const TOP: RegisterIndex = RegisterIndex::MAX;
const STACK: RegisterIndex = RegisterIndex::MAX - 1;
/// A value the entry blocks compute from memory outside the frame, or one too large to follow.
const UNKNOWN: RegisterIndex = RegisterIndex::MAX - 2;
/// The argument an access reads.
const ARGUMENT: RegisterIndex = RegisterIndex::MAX - 3;
/// The top of the floating-point save area, where the list keeps its own.
const FLOAT_TOP: RegisterIndex = RegisterIndex::MAX - 4;

/// What the program says of a function beyond its code.
pub struct Facts<'a> {
    pub format: Option<Format>,
    /// Whether its declaration takes arguments past its parameters.
    pub declared_variadic: bool,
    /// The position of the `va_list` a call's callee is declared to take.
    pub takes_list: &'a dyn Fn(&Stmt) -> Option<usize>,
}

/// The field a list has no use for when `saves` keep no floating-point
/// register. Not every compiler sets it then.
fn unread_without_floats(layout: &Variadic, saves: Option<&RegisterSaves>) -> Option<i64> {
    saves
        .filter(|saves| !saves.floats)
        .and_then(|_| unread_field(layout))
}

/// The field only floating-point arguments use.
fn unread_field(layout: &Variadic) -> Option<i64> {
    match layout.list {
        ListLayout::SysV => Some(4),
        ListLayout::Aapcs64 => Some(16),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct List {
    floating: bool,
    /// An integer that takes two registers, as a `long long` does in the
    /// 32-bit `PowerPC` list.
    pair: bool,
    layout: Variadic,
    base: i64,
    sp: RegisterIndex,
    named: i64,
    named_floats: i64,
}

impl List {
    /// The classes of argument the list may hand out.
    fn classes(self) -> Vec<List> {
        let class = |floating, pair| List {
            floating,
            pair,
            ..self
        };
        let mut classes = vec![class(false, false), class(true, false)];
        if self.layout.list == ListLayout::PowerPc {
            classes.push(class(false, true));
        }
        classes
    }

    /// Whether the frame offset `offset` lies in the list.
    fn holds(&self, offset: i64) -> bool {
        (self.base..self.base + self.layout.list.descriptor().size).contains(&offset)
    }

    fn offset(&self) -> Option<i64> {
        let offset = self.layout.list.descriptor().offsets[usize::from(self.floating)]?;
        self.base.checked_add(offset)
    }

    /// The register count the list starts from.
    fn first(&self) -> i64 {
        let named = [self.named, self.named_floats][usize::from(self.floating)];
        let start = match self.layout.list {
            ListLayout::SysV if self.floating => 48,
            ListLayout::Aapcs64 => -8 * self.step(),
            _ => 0,
        };
        start + named * self.step()
    }

    fn step(&self) -> i64 {
        self.layout.list.descriptor().steps[usize::from(self.floating)]
    }

    fn counter(&self, offset: i64) -> Expr {
        let bits = u32::from(self.layout.list.descriptor().counter) * 8;
        Expr::number(offset as u64 & vlk_ir::ir::semantics::mask(bits))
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
        let limit = self.layout.list.descriptor().limits[usize::from(self.floating)];
        self.layout.has_register_area() && self.aligned(offset) + i64::from(self.pair) < limit
    }

    /// The register count after the argument at count `offset`.
    fn after(&self, offset: i64) -> i64 {
        match (self.in_registers(offset), self.pair) {
            (true, true) => self.aligned(offset) + 2,
            (true, false) => offset + self.step(),
            (false, true) => self.layout.list.descriptor().limits[0],
            (false, false) => offset,
        }
    }

    /// The address of the argument at register count `offset`.
    fn saved(&self, offset: i64) -> Expr {
        let (bias, scale) = self.layout.list.descriptor().slots[usize::from(self.floating)];
        address(TOP, bias + self.aligned(offset) * scale)
    }

    /// The bytes an argument takes past the registers, and the alignment
    /// its address is rounded up to there.
    fn stack_slot(&self) -> (i64, Option<i64>) {
        if self.pair {
            return (8, Some(8));
        }
        self.layout.list.descriptor().stack_slots[usize::from(self.floating)]
    }

    /// The address of the next argument in the overflow area where the
    /// overflow pointer is `stack`, and the pointer past it.
    fn overflow(&self, stack: Expr) -> (Expr, Expr) {
        let descriptor = self.layout.list.descriptor();
        let (size, alignment) = self.stack_slot();
        let argument = match alignment {
            Some(alignment) => Expr::bin(
                BinOp::And,
                add(stack, Expr::number(alignment as u64 - 1)),
                Expr::number(
                    !(alignment as u64 - 1)
                        & vlk_ir::ir::semantics::mask(u32::from(descriptor.pointer) * 8),
                ),
            ),
            None => stack,
        };
        let next = add(argument.clone(), Expr::number(size as u64));
        (argument, next)
    }

    /// The low 32 bits of `value`: all of an address on a 32-bit machine.
    fn cut_to_word(&self, value: Expr) -> Expr {
        if self.layout.list.descriptor().pointer == 4 && address_like(&value, self.sp) {
            return value;
        }
        Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
    }

    fn argument_width(&self, width: u8) -> bool {
        if self.floating || self.pair {
            width == 8
        } else if self.layout.list.descriptor().pointer == 4 {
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
            padding if big_endian && padding > 0 => add(slot.clone(), Expr::number(padding as u64)),
            _ => slot.clone(),
        }
    }

    fn stack(&self) -> i64 {
        self.base + self.layout.list.descriptor().stack
    }

    fn fields(&self) -> Vec<(i64, u8)> {
        self.layout
            .list
            .descriptor()
            .fields
            .iter()
            .map(|(offset, width)| (self.base + offset, *width))
            .collect()
    }

    fn states(&self) -> Vec<i64> {
        let limit = self.layout.list.descriptor().limits[usize::from(self.floating)];
        match self.layout.list {
            ListLayout::SysV if self.floating => (48..=limit).step_by(16).collect(),
            ListLayout::SysV => (self.named * 8..=limit).step_by(8).collect(),
            ListLayout::Aapcs64 if self.floating => (-128..=limit).step_by(16).collect(),
            ListLayout::Aapcs64 => ((self.named - 8) * 8..=limit).step_by(8).collect(),
            ListLayout::PowerPc if self.floating => (0..=limit).collect(),
            ListLayout::PowerPc => (self.named..=limit).collect(),
            ListLayout::Pointer { .. } => vec![0],
        }
    }
}

fn address(sp: RegisterIndex, offset: i64) -> Expr {
    Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64))
}

fn slot(expr: &Expr, sp: RegisterIndex) -> Option<i64> {
    vlk_ir::ir::frame::frame_slot(expr, 0, sp)
}

/// What `slots`, of which no two overlap, hold in the `width` bytes at `offset`: none
/// where they hold none of them, and [`UNKNOWN`] where that is no one value.
fn stored<'a>(
    slots: impl Iterator<Item = ((i64, u8), &'a Expr)>,
    (offset, width): (i64, u8),
    big_endian: bool,
) -> Option<Expr> {
    let end = offset.saturating_add(i64::from(width));
    let held: Vec<((i64, u8), &Expr)> = slots
        .filter(|((start, size), _)| {
            *start < end && offset < start.saturating_add(i64::from(*size))
        })
        .collect();
    // How far up in `size` bytes the `width` of them that start at `byte` lie.
    let shift = |byte: i64, width: u8, size: u8| {
        8 * if big_endian {
            i64::from(size) - i64::from(width) - byte
        } else {
            byte
        }
    };
    let bits = width.saturating_mul(8);
    match held.as_slice() {
        [] => return None,
        [(slot, value)] if *slot == (offset, width) => return Some((*value).clone()),
        [((start, size), value)]
            if !matches!(value, Expr::Const(..))
                && *start <= offset
                && end <= start.saturating_add(i64::from(*size)) =>
        {
            return Some(match shift(offset - start, width, *size) {
                0 => (*value).clone().low(bits),
                shift => {
                    Expr::bin(BinOp::Shr, (*value).clone(), Expr::number(shift as u64)).low(bits)
                }
            });
        }
        _ => {}
    }
    let constant = (0..width).try_fold(0, |found, byte| {
        let at = offset.checked_add(i64::from(byte))?;
        let ((start, size), value) = held.iter().find(|((start, size), _)| {
            *start <= at && at < start.saturating_add(i64::from(*size))
        })?;
        let Expr::Const(value, _) = value else {
            return None;
        };
        let taken = value >> shift(at - start, 1, *size) & 0xff;
        Some(found | taken << shift(byte.into(), 1, width))
    });
    Some(constant.map_or(Expr::reg(UNKNOWN, 64), Expr::number))
}

/// Whether `expr` is a constant distance from the frame, the register save
/// area or the overflow area, or one rounded down from such.
fn address_like(expr: &Expr, sp: RegisterIndex) -> bool {
    match expr {
        Expr::Reg { index, width: 64 } => [sp, TOP, FLOAT_TOP, STACK].contains(index),
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(..)) && address_like(lhs, sp),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Const(mask, _)
                if *mask <= 0xffff_ffff && (!mask & 0xffff_ffff) & ((!mask & 0xffff_ffff) + 1) == 0)
                && address_like(lhs, sp)
        }
        _ => false,
    }
}

fn add(lhs: Expr, rhs: Expr) -> Expr {
    if matches!(lhs, Expr::Const(..)) && !matches!(rhs, Expr::Const(..)) {
        return add(rhs, lhs);
    }
    if let Expr::Bin {
        op: BinOp::Add,
        lhs: base,
        rhs: offset,
        ..
    } = &lhs
        && let (Expr::Const(..), Expr::Const(..)) = (offset.as_ref(), &rhs)
    {
        return Expr::bin(
            BinOp::Add,
            *base.clone(),
            Expr::bin(BinOp::Add, *offset.clone(), rhs),
        );
    }
    Expr::bin(BinOp::Add, lhs, rhs)
}

#[derive(Clone, Default)]
struct State {
    /// Registers a loop counts with, whose values stay symbolic: sums that
    /// read them, or the list, are kept in a canonical form modulo
    /// 2^`bits`, so that the steps of a pass cancel.
    symbols: FxHashSet<RegisterIndex>,
    bits: u32,
    regs: BTreeMap<RegisterIndex, Expr>,
    memory: BTreeMap<(i64, u8), Expr>,
    writes: FxHashSet<(i64, u8)>,
    /// The arguments loaded, by address and width.
    loaded: FxHashSet<(Expr, u8)>,
    big_endian: bool,
    /// The nodes of all expressions of the function.
    largest: usize,
}

impl State {
    fn new(ir: &FunctionIr) -> Self {
        Self {
            big_endian: ir.big_endian,
            largest: super::copies::nodes(ir),
            ..Self::default()
        }
    }

    /// `value`, unknown where it is too large to follow: a value that takes in the last one
    /// twice doubles with each statement, and soon has more nodes than the function.
    fn kept(&self, value: Expr) -> Expr {
        if vlk_ir::ir::visit::larger_than(&value, self.largest)
            || vlk_ir::ir::visit::deeper_than(&value, super::copies::DEEPEST)
        {
            Expr::reg(UNKNOWN, 64)
        } else {
            value
        }
    }

    /// What the run has stored in the `width` bytes at `offset`; none where it has stored
    /// none of them.
    fn read(&self, offset: i64, width: u8) -> Option<Expr> {
        let slots = self.memory.iter().map(|(slot, value)| (*slot, value));
        stored(slots, (offset, width), self.big_endian)
    }

    fn store(&mut self, offset: i64, width: u8, value: Expr) -> Option<()> {
        if !matches!(width, 1 | 2 | 4 | 8) {
            return None;
        }
        let end = offset.checked_add(i64::from(width))?;
        self.memory.retain(|&(start, size), _| {
            start
                .checked_add(i64::from(size))
                .is_some_and(|stop| stop <= offset || start >= end)
        });
        let value = match value {
            Expr::Const(..) => value.low(width * 8),
            value => value,
        };
        self.memory.insert((offset, width), value);
        self.writes.insert((offset, width));
        Some(())
    }

    fn eval(&mut self, expr: &Expr, list: &List) -> Option<Expr> {
        match expr {
            Expr::Const(..) => Some(expr.clone()),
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
                if *width == 32 && matches!(value, Expr::Const(..)) {
                    return Some(value.low(32));
                }
                Some(if *width == 32 {
                    list.cut_to_word(value)
                } else {
                    value
                })
            }
            Expr::Bin {
                op,
                width,
                lhs,
                rhs,
            } => {
                let lhs = self.eval(lhs, list)?;
                let rhs = self.eval(rhs, list)?;
                if *op == BinOp::And && rhs == Expr::number(0xffff_ffff) {
                    return Some(list.cut_to_word(lhs));
                }
                let value = if *op == BinOp::Add {
                    add(lhs, rhs)
                } else {
                    Expr::op(*op, *width, lhs, rhs)
                };
                Some(
                    if self.bits != 0
                        && vlk_ir::ir::visit::reads_any(&value, |register| {
                            register == STACK || self.symbols.contains(&register)
                        })
                    {
                        canonical(&value, self.bits)
                    } else {
                        value
                    },
                )
            }
            Expr::Select(select) => {
                let Select {
                    cond,
                    width,
                    lhs,
                    rhs,
                    then,
                    els,
                    ..
                } = &**select;
                let bits = u32::from(*width);
                let Some(Expr::Const(left, _)) = self.eval(lhs, list) else {
                    return None;
                };
                let Some(Expr::Const(right, _)) = self.eval(rhs, list) else {
                    return None;
                };
                let chosen = if vlk_ir::ir::semantics::holds(*cond, left, right, bits) {
                    then
                } else {
                    els
                };
                self.eval(chosen, list)
            }
            Expr::SignExtend { value, width } => {
                if !matches!(width, 1 | 2 | 4 | 8) {
                    return None;
                }
                let value = self.eval(value, list)?;
                match value {
                    Expr::Const(value, _) => Some(Expr::number(
                        vlk_ir::ir::semantics::sign_extend(value, u32::from(*width) * 8) as u64,
                    )),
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
                let addr = self.eval(addr, list)?;
                if let Some(offset) = slot(&addr, list.sp) {
                    let word = |value: &Expr| {
                        *width == 4
                            && list.layout.list.descriptor().pointer == 4
                            && address_like(value, list.sp)
                    };
                    return Some(match self.read(offset, *width) {
                        None => Expr::Load {
                            addr: Box::new(addr),
                            width: *width,
                            signed: *signed,
                        },
                        Some(Expr::Const(value, _)) if *signed => Expr::number(
                            vlk_ir::ir::semantics::sign_extend(value, u32::from(*width) * 8) as u64,
                        ),
                        Some(value) if *width == 8 || word(&value) => value,
                        Some(value) if *signed => Expr::SignExtend {
                            value: Box::new(value),
                            width: *width,
                        },
                        Some(value) => value.low(width * 8),
                    });
                }
                if address_like(&addr, list.sp) {
                    self.loaded.insert((addr.clone(), *width));
                    return Some(Expr::Load {
                        addr: Box::new(addr),
                        width: *width,
                        signed: *signed,
                    });
                }
                None
            }
            Expr::Apply { op, args } => {
                let mut values = Vec::new();
                for arg in args {
                    let value = self.eval(arg, list)?;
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
    crate::observer::checked("passes::va_list::recover", ir, |ir| {
        recover_unchecked(ir, facts);
    });
}

/// Where the stack parameters end, when they follow one another.
fn stack_parameters_end(ir: &FunctionIr) -> Option<i64> {
    let word = u64::from(vlk_arch::arch::pointer_bytes(ir.isa));
    ir.declaration.stack_params.iter().try_fold(
        ir.declaration.convention.stack_arguments()?,
        |end, param| {
            (param.offset == end)
                .then(|| end.checked_add_unsigned(param.size.next_multiple_of(word)))?
        },
    )
}

fn recover_unchecked(ir: &mut FunctionIr, facts: &Facts<'_>) -> Option<()> {
    if (!ir.declaration.variadic && !facts.declared_variadic) || ir.code.blocks.is_empty() {
        return None;
    }
    let named_on_stack = ir.declaration.convention == Convention::Cdecl;
    if ir.declaration.stack_params.is_empty() == named_on_stack
        || ir.declaration.params.is_empty() != named_on_stack
    {
        return None;
    }
    let mut layout = ir.declaration.convention.variadic()?;
    if ir.declaration.convention == Convention::Cdecl {
        layout.stack.start = stack_parameters_end(ir)?;
    }
    // Another system may use the registers of a convention with a list of its
    // own.
    let described = match ir.declaration.convention {
        Convention::Cdecl
        | Convention::AppleArm64
        | Convention::Aapcs32
        | Convention::AppleArm32
        | Convention::PowerPc => true,
        Convention::SysV => matches!(
            facts.format,
            Some(Format::Elf | Format::MachO | Format::Raw)
        ),
        // Elsewhere a function that declares it has the list of Windows too.
        Convention::Win64 => true,
        Convention::WindowsArm64 => {
            matches!(facts.format, Some(Format::Pe | Format::Coff | Format::Raw))
        }
        _ => matches!(facts.format, Some(Format::Elf | Format::Raw)),
    };
    let ordered = match ir.isa {
        Isa::PowerPc => ir.big_endian,
        // A big-endian 64-bit PowerPC ELF is most likely ELF v1, whose
        // parameter save area starts elsewhere.
        Isa::X86_64 | Isa::AArch64 | Isa::PowerPc64 => !ir.big_endian,
        _ => true,
    };
    if !described || !ordered {
        return None;
    }
    if !in_leading_registers(ir) {
        return None;
    }
    let mut recovered = passed::recover(ir, layout, facts)
        .or_else(|| recover_reads(ir, layout, facts))
        .or_else(|| addressed::recover(ir, layout))?;
    ends::insert(&mut recovered, layout.list);
    *ir = recovered;
    Some(())
}

/// Turns each read of an argument into `va_arg`, when all can be told apart.
fn recover_reads(ir: &FunctionIr, layout: Variadic, facts: &Facts<'_>) -> Option<FunctionIr> {
    let sp = vlk_arch::arch::stack_pointer(ir.isa);
    if !recoverable(ir, sp) {
        return None;
    }
    let mut candidate = ir.clone();
    candidate.declaration.variadic = true;
    let mut used = registers_of(ir);
    if [TOP, STACK, UNKNOWN, ARGUMENT]
        .iter()
        .any(|placeholder| used.contains(placeholder))
    {
        return None;
    }
    propagate_frame_addresses(&mut candidate, layout, sp);
    if contents::read_addresses(&mut candidate, layout.list.descriptor().pointer, sp) {
        propagate_frame_addresses(&mut candidate, layout, sp);
    }
    for block in &mut candidate.code.blocks {
        pass_stored_lists(&mut block.stmts, layout.list.descriptor().pointer, sp);
    }
    if layout.list == ListLayout::PowerPc {
        join_word_pairs(&mut candidate, sp, &mut used);
    }
    let guarded =
        crate::passes::register_saves::register_saves(&candidate).is_some_and(|saves| saves.guard);
    let init_blocks = if guarded { 3 } else { 1 };
    let cfg = vlk_ir::ir::cfg::Cfg::of(&candidate);
    if !cfg.predecessors[0].is_empty() {
        return None;
    }
    if init_blocks == 3 {
        let mut first = cfg.successors[0].to_vec();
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
    if init_blocks == 1 && !layout.has_register_area() {
        // Such a function shows no sign of its own: only its declaration
        // marks it variadic.
        let declared = facts.declared_variadic || ir.declaration.variadic;
        let saved = declared
            .then(|| read_registers_from_saves(&candidates[0], layout, sp, &mut used))
            .flatten();
        let whole = saved.as_ref().unwrap_or(&candidates[0]);
        let split = split_setups(whole, layout, facts, declared, sp, &mut used);
        candidates.extend(split);
    }
    let setup_block = init_blocks - 1;
    // The block that goes on where the setup ends, in place of the one that
    // sets the list up.
    let mut rests: Vec<Option<u64>> = candidates
        .iter()
        .map(|split| Some(split.code.blocks.get(1)?.start))
        .collect();
    let taken = matches!(layout.list, ListLayout::SysV | ListLayout::Aapcs64)
        .then(|| {
            let named = (named_registers(ir) as i64, named_floats(ir) as i64);
            let list = first_list(&candidates[0], layout, sp, named)?;
            unmoved::moved(&candidates[0], &list, &mut used)
        })
        .flatten();
    rests[0] = split_after_setup(&mut candidates[0], layout, setup_block, sp);
    if let Some((candidate, rest)) = taken {
        candidates.push(candidate);
        rests.push(rest);
    }
    for (candidate, rest) in candidates.iter().zip(rests) {
        let saves = crate::passes::register_saves::register_saves(candidate);
        if layout.saves.is_some() && saves.is_none() {
            continue;
        }
        let Some(initial) = initial_state(ir, candidate, layout, sp, init_blocks) else {
            continue;
        };
        let incoming = address(sp, layout.incoming(named_registers(ir) as i64));
        for (&(stack, width), value) in &initial.memory {
            if width != layout.list.descriptor().pointer || *value != incoming {
                continue;
            }
            let Some(base) = stack.checked_sub(layout.list.descriptor().stack) else {
                continue;
            };
            // Keep every subsequent field and extent calculation in range.
            if base.checked_add(32).is_none() {
                continue;
            }
            let list = List {
                floating: false,
                pair: false,
                layout,
                base,
                sp,
                named: named_registers(ir) as i64,
                named_floats: named_floats(ir) as i64,
            };
            let Some(areas) = initial_areas(candidate, &initial, &list) else {
                continue;
            };
            // The area starts with room for the named arguments, which is not saved to.
            let named: Vec<(i64, u8)> = areas
                .first()
                .filter(|_| layout.list == ListLayout::SysV)
                .and_then(|area| slot(area, sp))
                .into_iter()
                .flat_map(|area| [(area, 8 * list.named), (area + 48, 16 * list.named_floats)])
                .filter(|(_, size)| *size > 0)
                .filter_map(|(at, size)| Some((at, u8::try_from(size).ok()?)))
                .collect();
            let Some(start) = start(candidate, &list, saves.as_ref(), areas) else {
                continue;
            };
            let Some(mut saved) = saved_places(candidate, saves.as_ref(), sp) else {
                continue;
            };
            saved.extend(named);
            let setup = Setup {
                candidate,
                list,
                start: &start,
                saves: saves.as_ref(),
                saved: &saved,
                blocks: init_blocks,
                used: &used,
                facts,
            };
            // A pointer kept elsewhere for a while looks like another list.
            let recovered = if layout.has_register_area() {
                setup.recover(true)
            } else {
                setup.recover(false).or_else(|| setup.recover(true))
            };
            let Some(mut rewritten) = recovered else {
                continue;
            };
            if rest.is_some_and(|rest| {
                rewritten
                    .code
                    .blocks
                    .get(setup_block + 1)
                    .is_some_and(|block| block.start == rest)
            }) {
                let rest = rewritten.code.blocks.remove(setup_block + 1);
                rewritten.code.blocks[setup_block].stmts.extend(rest.stmts);
            }
            sign_unextended_arguments(&mut rewritten);
            return Some(rewritten);
        }
    }
    None
}

/// The first list that is given the arguments on the stack.
fn first_list(
    ir: &FunctionIr,
    layout: Variadic,
    sp: RegisterIndex,
    (named, named_floats): (i64, i64),
) -> Option<List> {
    let descriptor = layout.list.descriptor();
    let mut stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let at = stmts.find_map(|stmt| {
        let StmtKind::Store {
            addr, value, width, ..
        } = &stmt.kind
        else {
            return None;
        };
        let given = *width == descriptor.pointer && slot(value, sp) == Some(layout.incoming(named));
        given.then(|| slot(addr, sp)).flatten()
    })?;
    Some(List {
        floating: false,
        pair: false,
        layout,
        base: at.checked_sub(descriptor.stack)?,
        sp,
        named,
        named_floats,
    })
}

/// The first list a function sets up, and where.
struct Setup<'a> {
    candidate: &'a FunctionIr,
    list: List,
    start: &'a Stmt,
    saves: Option<&'a RegisterSaves>,
    /// The places of the saved registers, with those of the named ones.
    saved: &'a [(i64, u8)],
    /// How many blocks set it up.
    blocks: usize,
    used: &'a FxHashSet<RegisterIndex>,
    facts: &'a Facts<'a>,
}

impl Setup<'_> {
    /// The function with every argument it reads taken from a list, and every list it
    /// hands on named; where `further` allows more than one list.
    fn recover(&self, further: bool) -> Option<FunctionIr> {
        let Self { list, facts, .. } = *self;
        let sp = list.sp;
        let mut ir = self.candidate.clone();
        let mut copies = Vec::new();
        let mut name = |ir: &mut FunctionIr, list: &List| {
            registers::keep_in_list(ir, list);
            read_from_list(ir, list);
            copies.extend(passed::hand_on(ir, list, facts)?);
            Some(())
        };
        name(&mut ir, &list)?;
        // What only served to read the list or to pass it on would stand
        // between the statements of an access.
        super::dce::dce(&mut ir);
        let saves = crate::passes::register_saves::register_saves(&ir);
        if self.saves.is_some() != saves.is_some()
            || !place_start(&mut ir, &list, saves.as_ref(), self.blocks, self.start)
        {
            return None;
        }
        let mut lists = vec![list];
        let mut started_again = false;
        loop {
            let known = lists.len();
            let marked = if further {
                setups::mark(&mut ir, &mut lists, self.start, self.saved)
            } else {
                Vec::new()
            };
            if marked.is_empty() {
                break;
            }
            started_again = true;
            for list in &lists[..known] {
                if marked.contains(&list.base) {
                    read_from_list(&mut ir, list);
                }
            }
            for list in &lists[known..] {
                name(&mut ir, list)?;
            }
            super::dce::dce(&mut ir);
        }
        if further && !started_again && !list.layout.has_register_area() {
            return None;
        }
        let mut fresh = self.used.clone();
        let classes: Vec<Vec<List>> = lists.iter().map(|list| list.classes()).collect();
        for list in &lists {
            read_arguments_first(&mut ir, list, &mut fresh);
        }
        let frame = contents::Frame::new(&lists, self.saved, ir.big_endian);
        while let Some(next) = region::recover(&ir, &classes, &frame, &mut fresh) {
            ir = next;
        }
        if !ir
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(takes_from_list)
        {
            return None;
        }
        for list in &lists {
            ways::join(&mut ir, list);
        }
        super::dce::dce(&mut ir);
        // A slot that holds the address of a list or of the saves, as
        // unoptimized code keeps one, goes when nothing reads it.
        let size = u8::try_from(list.layout.list.descriptor().size).ok()?;
        let mut addressed = self.saved.to_vec();
        addressed.extend(lists.iter().map(|list| (list.base, size)));
        // So does one that holds the address of an argument.
        let incoming = list.layout.incoming(list.named);
        addressed.extend(
            ir.code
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
        drop_unused_addresses(&mut ir, sp, &addressed);
        passed::settle(&mut ir, facts)?;
        passed::drop_unused(&mut ir, &address(sp, list.base));
        let own: Vec<_> = self.saved.iter().chain(&copies).copied().collect();
        // Nothing but the lists' own statements may still observe the
        // saved registers, a list or its address.
        let seen = observed(&ir, |expr| {
            references_ranges(expr, sp, &own)
                || lists.iter().any(|list| mentions_list(expr, list))
                || mentions_arguments(expr, incoming, sp)
        });
        (!seen).then_some(ir)
    }
}

/// Whether `stmt` reads an argument from a list or hands a list on.
fn takes_from_list(stmt: &Stmt) -> bool {
    matches!(
        &stmt.kind,
        StmtKind::Machine {
            instruction: MachineInstruction::VaArg(_),
            ..
        }
    ) || matches!(&stmt.kind, StmtKind::Call(_))
        && stmt
            .operands()
            .into_iter()
            .any(vlk_ir::ir::va_list::is_list)
}

/// Ends the block that sets a list up before it first reads one or does what
/// a setup does not, and gives where the rest starts: a function without a
/// branch has all in one block.
fn split_after_setup(
    ir: &mut FunctionIr,
    layout: Variadic,
    block: usize,
    sp: RegisterIndex,
) -> Option<u64> {
    let descriptor = layout.list.descriptor();
    let incoming = layout.incoming(0);
    let mut lists: Vec<(i64, u8)> = Vec::new();
    let end = ir.code.blocks[block].stmts.iter().position(|stmt| {
        if stmt
            .operands()
            .into_iter()
            .any(|expr| reads_slots(expr, sp, &lists))
        {
            return true;
        }
        match &stmt.kind {
            StmtKind::Assign { .. } | StmtKind::Br { .. } | StmtKind::Brif { .. } => false,
            StmtKind::Store {
                addr, value, width, ..
            } => {
                let Some(at) = slot(addr, sp) else {
                    return true;
                };
                if *width == descriptor.pointer
                    && slot(value, sp).is_some_and(|value| value >= incoming)
                    && let Ok(size) = u8::try_from(descriptor.size)
                {
                    lists.push((at - descriptor.stack, size));
                }
                false
            }
            _ => true,
        }
    })?;
    let start = vlk_ir::ir::cfg::UnusedStarts::of(ir).take();
    let stmts = ir.code.blocks[block].stmts.split_off(end);
    ir.code
        .blocks
        .insert(block + 1, vlk_ir::ir::Block { start, stmts });
    Some(start)
}

/// Reads what a statement loads through a pointer that comes from `list` into
/// a register of its own first, so that the argument is there before a call, a
/// return or a store elsewhere uses it.
fn read_arguments_first(ir: &mut FunctionIr, list: &List, used: &mut FxHashSet<RegisterIndex>) {
    fn comes_from(
        expr: &Expr,
        sp: RegisterIndex,
        slots: &[(i64, u8)],
        registers: &FxHashSet<RegisterIndex>,
    ) -> bool {
        reads_slots(expr, sp, slots)
            || registers
                .iter()
                .any(|register| vlk_ir::ir::visit::reads_register(expr, *register))
    }
    fn take(
        expr: &mut Expr,
        list: &dyn Fn(&Expr) -> bool,
        found: &mut dyn FnMut(&Expr) -> Option<Expr>,
    ) {
        if let Expr::Load { addr, .. } = expr
            && list(addr)
        {
            if let Some(value) = found(expr) {
                *expr = value;
            }
            return;
        }
        for child in vlk_ir::ir::visit::children_mut(expr) {
            take(child, list, found);
        }
    }
    let mut slots = list.fields();
    let mut registers = FxHashSet::default();
    loop {
        let before = slots.len() + registers.len();
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. }
                    if comes_from(value, list.sp, &slots, &registers) =>
                {
                    registers.insert(dest.index);
                }
                StmtKind::Store {
                    addr, value, width, ..
                } if comes_from(value, list.sp, &slots, &registers) => {
                    slots.extend(
                        slot(addr, list.sp)
                            .map(|at| (at, *width))
                            .filter(|place| !slots.contains(place)),
                    );
                }
                _ => {}
            }
        }
        if slots.len() + registers.len() == before {
            break;
        }
    }
    let argument = |addr: &Expr| {
        slot(addr, list.sp).is_none() && comes_from(addr, list.sp, &slots, &registers)
    };
    for block in &mut ir.code.blocks {
        for mut stmt in std::mem::take(&mut block.stmts) {
            let stays = match &stmt.kind {
                StmtKind::Assign { .. } => true,
                StmtKind::Store { addr, .. } => slot(addr, list.sp).is_some(),
                _ => false,
            };
            if !stays {
                let mut reads = Vec::new();
                for operand in stmt.operands_mut() {
                    take(operand, &argument, &mut |load| {
                        let index = fresh_register(used)?;
                        reads.push(Stmt::assign(RegRef { index, width: 64 }, load.clone()));
                        Some(Expr::reg(index, 64))
                    });
                }
                block.stmts.extend(reads);
            }
            block.stmts.push(stmt);
        }
    }
}

/// The registers `ir` reads or writes.
fn registers_of(ir: &FunctionIr) -> FxHashSet<RegisterIndex> {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            writes.into_iter().chain(reads)
        })
        .collect()
}

/// Whether a call or statement of `ir` may read or write what it does not
/// name, or moves the stack pointer.
fn leaves_frame_open(ir: &FunctionIr, sp: RegisterIndex) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| {
            matches!(&stmt.kind, StmtKind::Unsupported { .. })
                || matches!(stmt.call(), Some(Call { args: None, .. }))
                || vlk_ir::ir::visit::statement_writes_register(stmt, sp)
        })
}

/// The slots `saves` keep the argument registers in, each with its width.
fn saved_places(
    ir: &FunctionIr,
    saves: Option<&RegisterSaves>,
    sp: RegisterIndex,
) -> Option<Vec<(i64, u8)>> {
    saves
        .into_iter()
        .flat_map(|saves| &saves.stores)
        .map(
            |(block, position)| match &ir.code.blocks[*block].stmts[*position].kind {
                StmtKind::Store { addr, width, .. } => Some((slot(addr, sp)?, *width)),
                _ => None,
            },
        )
        .collect()
}

/// Whether an expression outside the statements and values of the list
/// itself is one that `sees` it.
fn observed(ir: &FunctionIr, sees: impl Fn(&Expr) -> bool) -> bool {
    ir.code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| !vlk_ir::ir::va_list::is_list_access(stmt))
        .flat_map(Stmt::operands)
        .any(|expr| !vlk_ir::ir::va_list::is_list(expr) && sees(expr))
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
    layout: Variadic,
    sp: RegisterIndex,
    used: &mut FxHashSet<RegisterIndex>,
) -> Option<FunctionIr> {
    let (area, word) = layout.joined_saves()?;
    let size = i64::from(word);
    let named = named_registers(ir);
    let registers = ir.declaration.convention.arguments().get(named..)?;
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
    rest.code.blocks[0].stmts.retain(|stmt| {
        let save = saves_register(stmt);
        kept.extend(save.map(|position| (slots[position].0, registers[position])));
        save.is_none()
    });
    // Where the code saves them all, it may use the area as `va_start` leaves
    // it.
    let whole = kept.len() == registers.len();
    if !whole {
        for stmt in rest
            .code
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.stmts)
        {
            for expr in stmt.operands_mut() {
                read_kept_registers(expr, &kept, (word, ir.big_endian), sp);
            }
        }
    }
    let uses_area = rest
        .code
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
    let ssa = crate::ssa::build(&rest)?;
    let demand = crate::ssa::demanded_bits(&ssa, &[], &Default::default());
    let bits = |register: &RegisterIndex| demand.get(*ssa.entry.get(register)?).copied();
    let read = registers
        .iter()
        .take_while(|register| bits(register).is_some())
        .count();
    if read == 0
        || registers[read..]
            .iter()
            .any(|register| bits(register).is_some())
    {
        return None;
    }
    let mut entry = saves;
    let mut values = Vec::new();
    for (register, (at, _)) in registers[..read].iter().zip(slots) {
        let width = if bits(register)? >> 32 == 0 { 4 } else { word };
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
    for stmt in rest
        .code
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        for expr in stmt.operands_mut() {
            rename_reads(expr, &values);
        }
    }
    rest.entry_statements().splice(0..0, entry);
    Some(rest)
}

/// Whether a statement may read one of `registers` after another has written
/// it.
fn read_after_write(ir: &FunctionIr, registers: &[RegisterIndex]) -> bool {
    let mut written: Vec<FxHashSet<RegisterIndex>> =
        vec![FxHashSet::default(); ir.code.blocks.len()];
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let successors = &cfg.successors;
    let mut pending: Vec<usize> = (0..ir.code.blocks.len()).collect();
    while let Some(block) = pending.pop() {
        let mut now = written[block].clone();
        for stmt in &ir.code.blocks[block].stmts {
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
    kept: &[(i64, RegisterIndex)],
    (word, big_endian): (u8, bool),
    sp: RegisterIndex,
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

fn rename_reads(expr: &mut Expr, names: &[(RegisterIndex, RegisterIndex)]) {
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
    layout: Variadic,
    facts: &Facts<'_>,
    declared: bool,
    sp: RegisterIndex,
    used: &mut FxHashSet<RegisterIndex>,
) -> Vec<FunctionIr> {
    let descriptor = layout.list.descriptor();
    let pointer = descriptor.pointer;
    let step = descriptor.stack_slots[0].0;
    let first = layout.incoming(named_registers(ir) as i64);
    let ir = crate::passes::register_saves::with_saves_first(ir).unwrap_or_else(|| ir.clone());
    let ir = &ir;
    let stmts = &ir.code.blocks[0].stmts;
    let initial = |stmt: &Stmt, at: i64| {
        matches!(&stmt.kind, StmtKind::Store { addr, value, width, .. }
            if *width == pointer && slot(addr, sp) == Some(at) && slot(value, sp) == Some(first))
    };
    let ends =
        |stmt: &Stmt| stmt.targets().next().is_some() || !vlk_ir::ir::cfg::runs_on(Some(stmt));
    // Another block may be the first to read an argument.
    let last = stmts.len() - usize::from(stmts.last().is_some_and(ends));
    let from = stmts
        .iter()
        .position(|stmt| match stmt {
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
        })
        .unwrap_or(last);
    let starts: FxHashSet<u64> = ir.code.blocks.iter().map(|block| block.start).collect();
    let Some(start) = (ir.code.blocks[0].start..).find(|start| !starts.contains(start)) else {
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
        let rest = split.code.blocks[0].stmts.split_off(from);
        if set.is_none() {
            split.code.blocks[0]
                .stmts
                .push(set_slot(at, address(sp, first), pointer, sp));
        }
        split
            .code
            .blocks
            .insert(1, vlk_ir::ir::Block { start, stmts: rest });
        read_arguments_from(&mut split, list, at, (pointer, first), sp);
        found.push(split);
    }
    // Where the compiler kept no slot, one below the frame takes a list that
    // each read moves past its argument. A call may take it from there.
    let mut whole = passed::with_frame_addresses(ir, sp);
    read_arguments_once(&mut whole.code.blocks[0].stmts, first, sp, used);
    let takes = |stmt: &Stmt, position: usize| match (facts.takes_list)(stmt) {
        Some(list) => list == position,
        None => passed::any_callee(layout),
    };
    // The setup lasts while only its addresses are stored.
    let from = whole.code.blocks[0]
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
        for ((block, position), argument) in &order.passed {
            if let Some(Call {
                args: Some(args), ..
            }) = split.code.blocks[*block].stmts[*position].call_mut()
            {
                args[*argument] = Expr::Load {
                    addr: Box::new(address(sp, at)),
                    width: pointer,
                    signed: false,
                };
            }
        }
        for ((block, position), count) in order.reads.iter().rev() {
            let next = first + step * (*count as i64 + 1);
            split.code.blocks[*block]
                .stmts
                .insert(*position, set_slot(at, address(sp, next), pointer, sp));
        }
        let rest = split.code.blocks[0].stmts.split_off(from);
        split.code.blocks[0]
            .stmts
            .push(set_slot(at, address(sp, first), pointer, sp));
        split
            .code
            .blocks
            .insert(1, vlk_ir::ir::Block { start, stmts: rest });
        read_arguments_from(&mut split, list, at, (pointer, first), sp);
        found.push(split);
    }
    found
}

/// Gives the calls of `stmts`, a block, what a slot was set to in place of the slot, if that
/// is an address in the frame or what another slot still holds: code that passes arguments
/// on the stack stores a list there.
fn pass_stored_lists(stmts: &mut [Stmt], pointer: u8, sp: RegisterIndex) {
    let read = |expr: &Expr| match expr {
        Expr::Load { addr, width, .. } if *width == pointer => {
            slot(addr, sp).map(|at| (at, pointer))
        }
        _ => None,
    };
    let mut held: FxHashMap<(i64, u8), Expr> = FxHashMap::default();
    for stmt in stmts {
        if let Some(Call {
            args: Some(args), ..
        }) = stmt.call_mut()
        {
            for arg in args {
                if let Some(value) = read(arg).and_then(|place| held.get(&place)) {
                    *arg = value.clone();
                }
            }
        }
        match &stmt.kind {
            StmtKind::Store {
                addr, value, width, ..
            } if let Some(at) = slot(addr, sp) => {
                let place = (at, *width);
                let apart = |other| vlk_ir::ir::frame::apart(other, place);
                held.retain(|other, value| apart(*other) && read(value).is_none_or(apart));
                let source = read(value);
                if *width == pointer && (slot(value, sp).is_some() || source.is_some_and(apart)) {
                    let value = source
                        .and_then(|source| held.get(&source))
                        .unwrap_or(value)
                        .clone();
                    held.insert(place, value);
                }
            }
            StmtKind::Assign { .. } => {}
            _ => held.clear(),
        }
    }
}

fn set_slot(at: i64, value: Expr, width: u8, sp: RegisterIndex) -> Stmt {
    Stmt::store(address(sp, at), value, width)
}

/// Reads each argument that `stmts`, a block, loads more than once into a
/// register first, where nothing on the way may write it: code that passes
/// an argument on the stack stores there what the call takes.
fn read_arguments_once(
    stmts: &mut Vec<Stmt>,
    first: i64,
    sp: RegisterIndex,
    used: &mut FxHashSet<RegisterIndex>,
) {
    fn loads<'a>(expr: &'a Expr, first: i64, sp: RegisterIndex, found: &mut Vec<&'a Expr>) {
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
    fn replace(expr: &mut Expr, load: &Expr, register: RegisterIndex) {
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

/// The statements that take a list no slot keeps, by block and position.
#[derive(Default)]
struct Order {
    /// Those that read an argument, and how many were read before.
    reads: Vec<((usize, usize), usize)>,
    /// The calls that take the list past those read before, and as which
    /// argument.
    passed: Vec<((usize, usize), usize)>,
}

/// What one statement takes of the arguments on the stack.
#[derive(Default)]
struct Taken {
    /// The offset and the width of the one it reads.
    read: Option<(i64, u8)>,
    /// The argument that hands on the address of one, and its offset.
    passed: Option<(usize, i64)>,
}

/// What `stmt` takes of the arguments from `first` on; none when it reads
/// several or uses an address otherwise. `takes` tells whether a call may take
/// a list as an argument.
fn taken_by(
    stmt: &Stmt,
    first: i64,
    sp: RegisterIndex,
    takes: &dyn Fn(&Stmt, usize) -> bool,
) -> Option<Taken> {
    fn collect(expr: &Expr, first: i64, sp: RegisterIndex, found: &mut Vec<Option<(i64, u8)>>) {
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
    let mut found = Vec::new();
    let mut passed = None;
    match &stmt.kind {
        // A variable that keeps the address, which goes when nothing reads it.
        StmtKind::Assign { value, .. } if slot(value, sp).is_some() => {}
        StmtKind::Store { addr, value, .. }
            if slot(addr, sp).is_some_and(|at| at < first) && slot(value, sp).is_some() => {}
        StmtKind::Call(call)
            if let Call {
                args: Some(args),
                through,
                ..
            } = &**call =>
        {
            for (argument, expr) in args.iter().enumerate() {
                match slot(expr, sp) {
                    Some(at) if at >= first && passed.is_none() && takes(stmt, argument) => {
                        passed = Some((argument, at));
                    }
                    _ => collect(expr, first, sp, &mut found),
                }
            }
            for expr in through.iter() {
                collect(expr, first, sp, &mut found);
            }
        }
        _ => {
            for expr in stmt.operands() {
                collect(expr, first, sp, &mut found);
            }
        }
    }
    let read = match found.as_slice() {
        [] => None,
        [Some(read)] => Some(*read),
        _ => return None,
    };
    Some(Taken { read, passed })
}

/// Where the code, in the first block from `from` on, reads the arguments from
/// `first` on, each `step` bytes past the last, once and in order on every way,
/// and hands on the address of the next one; none when anything else reads
/// them or uses their addresses.
fn reads_in_order(
    ir: &FunctionIr,
    from: usize,
    (step, first): (i64, i64),
    sp: RegisterIndex,
    takes: &dyn Fn(&Stmt, usize) -> bool,
) -> Option<Order> {
    let taken: Vec<Vec<Taken>> = ir
        .code
        .blocks
        .iter()
        .enumerate()
        .map(|(block, contents)| {
            contents
                .stmts
                .iter()
                .enumerate()
                .map(|(position, stmt)| {
                    if (block, position) < (0, from) {
                        Some(Taken::default())
                    } else {
                        taken_by(stmt, first, sp, takes)
                    }
                })
                .collect()
        })
        .collect::<Option<_>>()?;
    // How many arguments were read, unless that depends on the way.
    let mut counts = vlk_ir::ir::cfg::analysis(
        |count: &mut Option<usize>, at: vlk_ir::ir::cfg::Place, _: &Stmt| {
            if taken[at.block][at.position].read.is_some() {
                *count = count.map(|count| count + 1);
            }
        },
        |known: &mut Option<usize>, other: &Option<usize>| {
            let differ = known.is_some() && known != other;
            if differ {
                *known = None;
            }
            differ
        },
    );
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let entries = vlk_ir::ir::cfg::forward(&mut counts, &ir.code.blocks, &cfg, [(0, Some(0))]);
    let mut order = Order::default();
    for (block, (contents, entry)) in taken.iter().zip(entries).enumerate() {
        let mut count = entry.flatten();
        for (position, Taken { read, passed }) in contents.iter().enumerate() {
            if let Some((offset, width)) = read {
                let before = count?;
                let at = first + step * before as i64 + padding(step, *width, ir.big_endian);
                if i64::from(*width) > step || *offset != at {
                    return None;
                }
                order.reads.push(((block, position), before));
                count = Some(before + 1);
            }
            if let Some((argument, at)) = passed {
                if *at != first + step * count? as i64 {
                    return None;
                }
                order.passed.push(((block, position), *argument));
            }
        }
    }
    (!order.reads.is_empty()).then_some(order)
}

fn lowest_slot(expr: &Expr, sp: RegisterIndex) -> Option<i64> {
    slot(expr, sp).or_else(|| {
        vlk_ir::ir::visit::children(expr)
            .into_iter()
            .filter_map(|expr| lowest_slot(expr, sp))
            .min()
    })
}

/// Where a slot for a pointer fits below every frame address of `ir`.
fn below_frame(ir: &FunctionIr, sp: RegisterIndex) -> Option<i64> {
    let lowest = ir
        .code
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
    list: RegisterIndex,
    at: i64,
    (pointer, first): (u8, i64),
    sp: RegisterIndex,
) {
    for stmt in ir.code.blocks[1..]
        .iter_mut()
        .flat_map(|block| &mut block.stmts)
    {
        for expr in stmt.operands_mut() {
            find_arguments_from(expr, list, first, sp);
        }
    }
    ir.code.blocks[1].stmts.insert(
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

fn mentions_arguments(expr: &Expr, first: i64, sp: RegisterIndex) -> bool {
    match slot(expr, sp) {
        Some(offset) => offset >= first,
        None => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|expr| mentions_arguments(expr, first, sp)),
    }
}

/// Reads the addresses from `first` past `sp` on as so far past `register`.
fn find_arguments_from(expr: &mut Expr, register: RegisterIndex, first: i64, sp: RegisterIndex) {
    match slot(expr, sp) {
        Some(offset) if offset >= first => {
            let start = Expr::reg(register, 64);
            *expr = match offset - first {
                0 => start,
                past => add(start, Expr::number(past as u64)),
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
fn fresh_register(used: &mut FxHashSet<RegisterIndex>) -> Option<RegisterIndex> {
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
    saves: Option<&RegisterSaves>,
    areas: Vec<Expr>,
) -> Option<Stmt> {
    let mut stores = Vec::new();
    let mut guard = None;
    if let Some(saves) = saves {
        for (block, position) in &saves.stores {
            let StmtKind::Store {
                addr, value, width, ..
            } = &ir.code.blocks[*block].stmts[*position].kind
            else {
                return None;
            };
            stores.push((slot(addr, list.sp)?, *width, value.clone()));
        }
        if saves.guard {
            guard = Some(Expr::reg(vlk_arch::arch::RETURN, 64));
        }
    }
    let saved = |register: RegisterIndex| {
        stores
            .iter()
            .find(|(_, _, value)| matches!(value, Expr::Reg { index, .. } if *index == register))
            .map(|(_, _, value)| value.clone())
    };
    let arguments = ir.declaration.convention.arguments();
    let first = arguments
        .iter()
        .position(|register| saved(*register).is_some())
        .unwrap_or(arguments.len());
    let mut inputs = vec![
        address(list.sp, list.base),
        address(list.sp, list.layout.incoming(list.named)),
    ];
    inputs.extend(areas);
    let kept = arguments[first..]
        .iter()
        .map_while(|register| saved(*register));
    inputs.extend(kept);
    let mut floats = 0;
    if list.layout.has_register_area() && saves.is_some_and(|saves| saves.floats) {
        let unnamed = &saves?.unnamed_floats;
        for register in unnamed {
            for half in 0..list.layout.list.float_halves() as RegisterIndex {
                inputs.push(saved(register + half)?);
            }
        }
        floats = unnamed.len();
    }
    inputs.extend(guard.clone());
    let start = Stmt::machine(
        MachineInstruction::VaStart(Start {
            layout: list.layout.list,
            named: u8::try_from(list.named).ok()?,
            named_floats: u8::try_from(list.named_floats).ok()?,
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
    let fields = list.layout.list.descriptor().fields.len();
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
                Expr::Select(select) if guard.is_some() => &select.els,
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

/// Whether `stmt` stores to a field of the list, or to both counts at once.
fn sets_up(list: &List, stmt: &Stmt) -> bool {
    let descriptor = list.layout.list.descriptor();
    matches!(&stmt.kind, StmtKind::Store { addr, width, .. }
        if slot(addr, list.sp).is_some_and(|offset| list.fields().iter().any(|(field, size)|
            offset >= *field && offset.checked_add(i64::from(*width)).is_some_and(|end| end <= field + i64::from(*size))
        ) || descriptor.counters.is_some_and(|(at, size)| *width == size && offset == list.base + at)))
}

/// Puts `start` in place of the saves and of the stores that set up the
/// list: where the last of them was, or where the first was when something
/// between them reads what they write. All it stores is known on entry. False
/// where something between them writes there too, or reads what is not stored
/// yet.
fn place_start(
    ir: &mut FunctionIr,
    list: &List,
    saves: Option<&RegisterSaves>,
    init_blocks: usize,
    start: &Stmt,
) -> bool {
    let mut removed: Vec<(usize, usize)> = saves
        .into_iter()
        .flat_map(|saves| saves.stores.iter().copied())
        .collect();
    if saves.is_some_and(|saves| saves.guard) {
        removed.push((0, ir.code.blocks[0].stmts.len() - 1));
    }
    let entry = || {
        ir.code
            .blocks
            .iter()
            .enumerate()
            .take(init_blocks)
            .flat_map(|(block, contents)| {
                contents
                    .stmts
                    .iter()
                    .enumerate()
                    .map(move |(position, stmt)| ((block, position), stmt))
            })
    };
    for (at, stmt) in entry() {
        if sets_up(list, stmt) && !removed.contains(&at) {
            removed.push(at);
        }
    }
    removed.sort_unstable();
    let (Some(&first), Some(&last)) = (removed.first(), removed.last()) else {
        return false;
    };
    let range = |stmt: &Stmt| match &stmt.kind {
        StmtKind::Store { addr, width, .. } => slot(addr, list.sp).map(|offset| (offset, *width)),
        _ => None,
    };
    let written: Vec<(i64, u8)> = vlk_ir::ir::va_list::expansion(start, ir.big_endian)
        .into_iter()
        .flatten()
        .filter_map(|stmt| range(&stmt))
        .collect();
    let mut saved = FxHashSet::default();
    for input in start.operands() {
        vlk_ir::ir::visit::collect_reads(input, &mut saved);
    }
    let reads = |stmt: &Stmt, slots: &[(i64, u8)]| {
        stmt.operands()
            .into_iter()
            .any(|expr| reads_slots(expr, list.sp, slots))
    };
    let mut early = false;
    for (at, stmt) in entry().filter(|(at, _)| (first..last).contains(at)) {
        if removed.contains(&at) {
            continue;
        }
        let pending: Vec<(i64, u8)> = entry()
            .filter(|(other, _)| *other > at && removed.contains(other))
            .filter_map(|(_, stmt)| range(stmt))
            .collect();
        let overwrites = matches!(&stmt.kind, StmtKind::Store { .. })
            && range(stmt).is_none_or(|(offset, width)| {
                written.iter().any(|(start, size)| {
                    offset < start + i64::from(*size) && offset + i64::from(width) > *start
                })
            });
        if overwrites || reads(stmt, &pending) {
            return false;
        }
        early |= reads(stmt, &written)
            || vlk_ir::ir::visit::statement_writes(stmt)
                .iter()
                .any(|register| saved.contains(&register));
    }
    let place = if early { first } else { last };
    let at = ir.code.blocks[place.0].stmts[place.1].at;
    ir.code.blocks[place.0].stmts[place.1] = start.clone().with_origin(at);
    for &(block, position) in removed.iter().rev() {
        if (block, position) != place {
            ir.code.blocks[block].stmts.remove(position);
        }
    }
    true
}

/// How many registers of the general arguments the parameters of `ir` take.
fn named_registers(ir: &FunctionIr) -> usize {
    let outside = ir.declaration.convention.indirect_result();
    let floats = ir.declaration.convention.float_arguments();
    let params = ir.declaration.params.iter();
    params
        .filter(|param| Some(param.index) != outside && !floats.contains(&param.index))
        .count()
}

/// How many floating-point registers its parameters take.
fn named_floats(ir: &FunctionIr) -> usize {
    let floats = ir.declaration.convention.float_arguments();
    let params = ir.declaration.params.iter();
    params.filter(|param| floats.contains(&param.index)).count()
}

/// Whether the parameters of `ir` take the first registers of each kind, one each.
fn in_leading_registers(ir: &FunctionIr) -> bool {
    let convention = ir.declaration.convention;
    let floats = convention.float_arguments();
    let apart = convention
        .variadic()
        .is_some_and(|layout| matches!(layout.list, ListLayout::SysV | ListLayout::Aapcs64));
    let (mut integers, mut taken) = (convention.arguments().iter(), floats.iter());
    ir.declaration
        .params
        .iter()
        .filter(|param| Some(param.index) != convention.indirect_result())
        .all(|param| {
            if apart && floats.contains(&param.index) {
                taken.next() == Some(&param.index) && param.ty.is_sse_float()
            } else {
                integers.next() == Some(&param.index) && in_general_register(&param.ty)
            }
        })
}

/// Whether a parameter of type `ty` takes one general register.
fn in_general_register(ty: &CType) -> bool {
    ty.is_pointer() || matches!(ty.integer(), Some((32 | 64, _)))
}

/// Whether a function that returns `ty` returns nothing or one number.
fn plain_result(ty: &CType) -> bool {
    *ty == CType::Void || ty.integer().is_some() || ty.is_sse_float()
}

/// Whether every statement and edge of the function is known, and nothing
/// but its registers and the list tell its arguments: its declaration places each structure
/// among them in general registers, and its result.
fn recoverable(ir: &FunctionIr, sp: RegisterIndex) -> bool {
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let ends = ir
        .code
        .blocks
        .last()
        .is_some_and(|block| !vlk_ir::ir::cfg::runs_on(block.stmts.last()));
    ends && !leaves_frame_open(ir, sp)
        && !(0..ir.code.blocks.len()).any(|block| cfg.leaves(block))
        && plain_result(&ir.declaration.ret_type)
        && ir.declaration.signature.as_ref().is_none_or(|signature| {
            let placed = signature.abi.as_ref().ok();
            let result = placed.is_some_and(|abi| abi.result.is_some());
            let mut arguments = placed.into_iter().flat_map(|abi| &abi.arguments);
            (result || plain_result(&signature.ret))
                && signature.params.iter().all(|(_, ty)| {
                    let placed = arguments.next();
                    in_general_register(ty)
                        || ty.is_sse_float()
                        || placed.is_some_and(in_general_registers)
                })
        })
}

/// Whether a structure is passed in general registers alone, itself or its address.
fn in_general_registers(value: &ValueAbi) -> bool {
    value.aggregate
        && match &value.passing {
            Passing::Direct(pieces) => pieces.iter().all(|piece| {
                piece.class == Some(RegisterClass::Integer)
                    && matches!(piece.location, AbiLocation::Register(_))
            }),
            Passing::Indirect { pointer, .. } => matches!(pointer, AbiLocation::Register(_)),
        }
}

/// Replaces in `candidate` the reads of each register that the entry
/// blocks of `ir` set once to a frame address with that address, and writes
/// every frame address in one form.
fn propagate_frame_addresses(candidate: &mut FunctionIr, layout: Variadic, sp: RegisterIndex) {
    normalize_addresses(candidate, sp);
    let address = vlk_arch::arch::pointer_bits(candidate.isa);
    let arguments = candidate.declaration.convention.arguments();
    forward(
        &mut candidate.code.blocks[0].stmts,
        arguments,
        (sp, address),
    );
    // Propagate frame addresses only when their definition is unique.
    let mut writes: FxHashMap<RegisterIndex, usize> = FxHashMap::default();
    let mut first_reads = FxHashMap::default();
    for (block, contents) in candidate.code.blocks.iter().enumerate() {
        for (position, stmt) in contents.stmts.iter().enumerate() {
            for register in vlk_ir::ir::visit::statement_writes(stmt) {
                *writes.entry(register).or_default() += 1;
            }
            for register in vlk_ir::ir::visit::statement_reads(stmt) {
                first_reads.entry(register).or_insert((block, position));
            }
        }
    }
    let mut aliases = Vec::new();
    let entry_blocks: &[usize] = if layout.list == ListLayout::SysV {
        &[0, 2]
    } else {
        &[0]
    };
    for &block in entry_blocks {
        let Some(contents) = candidate.code.blocks.get(block) else {
            continue;
        };
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if let StmtKind::Assign { dest, value, .. } = &stmt.kind
                && dest.width == 64
                && slot(value, sp).is_some()
                && writes.get(&dest.index) == Some(&1)
                && first_reads
                    .get(&dest.index)
                    .is_none_or(|read| *read >= (block, position))
            {
                aliases.push((dest.index, value.clone()));
            }
        }
    }
    for stmt in candidate
        .code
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
fn replace_whole(expr: &mut Expr, held: &Remembered<RegisterIndex, Expr>, address: u8) {
    if let Expr::Reg { index, width } = expr {
        if *width >= address
            && let Some(value) = held.get(*index)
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
fn forward(stmts: &mut [Stmt], arguments: &[RegisterIndex], (sp, address): (RegisterIndex, u8)) {
    let mut held = Remembered::default();
    let mut written: FxHashSet<RegisterIndex> = FxHashSet::default();
    for stmt in stmts {
        for expr in stmt.operands_mut() {
            replace_whole(expr, &held, address);
            if let Some(offset) = slot(expr, sp) {
                *expr = self::address(sp, offset);
            }
        }
        held.step(stmt);
        written.extend(vlk_ir::ir::visit::statement_writes(stmt));
        if let StmtKind::Assign { dest, value, .. } = &mut stmt.kind
            && dest.width >= address
            && (slot(value, sp).is_some()
                || matches!(value, Expr::Reg { index, width }
                    if *width >= address
                        && arguments.contains(index)
                        && !written.contains(index)))
        {
            held.insert(dest.index, value.clone(), dest.index, &[value]);
        }
    }
}

/// The registers and frame bytes as the first blocks of `candidate` leave
/// them, or nothing when a statement there is not understood.
fn initial_state(
    ir: &FunctionIr,
    candidate: &FunctionIr,
    layout: Variadic,
    sp: RegisterIndex,
    init_blocks: usize,
) -> Option<State> {
    let mut initial = State::new(candidate);
    let dummy = List {
        floating: false,
        pair: false,
        layout,
        base: 0,
        sp,
        named: named_registers(ir) as i64,
        named_floats: named_floats(ir) as i64,
    };
    for block in candidate.code.blocks.iter().take(init_blocks) {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Assign { dest, value, .. } => {
                    let value = initial
                        .eval(value, &dummy)
                        .unwrap_or(Expr::reg(UNKNOWN, 64));
                    let value = match dest.width {
                        32 => dummy.cut_to_word(value),
                        64 => value,
                        _ => return None,
                    };
                    let value = initial.kept(value);
                    initial.regs.insert(dest.index, value);
                }
                StmtKind::Store {
                    addr, value, width, ..
                } => {
                    let addr = initial.eval(addr, &dummy)?;
                    let offset = slot(&addr, sp)?;
                    let value = initial
                        .eval(value, &dummy)
                        .unwrap_or(Expr::reg(UNKNOWN, 64));
                    let value = initial.kept(value);
                    initial.store(offset, *width, value)?;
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
fn save_areas(ir: &FunctionIr, saves: Option<&RegisterSaves>, list: &List) -> Option<Vec<Expr>> {
    if list.layout.saves.is_none() {
        return Some(Vec::new());
    }
    let saves = saves?;
    let convention = ir.declaration.convention;
    let past = |all: &[RegisterIndex], named: i64| all.get(named as usize..).map(<[_]>::to_vec);
    let floats = past(convention.float_arguments(), list.named_floats);
    if Some(&saves.unnamed) != past(convention.arguments(), list.named).as_ref()
        || saves.floats && Some(&saves.unnamed_floats) != floats.as_ref()
    {
        return None;
    }
    let saved = |register| {
        saves.stores.iter().find_map(|(block, position)| {
            match &ir.code.blocks[*block].stmts[*position].kind {
                StmtKind::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    ..
                } if *index == register => slot(addr, list.sp),
                _ => None,
            }
        })
    };
    // Where the first floating-point argument register would be.
    let floats = || saved(*saves.unnamed_floats.first()?)?.checked_sub(16 * list.named_floats);
    let area = |offset: i64| address(list.sp, offset);
    match list.layout.list {
        // The list starts at the save of the first unnamed register.
        ListLayout::Pointer { .. } => Some(Vec::new()),
        // No named argument is a float, and the save area starts with r3.
        ListLayout::PowerPc => Some(vec![area(saved(ir.declaration.convention.arguments()[0])?)]),
        ListLayout::SysV => {
            let gp = saved(*saves.unnamed.first()?)?.checked_sub(list.named * 8)?;
            if !saves.floats {
                return Some(vec![area(gp)]);
            }
            let fp = floats()?;
            (gp.checked_add(48) == Some(fp)).then(|| vec![area(gp)])
        }
        ListLayout::Aapcs64 => {
            let gp = saved(*saves.unnamed.first()?)?;
            if !saves.floats {
                return Some(vec![area(gp.checked_add((8 - list.named) * 8)?), area(gp)]);
            }
            let fp = floats()?;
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
    if list.layout.saves.is_none() {
        return Some(Vec::new());
    }
    let saves = crate::passes::register_saves::register_saves(ir)?;
    let areas = save_areas(ir, Some(&saves), list)?;
    if saves.stores.iter().any(|(block, position)| {
        let StmtKind::Store {
            addr, value, width, ..
        } = &ir.code.blocks[*block].stmts[*position].kind
        else {
            return true;
        };
        let Some(offset) = slot(addr, list.sp) else {
            return true;
        };
        initial.read(offset, *width) != State::default().eval(value, list)
    }) {
        return None;
    }
    let descriptor = list.layout.list.descriptor();
    let count = |floating| List { floating, ..*list }.first();
    let counts = match list.layout.list {
        ListLayout::Aapcs64 if !saves.floats => [count(false), 0],
        ListLayout::Pointer { .. } => return Some(areas),
        _ => [count(false), count(true)],
    };
    let unread = unread_without_floats(&list.layout, Some(&saves));
    let counted = descriptor.offsets.iter().zip(counts).all(|(field, count)| {
        field.is_some_and(|field| {
            Some(field) == unread
                || initial.read(list.base + field, descriptor.counter) == Some(list.counter(count))
        })
    });
    let pointed = areas.iter().zip(descriptor.tops).all(|(area, field)| {
        Some(field) == unread
            || initial.read(list.base + field, descriptor.pointer).as_ref() == Some(area)
    });
    (counted && pointed).then_some(areas)
}

fn mentions_list(expr: &Expr, list: &List) -> bool {
    if let Some(offset) = slot(expr, list.sp)
        && offset >= list.base
        && offset < list.base + list.layout.list.descriptor().size
    {
        return true;
    }
    vlk_ir::ir::visit::children(expr)
        .into_iter()
        .any(|expr| mentions_list(expr, list))
}

/// What registers hold on entry to each pass of a loop that walks the list.
#[derive(Clone)]
struct Seed {
    /// Registers with their values in terms of the list pointer and the
    /// registers of `symbols`.
    values: Vec<(RegisterIndex, Expr)>,
    symbols: FxHashSet<RegisterIndex>,
    bits: u32,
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
            Expr::bin(BinOp::Mul, atom, Expr::number(coefficient))
        };
        sum = Some(match sum {
            None => term,
            Some(sum) => Expr::bin(BinOp::Add, sum, term),
        });
    }
    match (sum, form.constant) {
        (None, (constant, origin)) => Expr::literal(constant, origin),
        (Some(sum), (0, _)) => sum,
        (Some(sum), (constant, origin)) => {
            Expr::bin(BinOp::Add, sum, Expr::literal(constant, origin))
        }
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
    let (_, word) = list.layout.joined_saves()?;
    let bits = u32::from(word) * 8;
    let field = list.stack();
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let (body, latches, entries) = loop_blocks(&cfg, header);
    let ([latch], [entry]) = (latches.as_slice(), entries.as_slice()) else {
        return None;
    };
    let dominates = |a: usize, b: usize| cfg.dominators().dominates(a, b);
    let touches_field = |stmt: &Stmt| match vlk_ir::ir::memory::may_write(stmt) {
        vlk_ir::ir::memory::MayWrite::Bytes(addr, width) => {
            slot(addr, list.sp).is_none_or(|offset| {
                offset < field + i64::from(word) && offset + i64::from(width) > field
            })
        }
        vlk_ir::ir::memory::MayWrite::Anything => true,
        vlk_ir::ir::memory::MayWrite::Nothing => false,
    };
    let stores: Vec<(usize, usize)> = body
        .iter()
        .flat_map(|block| {
            ir.code.blocks[*block]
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
    } = &ir.code.blocks[*store_block].stmts[*store_at].kind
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
    let writes = |register: RegisterIndex, inside: bool| -> Vec<(usize, usize)> {
        let mut found = Vec::new();
        for (block, contents) in ir.code.blocks.iter().enumerate() {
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
    let mut previous = stored.constant.0;
    for (atom, coefficient) in &stored.terms {
        let Expr::Reg { index, .. } = atom else {
            return None;
        };
        match writes(*index, true).as_slice() {
            [] => {}
            [(block, position)] => {
                let StmtKind::Assign { dest, value, .. } =
                    &ir.code.blocks[*block].stmts[*position].kind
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
                previous = previous.wrapping_sub(coefficient.wrapping_mul(step.constant.0));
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
        constant: (previous, Origin::Number),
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
        let StmtKind::Assign { dest, value, .. } = &ir.code.blocks[*block].stmts[*position].kind
        else {
            return None;
        };
        if *block != *entry
            || u32::from(dest.width) < bits
            || ir.code.blocks[*block].stmts[position + 1..]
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
            solved = Some(*index);
        } else {
            return None;
        }
        for (atom, part) in set.terms {
            entered.terms.push((atom, part.wrapping_mul(*coefficient)));
        }
        entered.constant.0 = entered
            .constant
            .0
            .wrapping_add(set.constant.0.wrapping_mul(*coefficient));
    }
    let read_once: u64 = entered
        .terms
        .iter()
        .map(|(_, part)| *part)
        .fold(0, u64::wrapping_add);
    let mask = vlk_ir::ir::semantics::mask(bits);
    if read_once & mask != 1 || entered.constant.0 & mask != 0 {
        return None;
    }
    let register = solved?;
    // The register is the list pointer less the rest of the sum.
    let mut value = Expr::reg(STACK, 64);
    for (atom, coefficient) in &stored.terms {
        if matches!(atom, Expr::Reg { index, .. } if *index == register) {
            continue;
        }
        value = Expr::bin(
            BinOp::Sub,
            value,
            Expr::bin(BinOp::Mul, atom.clone(), Expr::number(*coefficient)),
        );
    }
    value = Expr::bin(BinOp::Sub, value, Expr::number(previous));
    Some(Seed {
        values: vec![(register, canonical(&value, bits))],
        symbols,
        bits,
    })
}

/// The blocks of the loop headed by `header`, the blocks of it that branch
/// back to the header, and the blocks outside it that enter it.
fn loop_blocks(
    cfg: &vlk_ir::ir::cfg::Cfg,
    header: usize,
) -> (FxHashSet<usize>, Vec<usize>, Vec<usize>) {
    let (successors, predecessors) = (&cfg.successors, &cfg.predecessors);
    let reach = |edges: &vlk_ir::ir::cfg::Lists<usize>| {
        let mut seen = FxHashSet::default();
        let mut pending = edges[header].to_vec();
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
type Known = FxHashMap<(RegisterIndex, bool), Held>;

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
    fn read(self, sp: RegisterIndex) -> Expr {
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
        let moved = Expr::bin(BinOp::Add, load, Expr::number(past as u64));
        if self.bits() == 64 {
            moved
        } else {
            Expr::bin(BinOp::And, moved, Expr::number(self.mask()))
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
        Expr::Bin { op, lhs, rhs, .. } => {
            let Expr::Const(constant, _) = **rhs else {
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
    let set = |known: &mut Known, register: RegisterIndex, held: Held, exact: bool| {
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
        stmt => {
            if moves_list(stmt, list) {
                known.clear();
            }
            vlk_ir::ir::visit::for_each_write(stmt, |index| {
                known.retain(|(register, _), _| *register != index);
            });
        }
    }
}

/// Whether `stmt` starts `list` or takes from it, or is a call that may.
fn moves_list(stmt: &Stmt, list: &List) -> bool {
    let access = vlk_ir::ir::va_list::is_list_access(stmt);
    if !access && !matches!(&stmt.kind, StmtKind::Call(_)) {
        return false;
    }
    stmt.operands()
        .into_iter()
        .take(if access { 1 } else { usize::MAX })
        .any(|expr| takes_address(expr, list))
}

/// Whether a store whose address does not say so may reach the list.
fn list_reached(ir: &FunctionIr, list: &List) -> bool {
    ir.code
        .blocks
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
            stmt if vlk_ir::ir::va_list::is_list_access(stmt) => false,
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
        &ir.code.blocks,
        &vlk_ir::ir::cfg::Cfg::of(ir),
        [(0, Known::default())],
    );
    let Some(used) = register_demand(ir) else {
        return;
    };
    let needed = |register: RegisterIndex| used.get(&register).copied().unwrap_or(0);
    let mut leaving = Vec::new();
    for (block, known) in ir.code.blocks.iter_mut().zip(&entry) {
        let mut known = known.clone().unwrap_or_default();
        for stmt in &mut block.stmts {
            let original = stmt.clone();
            for (operand, kept) in stmt
                .operands_mut()
                .into_iter()
                .zip(crate::ssa::statement_demand(&original, needed))
            {
                replace_held(operand, kept, list, &known);
            }
            step_held(&original, list, addressed, &mut known);
        }
        leaving.push(known);
    }
    // Where only some of the ways into a block leave a register holding a
    // field, those ways set it from the list last.
    let live = vlk_ir::ir::cfg::Liveness::of(ir);
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let successors = &cfg.successors;
    for (index, known) in leaving.into_iter().enumerate() {
        let mut lost: Vec<(RegisterIndex, Held)> = known
            .iter()
            .filter(|((register, exact), held)| {
                (*exact || needed(*register) & !held.mask() == 0)
                    && successors[index].iter().any(|next| {
                        live.enters(*next, *register)
                            && entry[*next]
                                .as_ref()
                                .is_none_or(|entry| !entry.contains_key(&(*register, false)))
                    })
            })
            .map(|((register, _), held)| (*register, *held))
            // Unless the block already reads it so.
            .filter(|(register, now)| {
                let last = ir.code.blocks[index]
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
        let stmts = &mut ir.code.blocks[index].stmts;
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

/// The bits of each register that something reads of a value it holds.
fn register_demand(ir: &FunctionIr) -> Option<FxHashMap<RegisterIndex, u64>> {
    let ssa = crate::ssa::build(ir)?;
    let mut used: FxHashMap<RegisterIndex, u64> = FxHashMap::default();
    for (value, bits) in crate::ssa::demanded_bits(&ssa, &[], &Default::default()).iter() {
        *used.entry(ssa.register_of(value)).or_default() |= bits;
    }
    Some(used)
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
    let below = crate::ssa::operand_demand(&original, kept);
    for (child, kept) in vlk_ir::ir::visit::children_mut(expr).into_iter().zip(below) {
        replace_held(child, kept, list, known);
    }
}

/// Whether `expr` uses an address in the list for more than a load from it.
fn takes_address(expr: &Expr, list: &List) -> bool {
    if let Expr::Load { addr, .. } = expr
        && slot(addr, list.sp).is_some()
    {
        return false;
    }
    match slot(expr, list.sp) {
        Some(offset) => list.holds(offset),
        None => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|expr| takes_address(expr, list)),
    }
}

/// Reads as signed each narrow argument whose uses, all of them, need no
/// bit above its width: the extension is then unobservable, and the signed
/// type is the one an argument promoted to `int` most likely has.
fn sign_unextended_arguments(ir: &mut FunctionIr) {
    fn narrow_reads(ir: &mut FunctionIr) -> impl Iterator<Item = (&mut Arg, RegisterIndex)> {
        ir.code
            .blocks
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
        .declaration
        .ret_type
        .integer()
        .map(|(bits, _)| vlk_ir::ir::semantics::mask(bits))
        .into_iter()
        .collect();
    let demand = crate::ssa::demanded_bits(&ssa, &returns, &Default::default());
    let low: Vec<bool> = narrow_reads(&mut ssa.ir)
        .map(|(arg, output)| {
            let width = u32::from(arg.width) * 8;
            demand.get(output).copied().unwrap_or(0) & !vlk_ir::ir::semantics::mask(width) == 0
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

fn word(addr: Expr) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width: 4,
        signed: false,
    }
}

/// The address four bytes past `addr`, in the two forms a 32-bit machine
/// computes it.
fn next_word(addr: &Expr) -> [Expr; 2] {
    let next = Expr::bin(BinOp::Add, addr.clone(), Expr::number(4));
    [
        Expr::bin(BinOp::And, next.clone(), Expr::number(0xffff_ffff)),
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
fn join_word_pairs(ir: &mut FunctionIr, sp: RegisterIndex, used: &mut FxHashSet<RegisterIndex>) {
    for block in 0..ir.code.blocks.len() {
        let mut position = 0;
        while position < ir.code.blocks[block].stmts.len() {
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
    sp: RegisterIndex,
    block: usize,
    position: usize,
    used: &mut FxHashSet<RegisterIndex>,
) {
    let stmts = &ir.code.blocks[block].stmts;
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
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _)) => lhs.as_ref(),
            low => low,
        };
        if let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } = low
            && matches!(rhs.as_ref(), Expr::Const(4, _))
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
            let high_word = Expr::bin(BinOp::Shr, value.clone(), Expr::number(32));
            let low_word = Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff));
            let stmts = &mut ir.code.blocks[block].stmts;
            for stmt in &mut stmts[position..=last] {
                for operand in stmt.operands_mut() {
                    replace_expr(operand, &word(high.clone()), &high_word);
                    replace_expr(operand, &word(low.clone()), &low_word);
                }
            }
            let at = stmts[position].at;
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
                            Expr::bin(BinOp::Shl, word(high), Expr::number(32)),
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
fn take_argument(expr: &mut Expr, register: RegisterIndex) {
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
fn reads_double(ir: &FunctionIr, stmt: &Stmt, register: RegisterIndex) -> bool {
    fn operand(expr: &Expr, register: RegisterIndex) -> bool {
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
    fn argument(expr: &Expr, register: RegisterIndex) -> bool {
        matches!(expr, Expr::Load { addr, width: 8, .. }
            if matches!(addr.as_ref(), Expr::Reg { index, .. } if *index == register))
    }
    if let StmtKind::Assign { dest, value, .. } = &stmt.kind
        && argument(value, register)
    {
        return crate::types::variables::types(ir)
            .get(&dest.index)
            .is_some_and(|ty| ty.is_sse_float());
    }
    stmt.operands()
        .into_iter()
        .any(|expr| operand(expr, register))
}

fn reads_slots(expr: &Expr, sp: RegisterIndex, writes: &[(i64, u8)]) -> bool {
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
fn normalize_addresses(ir: &mut FunctionIr, sp: RegisterIndex) {
    let narrow = vlk_arch::arch::pointer_bytes(ir.isa) == 4;
    let alignment = ir.declaration.convention.entry_alignment();
    for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
        for expr in stmt.operands_mut() {
            normalize_frame(expr, sp, (alignment, narrow));
        }
    }
}

fn normalize_frame(
    expr: &mut Expr,
    sp: RegisterIndex,
    entry: (Option<vlk_types::types::EntryAlignment>, bool),
) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        normalize_frame(child, sp, entry);
    }
    let (alignment, narrow) = entry;
    if let Expr::Bin { op, lhs, rhs, .. } = expr
        && let Expr::Const(constant, _) = rhs.as_ref()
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

fn references_ranges(expr: &Expr, sp: RegisterIndex, ranges: &[(i64, u8)]) -> bool {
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
fn drop_unused_addresses(ir: &mut FunctionIr, sp: RegisterIndex, addressed: &[(i64, u8)]) {
    // Registers set once to such an address, as unoptimized code keeps one
    // on its way to a slot.
    let mut assignments: rustc_hash::FxHashMap<RegisterIndex, Vec<&Expr>> = Default::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            assignments.entry(dest.index).or_default().push(value);
        } else {
            vlk_ir::ir::visit::for_each_write(stmt, |index| {
                assignments.entry(index).or_default().clear();
            });
        }
    }
    let carriers: Vec<(RegisterIndex, Expr)> = assignments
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
    for block in &mut omitted.code.blocks {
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
    let read = |ir: &FunctionIr, register: RegisterIndex| {
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&register))
    };
    let unread: FxHashSet<RegisterIndex> = carriers
        .iter()
        .map(|(register, _)| *register)
        .filter(|register| !read(&omitted, *register))
        .collect();
    for block in &mut omitted.code.blocks {
        block.stmts.retain(
            |stmt| !matches!(&stmt.kind, StmtKind::Assign { dest, .. } if unread.contains(&dest.index)),
        );
    }
    if slots.is_empty() || crate::passes::memory::frame_address_escapes(&omitted, sp) {
        return;
    }
    let ranges: Vec<_> = slots.iter().copied().collect();
    if omitted
        .code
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
