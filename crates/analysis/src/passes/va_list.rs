//! Recovers `va_start` and each `va_arg` of a variadic function from the
//! code its compiler made of them, as [`vlk_ir::ir::va_list`] defines them.

use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

use vlk_base::target::{Format, Isa};
use vlk_ir::ir::va_list::{Arg, Descriptor, Start};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, MachineInstruction, RegRef, Stmt};
use vlk_types::types::Convention;

const TOP: u16 = u16::MAX;
const STACK: u16 = u16::MAX - 1;
/// A value the entry blocks compute from memory outside the frame.
const UNKNOWN: u16 = u16::MAX - 2;
/// The argument an access reads.
const ARGUMENT: u16 = u16::MAX - 3;

/// What the program says of a function beyond its code.
pub struct Facts {
    pub format: Option<Format>,
    /// Whether its declaration takes arguments past its parameters.
    pub declared_variadic: bool,
}

#[derive(Clone, Copy)]
pub enum Layout {
    SysV,
    Aapcs64,
    Apple,
    PowerPc,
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
            Self::Apple => vlk_ir::ir::va_list::Layout::Pointer { word: 8 },
            Self::Pointer { word, .. } => vlk_ir::ir::va_list::Layout::Pointer { word },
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
            Self::Aapcs64 | Self::Apple => 0,
            Self::Pointer { area, word } => area + i64::from(word) * named,
        }
    }

    fn has_register_area(self) -> bool {
        matches!(self, Self::SysV | Self::Aapcs64 | Self::PowerPc)
    }
}

struct List {
    floating: bool,
    layout: Layout,
    base: i64,
    sp: u16,
    named: i64,
}

impl List {
    fn offset(&self) -> Option<i64> {
        let Some(offset) = self.layout.descriptor().offsets[usize::from(self.floating)] else {
            return None;
        };
        self.base.checked_add(offset)
    }

    fn gp_offset(&self) -> i64 {
        self.base + self.layout.descriptor().offsets[0].unwrap_or(0)
    }

    fn step(&self) -> i64 {
        self.layout.descriptor().steps[usize::from(self.floating)]
    }

    fn counter(&self, offset: i64) -> Expr {
        let bits = u32::from(self.layout.descriptor().counter) * 8;
        Expr::Const(offset as u64 & vlk_ir::ir::semantics::mask(bits))
    }

    /// The address of the argument at register count `offset`.
    fn saved(&self, offset: i64) -> Expr {
        let (bias, scale) = self.layout.descriptor().slots[usize::from(self.floating)];
        address(TOP, bias + offset * scale)
    }

    /// The address of the next argument in the overflow area, and the
    /// overflow pointer past it.
    fn overflow(&self) -> (Expr, Expr) {
        let descriptor = self.layout.descriptor();
        let (size, alignment) = descriptor.stack_slots[usize::from(self.floating)];
        let argument = match alignment {
            Some(alignment) => Expr::bin(
                BinOp::And,
                add(Expr::reg(STACK, 64), Expr::Const(alignment as u64 - 1)),
                Expr::Const(
                    !(alignment as u64 - 1)
                        & vlk_ir::ir::semantics::mask(u32::from(descriptor.pointer) * 8),
                ),
            ),
            None => Expr::reg(STACK, 64),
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
        if self.floating {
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
        let size = self.layout.descriptor().stack_slots[usize::from(self.floating)].0;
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
            Layout::Apple | Layout::Pointer { .. } => vec![0],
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
        let Stmt::Assign { dest, value, .. } = stmt else {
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

    /// Follows the rest of the block the access stops in, which must go
    /// back to the loop's header with each mirrored register holding its
    /// field again.
    fn next_pass(
        &mut self,
        ir: &FunctionIr,
        list: &List,
        seed: &Seed,
        stop: (usize, usize),
        positions: &mut FxHashSet<(usize, usize)>,
        kept: &mut FxHashSet<(usize, usize)>,
    ) -> Option<()> {
        let (block, stop) = stop;
        let mut opaque = FxHashSet::default();
        for (position, stmt) in ir.blocks[block].stmts.iter().enumerate().skip(stop + 1) {
            match stmt {
                Stmt::Br { .. } | Stmt::Brif { .. } => {}
                Stmt::Assign { dest, value, .. }
                    if matches!(dest.width, 32 | 64)
                        && self.regs.contains_key(&dest.index)
                        && !vlk_ir::ir::visit::reads_memory(value) =>
                {
                    if vlk_ir::ir::visit::statement_reads(stmt)
                        .iter()
                        .any(|index| opaque.contains(index))
                    {
                        return None;
                    }
                    let value = self.eval(value, list, None)?;
                    let value = if dest.width == 32 {
                        list.low_word(value)
                    } else {
                        value
                    };
                    self.regs.insert(dest.index, value);
                    self.registers.insert(dest.index);
                    positions.insert((block, position));
                }
                _ if self.independent(stmt, list, &opaque) => {
                    vlk_ir::ir::visit::for_each_write(stmt, |index| {
                        opaque.insert(index);
                    });
                    kept.insert((block, position));
                }
                _ => return None,
            }
        }
        if !vlk_ir::ir::cfg::all_successors(ir)[block].contains(&seed.header) {
            return None;
        }
        for (register, load) in &seed.mirrors {
            let Expr::Load { width, .. } = load else {
                return None;
            };
            let mask = vlk_ir::ir::semantics::mask(u32::from(*width) * 8);
            let held = self.regs.get(register)?.clone();
            let again = self.eval(load, list, None)?;
            let same = match (&held, &again) {
                (Expr::Const(held), Expr::Const(again)) => held & mask == again & mask,
                _ => held == again,
            };
            if !same {
                return None;
            }
        }
        Some(())
    }

    fn eval(&mut self, expr: &Expr, list: &List, expected: Option<&Expr>) -> Option<Expr> {
        match expr {
            Expr::Const(_) => Some(expr.clone()),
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
pub fn recover(ir: &mut FunctionIr, facts: &Facts) {
    super::checked("passes::va_list::recover", ir, |ir| {
        recover_unchecked(ir, facts);
    });
}

fn recover_unchecked(ir: &mut FunctionIr, facts: &Facts) -> Option<()> {
    if !recoverable_shape(ir, facts) {
        return None;
    }
    let layout = match (ir.isa, ir.convention, facts.format) {
        (Isa::X86_64, Convention::SysV, Some(Format::Elf | Format::MachO | Format::Raw))
            if !ir.big_endian =>
        {
            Layout::SysV
        }
        (Isa::AArch64, Convention::Aapcs64, Some(Format::Elf | Format::Raw)) if !ir.big_endian => {
            Layout::Aapcs64
        }
        (Isa::AArch64, Convention::Aapcs64, Some(Format::MachO)) if !ir.big_endian => Layout::Apple,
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
            || !matches!(param.ty.integer(), Some((32 | 64, _)))
    }) {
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
    propagate_frame_addresses(ir, &mut candidate, layout, sp);
    let saves = crate::analysis::variadic::register_saves(&candidate);
    if !matches!(layout, Layout::Apple) && saves.is_none() {
        return None;
    }
    let init_blocks = if saves.as_ref().is_some_and(|saves| saves.guard) {
        3
    } else {
        1
    };
    let predecessors = vlk_ir::ir::cfg::predecessor_counts(&candidate);
    if predecessors
        .get(&candidate.blocks[0].start)
        .copied()
        .unwrap_or(0)
        != 0
    {
        return None;
    }
    if init_blocks == 3
        && ({
            let successors = vlk_ir::ir::cfg::all_successors(&candidate);
            let mut edges = successors[0].clone();
            edges.sort_unstable();
            edges != vec![1, 2] || successors[1] != vec![2]
        } || predecessors.get(&candidate.blocks[1].start) != Some(&1)
            || predecessors.get(&candidate.blocks[2].start) != Some(&2))
    {
        return None;
    }
    let initial = initial_state(ir, &candidate, layout, sp, init_blocks)?;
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
        for floating in [false, true] {
            let list = List {
                floating,
                layout,
                base,
                sp,
                named: ir.params.len() as i64,
            };
            let Some(areas) = initial_areas(&candidate, &initial, &list) else {
                continue;
            };
            let Some(start) = start(&candidate, &list, saves.as_ref(), areas) else {
                continue;
            };
            let mut rewritten = candidate.clone();
            let mut fresh = used.clone();
            let mut count = 0;
            loop {
                let mut found = false;
                for start in init_blocks..rewritten.blocks.len() {
                    if recover_access(&mut rewritten, &list, start, &mut fresh) {
                        count += 1;
                        found = true;
                        break;
                    }
                }
                if !found {
                    break;
                }
            }
            if count == 0 || !place_start(&mut rewritten, &list, saves.as_ref(), init_blocks, start)
            {
                continue;
            }
            super::dce::dce_flow(&mut rewritten);
            let saved_ranges: Vec<_> = saves
                .as_ref()
                .into_iter()
                .flat_map(|saves| &saves.stores)
                .filter_map(
                    |(block, position)| match &candidate.blocks[*block].stmts[*position] {
                        Stmt::Store { addr, width, .. } => {
                            slot(addr, sp).map(|offset| (offset, *width))
                        }
                        _ => None,
                    },
                )
                .collect();
            drop_unused_addresses(&mut rewritten, sp, &saved_ranges);
            // Nothing but the list's own statements may still observe the
            // saved registers, the list or its address.
            if rewritten
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| !vlk_ir::ir::va_list::is_list_access(stmt))
                .any(|stmt| {
                    stmt.operands().into_iter().any(|expr| {
                        references_ranges(expr, sp, &saved_ranges) || mentions_list(expr, &list)
                    })
                })
            {
                continue;
            }
            *ir = rewritten;
            return Some(());
        }
    }
    None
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
            let Stmt::Store {
                addr, value, width, ..
            } = &ir.blocks[*block].stmts[*position]
            else {
                return None;
            };
            stores.push((slot(addr, list.sp)?, *width, value.clone()));
        }
        if saves.guard {
            let Some(Stmt::Brif {
                lhs: Expr::Bin { lhs, .. },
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
    let start = Stmt::Machine {
        at: None,
        instruction: MachineInstruction::VaStart(Start {
            layout: list.layout.ir(),
            named: u8::try_from(list.named).ok()?,
            named_floats: 0,
            first: u8::try_from(first).ok()?,
            floats: u8::try_from(floats).ok()?,
            guarded: guard.is_some(),
        }),
        inputs,
        outputs: Vec::new(),
    };
    // Its saves, without the stores that set up the list, are the
    // function's own.
    let expanded = vlk_ir::ir::va_list::expansion(&start, ir.big_endian)?;
    let fields = list.layout.descriptor().fields.len();
    let made = &expanded[..expanded.len().checked_sub(fields)?];
    if made.len() != stores.len()
        || !made.iter().all(|stmt| {
            let Stmt::Store {
                addr, value, width, ..
            } = stmt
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
fn place_start(
    ir: &mut FunctionIr,
    list: &List,
    saves: Option<&crate::analysis::variadic::RegisterSaves>,
    init_blocks: usize,
    start: Stmt,
) -> bool {
    let descriptor = list.layout.descriptor();
    let sets_up = |stmt: &Stmt| {
        matches!(stmt, Stmt::Store { addr, width, .. }
            if slot(addr, list.sp).is_some_and(|offset| list.fields().iter().any(|(field, size)|
                offset >= *field && offset.checked_add(i64::from(*width)).is_some_and(|end| end <= field + i64::from(*size))
            ) || descriptor.counters.is_some_and(|(at, size)| *width == size && offset == list.base + at)))
    };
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
    let Stmt::Machine { inputs, .. } = &start else {
        return false;
    };
    let mut saved = FxHashSet::default();
    for input in inputs {
        vlk_ir::ir::visit::collect_reads(input, &mut saved);
    }
    let written: Vec<(i64, u8)> = vlk_ir::ir::va_list::expansion(&start, ir.big_endian)
        .into_iter()
        .flatten()
        .filter_map(|stmt| match stmt {
            Stmt::Store { addr, width, .. } => slot(&addr, list.sp).map(|offset| (offset, width)),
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
                    .any(|expr| reads_slots(expr, list.sp, &written.iter().copied().collect()))
                || matches!(stmt, Stmt::Store { addr, width, .. }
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

/// Whether the function has a shape recovery handles: only plain
/// statements, integer parameters, a scalar result, and branches that stay
/// inside it.
fn recoverable_shape(ir: &FunctionIr, facts: &Facts) -> bool {
    if (!ir.variadic && !facts.declared_variadic)
        || !ir.stack_params.is_empty()
        || !ir.landing_pads.is_empty()
        || (ir.ret_type.integer().is_none() && !ir.ret_type.is_sse_float())
        || ir.params.is_empty()
        || ir.blocks.is_empty()
        || ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
            !matches!(
                stmt,
                Stmt::Assign { .. }
                    | Stmt::Store { .. }
                    | Stmt::Br {
                        target: Some(_),
                        ..
                    }
                    | Stmt::Brif { .. }
                    | Stmt::Ret { .. }
            )
        })
    {
        return false;
    }
    if ir.declared_signature.as_ref().is_some_and(|signature| {
        (signature.ret.integer().is_none() && !signature.ret.is_sse_float())
            || signature
                .params
                .iter()
                .any(|(_, ty)| !matches!(ty.integer(), Some((32 | 64, _))))
    }) {
        return false;
    }
    for (index, block) in ir.blocks.iter().enumerate() {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Br {
                    target: Some(target),
                    ..
                }
                | Stmt::Brif { target, .. }
                    if !ir.blocks.iter().any(|block| block.start == *target) =>
                {
                    return false;
                }
                Stmt::Ret {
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
                    Stmt::Ret { .. }
                        | Stmt::Br {
                            target: Some(_),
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
fn propagate_frame_addresses(ir: &FunctionIr, candidate: &mut FunctionIr, layout: Layout, sp: u16) {
    // Propagate frame addresses only when their definition is unique.
    let mut aliases = Vec::new();
    let entry_blocks = if matches!(layout, Layout::SysV) { 3 } else { 1 };
    let entry_contents = ir.blocks.iter().enumerate().take(entry_blocks);
    for (block, contents) in entry_contents {
        if block == 1 && matches!(layout, Layout::SysV) {
            continue;
        }
        for (position, stmt) in contents.stmts.iter().enumerate() {
            if let Stmt::Assign { dest, value, .. } = stmt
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
        for expr in stmt.operands_mut() {
            normalize_frame(expr, sp);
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
        layout,
        base: 0,
        sp,
        named: ir.params.len() as i64,
    };
    for block in candidate.blocks.iter().take(init_blocks) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Assign { dest, value, .. } => {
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
                Stmt::Store {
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
                Stmt::Brif { .. } | Stmt::Br { .. } => {}
                _ => return None,
            }
        }
    }
    Some(initial)
}

/// The save areas the list the entry blocks set up points to, as
/// `va_start` takes them, when that list is the one `va_start` makes.
fn initial_areas(ir: &FunctionIr, initial: &State, list: &List) -> Option<Vec<Expr>> {
    if matches!(list.layout, Layout::Apple) {
        return Some(Vec::new());
    }
    let saves = crate::analysis::variadic::register_saves(ir)?;
    let saved = |register| {
        saves.stores.iter().find_map(|(block, position)| {
            match &ir.blocks[*block].stmts[*position] {
                Stmt::Store {
                    addr,
                    value: Expr::Reg { index, .. },
                    ..
                } if *index == register => slot(addr, list.sp),
                _ => None,
            }
        })
    };
    if saves.unnamed != ir.convention.arguments()[ir.params.len()..] {
        return None;
    }
    if saves.stores.iter().any(|(block, position)| {
        let Stmt::Store {
            addr, value, width, ..
        } = &ir.blocks[*block].stmts[*position]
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
    match list.layout {
        // The list starts at the save of the first unnamed register.
        Layout::Pointer { .. } => return Some(Vec::new()),
        // No named argument is a float, and the save area starts with r3.
        Layout::PowerPc => {
            let area = saved(ir.convention.arguments()[0])?;
            return (initial.read(list.gp_offset(), 1) == Some(list.counter(list.named))
                && initial.read(list.base + 1, 1) == Some(Expr::Const(0))
                && initial.read(list.base + 8, 4) == Some(address(list.sp, area)))
            .then(|| vec![address(list.sp, area)]);
        }
        Layout::SysV | Layout::Aapcs64 | Layout::Apple => {}
    }
    let gp = saved(*saves.unnamed.first()?)?;
    let fp = saved(ir.convention.float_arguments()[0])?;
    let (offset, float_offset, gp_top, fp_top) = match list.layout {
        Layout::SysV => (list.named * 8, 48, gp.checked_sub(list.named * 8), Some(fp)),
        Layout::Aapcs64 => (
            (list.named - 8) * 8,
            -128,
            gp.checked_add((8 - list.named) * 8),
            fp.checked_add(128),
        ),
        Layout::Apple | Layout::PowerPc | Layout::Pointer { .. } => return None,
    };
    let (gp_top, fp_top) = (gp_top?, fp_top?);
    if matches!(list.layout, Layout::SysV) && gp_top.checked_add(48) != Some(fp_top) {
        return None;
    }
    let descriptor = list.layout.descriptor();
    let [gp_field, fp_field] = descriptor.tops;
    let fp_offset_field = descriptor.offsets[1]?;
    let areas = match list.layout {
        Layout::Aapcs64 => vec![address(list.sp, gp_top), address(list.sp, fp_top)],
        _ => vec![address(list.sp, gp_top)],
    };
    (initial.read(list.gp_offset(), 4) == Some(Expr::Const(offset as u32 as u64))
        && initial.read(list.base + fp_offset_field, 4)
            == Some(Expr::Const(float_offset as u32 as u64))
        && initial.read(list.base + gp_field, 8) == Some(address(list.sp, gp_top))
        && (!matches!(list.layout, Layout::Aapcs64)
            || initial.read(list.base + fp_field, 8) == Some(address(list.sp, fp_top))))
    .then_some(areas)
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
    let in_register =
        list.layout.has_register_area() && offset < descriptor.limits[usize::from(list.floating)];
    if list.layout.has_register_area() {
        state
            .memory
            .insert((top_field, descriptor.pointer), Expr::reg(TOP, 64));
    }
    for (register, load) in seed.iter().flat_map(|seed| &seed.mirrors) {
        let value = state.eval(load, list, None)?;
        if vlk_ir::ir::visit::reads_memory(&value) {
            return None;
        }
        state.regs.insert(*register, value);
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
                let expected_offset = if in_register {
                    offset + list.step()
                } else {
                    offset
                };
                if let Some(field) = list.offset()
                    && state.read(field, descriptor.counter) != Some(list.counter(expected_offset))
                {
                    return None;
                }
                let stack = if in_register {
                    Expr::reg(STACK, 64)
                } else {
                    past_overflow
                };
                if state.read(list.stack(), descriptor.pointer) != Some(stack) {
                    return None;
                }
                if let Some(seed) = seed.filter(|seed| !seed.mirrors.is_empty()) {
                    state.next_pass(
                        ir,
                        list,
                        seed,
                        (block, position),
                        &mut positions,
                        &mut kept,
                    )?;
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
            match replacement {
                Stmt::Assign { dest, value, .. } if matches!(dest.width, 32 | 64) => {
                    let value = if dest.width == 32 {
                        list.low_word(value)
                    } else {
                        value
                    };
                    state.regs.insert(dest.index, value);
                    state.registers.insert(dest.index);
                }
                Stmt::Store {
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
                Stmt::Br {
                    target: Some(target),
                    ..
                } => {
                    next = ir.blocks.iter().position(|block| block.start == target);
                    break;
                }
                Stmt::Brif {
                    cond,
                    lhs: Expr::Const(lhs),
                    rhs: Expr::Const(rhs),
                    target,
                    ..
                } => {
                    let bits = match stmt {
                        Stmt::Brif { lhs, rhs, .. } => {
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
                Stmt::Br {
                    target: Some(target),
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
    fn used_outside(&self, ir: &FunctionIr, list: &List) -> bool {
        // Every deleted definition must be used entirely inside the expansion.
        let temporaries: Vec<_> = self
            .writes
            .iter()
            .filter(|(offset, _)| !list.fields().iter().any(|(field, _)| field == offset))
            .copied()
            .collect();
        for (b, block) in ir.blocks.iter().enumerate() {
            for (p, stmt) in block.stmts.iter().enumerate() {
                if self.positions.contains(&(b, p)) || self.dropped.contains(&(b, p)) {
                    continue;
                }
                let stmt = if (b, p) == self.stop {
                    &self.replacement
                } else {
                    stmt
                };
                if vlk_ir::ir::visit::statement_reads(stmt)
                    .iter()
                    .any(|index| self.registers.contains(index))
                {
                    return true;
                }
                if stmt
                    .operands()
                    .iter()
                    .any(|expr| references_ranges(expr, list.sp, &temporaries))
                {
                    return true;
                }
                if stmt
                    .operands()
                    .iter()
                    .any(|expr| reads_slots(expr, list.sp, &self.writes))
                {
                    return true;
                }
            }
        }
        false
    }
}

/// Whether a removed block or the block the expansion stops in has a
/// predecessor outside `start` and the removed blocks.
fn entered_from_outside(
    ir: &FunctionIr,
    start: usize,
    stop: usize,
    removed: &FxHashSet<usize>,
) -> bool {
    let predecessors = vlk_ir::ir::cfg::predecessor_counts(ir);
    let successors = vlk_ir::ir::cfg::all_successors(ir);
    let removed_and_stop = removed.iter().copied().chain(std::iter::once(stop));
    for block in removed_and_stop {
        if block == start {
            return true;
        }
        let internal = removed
            .iter()
            .copied()
            .chain(std::iter::once(start))
            .filter(|pred| successors[*pred].contains(&block))
            .count();
        if predecessors
            .get(&ir.blocks[block].start)
            .copied()
            .unwrap_or(0)
            != internal
        {
            return true;
        }
    }
    false
}

/// What registers hold on entry to each pass of a loop that walks the list.
struct Seed {
    /// Registers with their values in terms of the list pointer and the
    /// registers of `symbols`.
    values: Vec<(u16, Expr)>,
    /// Registers that hold what they were loaded with from the list, which
    /// each pass must leave them holding again.
    mirrors: Vec<(u16, Expr)>,
    symbols: FxHashSet<u16>,
    bits: u32,
    /// Where the registers are set before the loop.
    definitions: Vec<(usize, usize)>,
    header: usize,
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
    let touches_field = |stmt: &Stmt| match stmt {
        Stmt::Store { addr, width, .. } => slot(addr, list.sp).is_none_or(|offset| {
            offset < field + i64::from(word) && offset + i64::from(*width) > field
        }),
        Stmt::Call { .. } | Stmt::Machine { .. } | Stmt::Unsupported { .. } => true,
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
    let Stmt::Store {
        addr, value, width, ..
    } = &ir.blocks[*store_block].stmts[*store_at]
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
                let Stmt::Assign { dest, value, .. } = &ir.blocks[*block].stmts[*position] else {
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
        let Stmt::Assign { dest, value, .. } = &ir.blocks[*block].stmts[*position] else {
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
        mirrors: Vec::new(),
        symbols,
        bits,
        definitions: vec![definition],
        header,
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

/// The seed for a loop headed by `header` that keeps fields of the list in
/// registers: each is loaded from its field in the one block that enters
/// the loop, after which nothing there changes the list.
fn mirror_seed(ir: &FunctionIr, list: &List, header: usize) -> Option<Seed> {
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let (body, _, entries) = loop_blocks(&cfg, header);
    let [entry] = entries.as_slice() else {
        return None;
    };
    let fields = list.fields();
    let touches_list = |stmt: &Stmt| match stmt {
        Stmt::Store { addr, width, .. } => slot(addr, list.sp).is_none_or(|offset| {
            fields.iter().any(|(field, size)| {
                offset < field + i64::from(*size) && offset + i64::from(*width) > *field
            })
        }),
        Stmt::Call { .. } | Stmt::Machine { .. } | Stmt::Unsupported { .. } => true,
        _ => false,
    };
    let stmts = &ir.blocks[*entry].stmts;
    let mut mirrors = Vec::new();
    let mut definitions = Vec::new();
    for (position, stmt) in stmts.iter().enumerate() {
        let Stmt::Assign {
            dest,
            value: load @ Expr::Load { addr, width, .. },
            ..
        } = stmt
        else {
            continue;
        };
        let rewritten = |stmt: &Stmt| {
            let mut written = false;
            vlk_ir::ir::visit::for_each_write(stmt, |index| written |= index == dest.index);
            written
        };
        if !matches!(dest.width, 32 | 64)
            || !fields
                .iter()
                .any(|(field, size)| slot(addr, list.sp) == Some(*field) && width <= size)
            || stmts[position + 1..]
                .iter()
                .any(|stmt| touches_list(stmt) || rewritten(stmt))
            || !body.iter().any(|block| {
                ir.blocks[*block]
                    .stmts
                    .iter()
                    .any(|stmt| vlk_ir::ir::visit::statement_reads(stmt).contains(&dest.index))
            })
        {
            continue;
        }
        mirrors.push((dest.index, load.clone()));
        definitions.push((*entry, position));
    }
    (!mirrors.is_empty()).then(|| Seed {
        values: Vec::new(),
        mirrors,
        symbols: FxHashSet::default(),
        bits: 0,
        definitions,
        header,
    })
}

fn recover_access(
    ir: &mut FunctionIr,
    list: &List,
    start: usize,
    fresh: &mut FxHashSet<u16>,
) -> bool {
    match list.layout {
        Layout::Apple => recover_apple(ir, list, start),
        // A pointer list is read without branches, from anywhere in a block,
        // or from the start of a loop that keeps the list in a register.
        Layout::Pointer { .. } => {
            (0..ir.blocks[start].stmts.len())
                .rev()
                .any(|position| recover_access_from(ir, list, (start, position), fresh, None))
                || loop_seed(ir, list, start).is_some_and(|seed| {
                    recover_access_from(ir, list, (start, 0), fresh, Some(&seed))
                })
                || recover_mirrored(ir, list, start, fresh)
        }
        Layout::SysV | Layout::Aapcs64 | Layout::PowerPc => {
            recover_access_from(ir, list, (start, 0), fresh, None)
                || recover_mirrored(ir, list, start, fresh)
        }
    }
}

/// Recovers an access at the start of a loop that keeps fields of the list
/// in registers.
fn recover_mirrored(
    ir: &mut FunctionIr,
    list: &List,
    start: usize,
    fresh: &mut FxHashSet<u16>,
) -> bool {
    mirror_seed(ir, list, start)
        .is_some_and(|seed| recover_access_from(ir, list, (start, 0), fresh, Some(&seed)))
}

fn recover_access_from(
    ir: &mut FunctionIr,
    list: &List,
    from: (usize, usize),
    fresh: &mut FxHashSet<u16>,
    seed: Option<&Seed>,
) -> bool {
    let start = from.0;
    let mut accesses = Vec::new();
    for offset in list.states() {
        let Some(access) = trace(ir, list, from, offset, seed) else {
            return false;
        };
        accesses.push(access);
    }
    let Some(first) = accesses.first() else {
        return false;
    };
    if accesses.iter().any(|access| {
        access.stop != first.stop || access.replacement.operands() != first.replacement.operands()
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
    if matches!(list.layout, Layout::Pointer { .. })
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
        let seeded: FxHashSet<u16> = seed
            .values
            .iter()
            .chain(&seed.mirrors)
            .map(|(register, _)| *register)
            .collect();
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
    if expansion.used_outside(ir, list) {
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
    if !within && entered_from_outside(ir, start, stop.0, &removed) {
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
    let read = Stmt::Machine {
        at: replacement.origin(),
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
        ir.blocks[start].stmts.push(Stmt::Br {
            target: Some(target),
            at: None,
        });
    }
    let mut block_index = 0;
    ir.blocks.retain(|_| {
        let keep = !removed.contains(&block_index);
        block_index += 1;
        keep
    });
    true
}

/// The width and the sign of the argument `stmt` reads.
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
    match stmt {
        Stmt::Assign { dest, value, .. } => {
            low(value)
                && (u32::from(dest.width) <= bits
                    || matches!(value, Expr::Bin { op: BinOp::And, rhs, .. }
                        if matches!(**rhs, Expr::Const(kept) if kept & !mask == 0)))
        }
        Stmt::Store {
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
    if let Stmt::Assign { dest, value, .. } = stmt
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

fn reads_slots(expr: &Expr, sp: u16, writes: &FxHashSet<(i64, u8)>) -> bool {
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

fn recover_apple(ir: &mut FunctionIr, list: &List, block: usize) -> bool {
    let types = crate::analysis::variables::types(ir);
    for position in 0..ir.blocks[block].stmts.len().saturating_sub(2) {
        let stmts = &ir.blocks[block].stmts[position..position + 3];
        let [
            Stmt::Assign {
                dest: cursor,
                value: Expr::Load { addr, width: 8, .. },
                ..
            },
            Stmt::Assign {
                dest,
                value:
                    Expr::Load {
                        addr: argument,
                        width,
                        signed,
                    },
                ..
            },
            Stmt::Store {
                addr: updated,
                value,
                width: 8,
                ..
            },
        ] = stmts
        else {
            continue;
        };
        let floating = types.get(&dest.index).is_some_and(|ty| ty.is_sse_float());
        if !matches!(width, 4 | 8) || floating != list.floating || (floating && *width != 8) {
            continue;
        }
        if cursor.width != 64
            || slot(addr, list.sp) != Some(list.base)
            || **argument != Expr::reg(cursor.index, 64)
            || slot(updated, list.sp) != Some(list.base)
            || *value != address(cursor.index, 8)
            || dest.index == cursor.index
        {
            continue;
        }
        if ir.blocks.iter().enumerate().any(|(b, contents)| {
            contents.stmts.iter().enumerate().any(|(p, stmt)| {
                !(b == block && (position..position + 3).contains(&p))
                    && vlk_ir::ir::visit::statement_reads(stmt).contains(&cursor.index)
            })
        }) {
            continue;
        }
        let replacement = Stmt::Machine {
            at: ir.blocks[block].stmts[position + 1].origin(),
            instruction: MachineInstruction::VaArg(Arg {
                layout: list.layout.ir(),
                float: floating,
                width: *width,
                signed: *signed,
            }),
            inputs: vec![address(list.sp, list.base)],
            outputs: vec![*dest],
        };
        ir.blocks[block]
            .stmts
            .splice(position..position + 3, [replacement]);
        return true;
    }
    false
}

fn normalize_frame(expr: &mut Expr, sp: u16) {
    for child in vlk_ir::ir::visit::children_mut(expr) {
        normalize_frame(child, sp);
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

fn drop_unused_addresses(ir: &mut FunctionIr, sp: u16, saved: &[(i64, u8)]) {
    let mut omitted = ir.clone();
    let mut slots = FxHashSet::default();
    for block in &mut omitted.blocks {
        block.stmts.retain(|stmt| {
            let Stmt::Store {
                addr, value, width, ..
            } = stmt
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
                || !references_ranges(value, sp, saved)
            {
                return true;
            }
            slots.insert((offset, *width));
            false
        });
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
                .any(|expr| references_ranges(expr, sp, &ranges) || reads_slots(expr, sp, &slots))
        })
    {
        return;
    }
    *ir = omitted;
}

#[cfg(test)]
mod tests;
