use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

use vlk_base::target::{Format, Isa};
use vlk_ir::ir::{BinOp, Expr, FunctionIr, Stmt};
use vlk_types::types::Convention;

use super::Symbols;

mod optimized;

const TOP: u16 = u16::MAX;
const STACK: u16 = u16::MAX - 1;
/// A value the entry blocks compute from memory outside the frame.
const UNKNOWN: u16 = u16::MAX - 2;

pub(super) struct Plan {
    pub register: u16,
    pub floating: bool,
    pub name: String,
    pub last: String,
    pub result: String,
}

#[derive(Clone, Copy)]
pub enum Layout {
    SysV,
    Aapcs64,
    Apple,
    /// The 32-bit `PowerPC` list: the counts of the general and the
    /// floating-point registers taken, a byte each, then the overflow area
    /// and the register save area, which holds r3 to r10 and then f1 to f8.
    PowerPc,
    /// A pointer into the area at `area` from the stack pointer on entry
    /// where the argument registers are saved, `word` bytes each, and the
    /// arguments past them follow.
    Pointer {
        area: i64,
        word: u8,
    },
}

struct LayoutDescriptor {
    offsets: [Option<i64>; 2],
    stack: i64,
    tops: [i64; 2],
    limits: [i64; 2],
    fields: &'static [(i64, u8)],
    size: i64,
    /// The width of each register count and of each pointer field.
    counter: u8,
    pointer: u8,
    /// A store that sets both counts at once.
    counters: Option<(i64, u8)>,
    /// How far a count moves for each register an argument takes, and the
    /// address of the save of the register at count `c`: top + bias + c * scale.
    steps: [i64; 2],
    slots: [(i64, i64); 2],
    /// The bytes an argument takes in the overflow area, and the alignment
    /// the list first rounds its address up to, where that is more than the
    /// pointer's.
    stack_slots: [(i64, Option<i64>); 2],
}

impl Layout {
    fn descriptor(self) -> LayoutDescriptor {
        match self {
            Self::SysV => LayoutDescriptor {
                offsets: [Some(0), Some(4)],
                stack: 8,
                tops: [16, 16],
                limits: [48, 176],
                fields: &[(0, 4), (4, 4), (8, 8), (16, 8)],
                size: 24,
                counter: 4,
                pointer: 8,
                counters: Some((0, 8)),
                steps: [8, 16],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(8, None), (8, None)],
            },
            Self::Aapcs64 => LayoutDescriptor {
                offsets: [Some(24), Some(28)],
                stack: 0,
                tops: [8, 16],
                limits: [0, 0],
                fields: &[(0, 8), (8, 8), (16, 8), (24, 4), (28, 4)],
                size: 32,
                counter: 4,
                pointer: 8,
                counters: Some((24, 8)),
                steps: [8, 16],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(8, None), (8, None)],
            },
            Self::Apple | Self::Pointer { word: 8, .. } => LayoutDescriptor {
                offsets: [None, None],
                stack: 0,
                tops: [8, 16],
                limits: [0, 0],
                fields: &[(0, 8)],
                size: 8,
                counter: 4,
                pointer: 8,
                counters: None,
                steps: [8, 16],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(8, None), (8, None)],
            },
            Self::PowerPc => LayoutDescriptor {
                offsets: [Some(0), Some(1)],
                stack: 4,
                tops: [8, 8],
                limits: [8, 8],
                fields: &[(0, 1), (1, 1), (4, 4), (8, 4)],
                size: 12,
                counter: 1,
                pointer: 4,
                counters: Some((0, 2)),
                steps: [1, 1],
                slots: [(0, 4), (32, 8)],
                stack_slots: [(4, None), (8, Some(8))],
            },
            Self::Pointer { .. } => LayoutDescriptor {
                offsets: [None, None],
                stack: 0,
                tops: [4, 8],
                limits: [0, 0],
                fields: &[(0, 4)],
                size: 4,
                counter: 4,
                pointer: 4,
                counters: None,
                steps: [4, 8],
                slots: [(0, 1), (0, 1)],
                stack_slots: [(4, None), (8, Some(8))],
            },
        }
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

    fn eval(
        &mut self,
        expr: &Expr,
        list: &List,
        expected: Option<&Expr>,
        register: u16,
    ) -> Option<Expr> {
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
                let Some(lhs) = self.eval(lhs, list, expected, register) else {
                    return None;
                };
                let Some(rhs) = self.eval(rhs, list, expected, register) else {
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
                let Some(Expr::Const(left)) = self.eval(lhs, list, expected, register) else {
                    return None;
                };
                let Some(Expr::Const(right)) = self.eval(rhs, list, expected, register) else {
                    return None;
                };
                let chosen = if vlk_ir::ir::semantics::holds(*cond, left, right, bits) {
                    then
                } else {
                    els
                };
                self.eval(chosen, list, expected, register)
            }
            Expr::SignExtend { value, width } => {
                if !matches!(width, 1 | 2 | 4 | 8) {
                    return None;
                }
                let Some(value) = self.eval(value, list, expected, register) else {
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
                let Some(addr) = self.eval(addr, list, expected, register) else {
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
                        addr: Box::new(Expr::reg(register, 64)),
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
                    let Some(value) = self.eval(arg, list, expected, register) else {
                        return None;
                    };
                    values.push(value);
                }
                Some(Expr::apply(*op, values))
            }
        }
    }
}

/// Recover only a complete, nonescaping list whose argument access paths agree
/// for every reachable register offset, including the exhausted state.
pub(super) fn prepare(ir: &mut FunctionIr, symbols: &Symbols) -> Option<Plan> {
    if !recoverable_shape(ir, symbols) {
        return None;
    }
    let layout = match (ir.isa, ir.convention, symbols.target_format) {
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
            let (area, word) = vlk_analysis::analysis::variadic::argument_save_area(convention)?;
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
    if used.contains(&TOP) || used.contains(&STACK) || used.contains(&UNKNOWN) {
        return None;
    }
    let Some(register) =
        (vlk_ir::ir::VARIABLE_BASE..vlk_ir::ir::VALUE_BASE).find(|index| !used.contains(index))
    else {
        return None;
    };
    propagate_frame_addresses(ir, &mut candidate, layout, sp);
    let saves = vlk_analysis::analysis::variadic::register_saves(&candidate);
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
    let Some(initial) = initial_state(ir, &candidate, layout, sp, init_blocks, register) else {
        return None;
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
        for floating in [false, true] {
            let list = List {
                floating,
                layout,
                base,
                sp,
                named: ir.params.len() as i64,
            };
            if !valid_initial(&candidate, &initial, &list) {
                continue;
            }
            let mut rewritten = candidate.clone();
            let mut count = usize::from(optimized::recover(&mut rewritten, &list, register));
            loop {
                let mut found = false;
                for start in init_blocks..rewritten.blocks.len() {
                    if recover_access(&mut rewritten, &list, start, register) {
                        count += 1;
                        found = true;
                        break;
                    }
                }
                if !found {
                    break;
                }
            }
            if count == 0 {
                continue;
            }
            vlk_analysis::analysis::variadic::drop_register_saves(&mut rewritten);
            for block in rewritten.blocks.iter_mut().take(init_blocks) {
                block.stmts.retain(|stmt| !matches!(stmt, Stmt::Store { addr, width, .. }
                if slot(addr, sp).is_some_and(|offset| list.fields().iter().any(|(field, size)|
                    offset >= *field && offset.checked_add(i64::from(*width)).is_some_and(|end| end <= field + i64::from(*size))
                ) || layout.descriptor().counters.is_some_and(|(at, size)| *width == size && offset == list.base + at))));
            }
            vlk_analysis::passes::dce::dce_flow(&mut rewritten);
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
            if rewritten
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| {
                    stmt.operands()
                        .into_iter()
                        .any(|expr| references_ranges(expr, sp, &saved_ranges))
                })
            {
                continue;
            }
            // Nothing may still observe the removed list or its address.
            if rewritten
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| {
                    stmt.operands()
                        .iter()
                        .any(|expr| mentions_list(expr, &list))
                })
            {
                continue;
            }
            let (name, result) = list_names(ir, symbols, &used);
            let Some(last) = ir.params.last().map(|param| param.name.clone()) else {
                continue;
            };
            *ir = rewritten;
            return Some(Plan {
                floating,
                register,
                name,
                last,
                result,
            });
        }
    }
    None
}

/// Whether the function has a shape recovery handles: only plain
/// statements, integer parameters, a scalar result, branches that stay inside
/// it, and no name that clashes with those of the argument list macros.
fn recoverable_shape(ir: &FunctionIr, symbols: &Symbols) -> bool {
    if (!ir.variadic && symbols.variadic_functions.get(&ir.addr) != Some(&ir.params.len()))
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
    if ir.params.iter().any(|param| param.name == "va_list")
        || ["va_list", "va_start", "va_arg", "va_end", "va_copy"]
            .iter()
            .any(|name| {
                symbols.reserved_names.contains(*name)
                    || ir
                        .name
                        .as_ref()
                        .is_some_and(|function| vlk_types::types::sanitize(function) == *name)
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
    register: u16,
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
                        .eval(value, &dummy, None, register)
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
                    let Some(addr) = initial.eval(addr, &dummy, None, register) else {
                        return None;
                    };
                    let Some(offset) = slot(&addr, sp) else {
                        return None;
                    };
                    let value = initial
                        .eval(value, &dummy, None, register)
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

fn list_names(ir: &FunctionIr, symbols: &Symbols, used: &FxHashSet<u16>) -> (String, String) {
    let mut reserved = super::names::Names::over(
        [
            &symbols.reserved_names,
            &symbols.written().functions,
            &symbols.written().data,
            &symbols.written().import_slots,
        ],
        [],
    );
    reserved.extend(ir.debug_registers.iter().map(|(_, name)| name.clone()));
    reserved.extend(ir.params.iter().map(|param| param.name.clone()));
    reserved.extend(ir.debug_locals.iter().map(|local| local.name.clone()));
    for index in used {
        reserved.insert(vlk_ir::ir::reg_name(ir.isa, *index, 64));
    }
    let name = super::vacant_name("varargs", &mut reserved);
    let result = super::vacant_name("variadic_result", &mut reserved);
    (name, result)
}

fn valid_initial(ir: &FunctionIr, initial: &State, list: &List) -> bool {
    if matches!(list.layout, Layout::Apple) {
        return true;
    }
    let Some(saves) = vlk_analysis::analysis::variadic::register_saves(ir) else {
        return false;
    };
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
        return false;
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
        initial.read(offset, *width) != State::default().eval(value, list, None, 0)
    }) {
        return false;
    }
    match list.layout {
        // The list starts at the save of the first unnamed register.
        Layout::Pointer { .. } => return true,
        // No named argument is a float, and the save area starts with r3.
        Layout::PowerPc => {
            let Some(area) = saved(ir.convention.arguments()[0]) else {
                return false;
            };
            return initial.read(list.gp_offset(), 1) == Some(list.counter(list.named))
                && initial.read(list.base + 1, 1) == Some(Expr::Const(0))
                && initial.read(list.base + 8, 4) == Some(address(list.sp, area));
        }
        Layout::SysV | Layout::Aapcs64 | Layout::Apple => {}
    }
    let Some(&first) = saves.unnamed.first() else {
        return false;
    };
    let Some(gp) = saved(first) else {
        return false;
    };
    let Some(fp) = saved(ir.convention.float_arguments()[0]) else {
        return false;
    };
    let (offset, float_offset, gp_top, fp_top) = match list.layout {
        Layout::SysV => (list.named * 8, 48, gp.checked_sub(list.named * 8), Some(fp)),
        Layout::Aapcs64 => (
            (list.named - 8) * 8,
            -128,
            gp.checked_add((8 - list.named) * 8),
            fp.checked_add(128),
        ),
        Layout::Apple | Layout::PowerPc | Layout::Pointer { .. } => return false,
    };
    let (Some(gp_top), Some(fp_top)) = (gp_top, fp_top) else {
        return false;
    };
    if matches!(list.layout, Layout::SysV) && gp_top.checked_add(48) != Some(fp_top) {
        return false;
    }
    let descriptor = list.layout.descriptor();
    let [gp_field, fp_field] = descriptor.tops;
    let Some(fp_offset_field) = descriptor.offsets[1] else {
        return false;
    };
    initial.read(list.gp_offset(), 4) == Some(Expr::Const(offset as u32 as u64))
        && initial.read(list.base + fp_offset_field, 4)
            == Some(Expr::Const(float_offset as u32 as u64))
        && initial.read(list.base + gp_field, 8) == Some(address(list.sp, gp_top))
        && (!matches!(list.layout, Layout::Aapcs64)
            || initial.read(list.base + fp_field, 8) == Some(address(list.sp, fp_top)))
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
    /// The definition outside the expansion that only it reads.
    dropped: Option<(usize, usize)>,
}

fn trace(
    ir: &FunctionIr,
    list: &List,
    start: (usize, usize),
    offset: i64,
    register: u16,
    seed: Option<&Seed>,
) -> Option<Access> {
    let mut state = State::new(ir);
    if let Some(seed) = seed {
        state.regs.insert(seed.register, seed.value.clone());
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
    let (overflow, past_overflow) = list.overflow();
    let expected = if in_register {
        list.saved(offset)
    } else {
        overflow
    };
    let mut positions = FxHashSet::default();
    let (mut block, mut skip) = start;
    for _ in 0..32 {
        let mut next = block.checked_add(1);
        let Some(contents) = ir.blocks.get(block) else {
            return None;
        };
        for (position, stmt) in contents.stmts.iter().enumerate().skip(skip) {
            let mut replacement = stmt.clone();
            let mut failed = false;
            for operand in replacement.operands_mut() {
                match state.eval(operand, list, Some(&expected), register) {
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
                return Some(Access {
                    positions,
                    stop: (block, position),
                    replacement,
                    writes: state.writes,
                    registers: state.registers,
                    dropped: seed.map(|seed| seed.definition),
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
                if self.positions.contains(&(b, p)) || self.dropped == Some((b, p)) {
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

/// What a register holds on entry to a loop that walks the list: each pass
/// stores the list pointer back as a sum of registers, and on entry that
/// sum is the pointer the list held.
struct Seed {
    /// The register the sum is solved for, and its value in terms of the
    /// list pointer and the other registers of the sum.
    register: u16,
    value: Expr,
    symbols: FxHashSet<u16>,
    bits: u32,
    /// Where the register is set before the loop.
    definition: (usize, usize),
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
    let form = vlk_analysis::passes::induction::affine(expr, bits);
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
    use vlk_analysis::passes::induction::{Affine, affine};
    let Layout::Pointer { word, .. } = list.layout else {
        return None;
    };
    let bits = u32::from(word) * 8;
    let field = list.stack();
    let successors = vlk_ir::ir::cfg::all_successors(ir);
    let mut predecessors = vec![Vec::new(); successors.len()];
    for (block, next) in successors.iter().enumerate() {
        for successor in next {
            predecessors[*successor].push(block);
        }
    }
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
    let forward = reach(&successors);
    let body: FxHashSet<usize> = reach(&predecessors)
        .into_iter()
        .filter(|block| forward.contains(block))
        .collect();
    let latches: Vec<usize> = predecessors[header]
        .iter()
        .copied()
        .filter(|block| body.contains(block))
        .collect();
    let entries: Vec<usize> = predecessors[header]
        .iter()
        .copied()
        .filter(|block| !body.contains(block))
        .collect();
    let ([latch], [entry]) = (latches.as_slice(), entries.as_slice()) else {
        return None;
    };
    let idom = vlk_analysis::ssa::dom::dominators(&successors).idom;
    let dominates = |a: usize, mut b: usize| loop {
        if a == b {
            return true;
        }
        match idom[b] {
            Some(parent) if parent != b => b = parent,
            _ => return false,
        }
    };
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
        register,
        value: canonical(&value, bits),
        symbols,
        bits,
        definition,
    })
}

fn recover_access(ir: &mut FunctionIr, list: &List, start: usize, register: u16) -> bool {
    match list.layout {
        Layout::Apple => recover_apple(ir, list, start, register),
        // A pointer list is read without branches, from anywhere in a block,
        // or from the start of a loop that keeps the list in a register.
        Layout::Pointer { .. } => {
            (0..ir.blocks[start].stmts.len())
                .rev()
                .any(|position| recover_access_from(ir, list, (start, position), register, None))
                || loop_seed(ir, list, start).is_some_and(|seed| {
                    recover_access_from(ir, list, (start, 0), register, Some(&seed))
                })
        }
        Layout::SysV | Layout::Aapcs64 | Layout::PowerPc => {
            recover_access_from(ir, list, (start, 0), register, None)
        }
    }
}

fn recover_access_from(
    ir: &mut FunctionIr,
    list: &List,
    from: (usize, usize),
    register: u16,
    seed: Option<&Seed>,
) -> bool {
    let start = from.0;
    let mut accesses = Vec::new();
    for offset in list.states() {
        let Some(access) = trace(ir, list, from, offset, register, seed) else {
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
        && reads_double(ir, &replacement, register) != list.floating
    {
        return false;
    }
    let within = stop.0 == start;
    if !within {
        add_empty_paths(ir, start, stop, &mut positions);
    }
    // The seeded register goes with the expansion, which alone reads it.
    if let Some(seed) = seed {
        let read_elsewhere = ir.blocks.iter().enumerate().any(|(b, block)| {
            block.stmts.iter().enumerate().any(|(p, stmt)| {
                !positions.contains(&(b, p))
                    && (b, p) != stop
                    && vlk_ir::ir::visit::statement_reads(stmt).contains(&seed.register)
            })
        });
        if read_elsewhere
            || vlk_ir::ir::visit::statement_reads(&replacement).contains(&seed.register)
        {
            return false;
        }
    }
    let expansion = Access {
        positions,
        stop,
        replacement,
        writes,
        registers,
        dropped: seed.map(|seed| seed.definition),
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
    let target = ir.blocks[stop.0].start;
    ir.blocks[stop.0].stmts[stop.1] = replacement;
    let mut positions = positions;
    if let Some(seed) = seed {
        positions.insert(seed.definition);
    }
    for (block, contents) in ir.blocks.iter_mut().enumerate() {
        let mut p = 0;
        contents.stmts.retain(|_| {
            let keep = !positions.contains(&(block, p));
            p += 1;
            keep
        });
    }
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
        return vlk_analysis::analysis::variables::types(ir)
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

fn recover_apple(ir: &mut FunctionIr, list: &List, block: usize, register: u16) -> bool {
    let types = vlk_analysis::analysis::variables::types(ir);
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
        let replacement = Stmt::Assign {
            dest: *dest,
            value: Expr::Load {
                addr: Box::new(Expr::reg(register, 64)),
                width: *width,
                signed: *signed,
            },
            at: ir.blocks[block].stmts[position + 1].origin(),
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
    if slots.is_empty() || vlk_analysis::passes::memory::frame_address_escapes(&omitted, sp) {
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
mod tests {
    use super::*;

    /// What a list of one layout reads, for a list at 100 after two named
    /// arguments.
    struct Row {
        name: &'static str,
        layout: Layout,
        floating: bool,
        offset: Option<i64>,
        gp: i64,
        stack: i64,
        top: i64,
        fields: &'static [(i64, u8)],
        states: &'static [i64],
        /// How far a count moves for each register taken.
        step: i64,
        /// The count -1 as its field holds it.
        counter: u64,
        /// The saves of the registers at counts 0 and 7, from the top of the
        /// save area.
        saved: [i64; 2],
        /// Whether the overflow area is first rounded up to eight bytes, and
        /// the bytes an argument takes there.
        aligned: bool,
        slot: u64,
        /// The widths an argument may have, each with where it starts in its
        /// slot on a big-endian machine.
        widths: &'static [(u8, u64)],
        incoming: i64,
    }

    #[test]
    fn layouts_place_fields_saves_and_overflow_arguments() {
        let rows = [
            Row {
                name: "SysV general",
                layout: Layout::SysV,
                floating: false,
                offset: Some(100),
                gp: 100,
                stack: 108,
                top: 116,
                fields: &[(100, 4), (104, 4), (108, 8), (116, 8)],
                states: &[16, 24, 32, 40, 48],
                step: 8,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 8,
                widths: &[(4, 4), (8, 0)],
                incoming: 8,
            },
            Row {
                name: "SysV floating",
                layout: Layout::SysV,
                floating: true,
                offset: Some(104),
                gp: 100,
                stack: 108,
                top: 116,
                fields: &[(100, 4), (104, 4), (108, 8), (116, 8)],
                states: &[48, 64, 80, 96, 112, 128, 144, 160, 176],
                step: 16,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 8,
                widths: &[(8, 0)],
                incoming: 8,
            },
            Row {
                name: "AAPCS64 general",
                layout: Layout::Aapcs64,
                floating: false,
                offset: Some(124),
                gp: 124,
                stack: 100,
                top: 108,
                fields: &[(100, 8), (108, 8), (116, 8), (124, 4), (128, 4)],
                states: &[-48, -40, -32, -24, -16, -8, 0],
                step: 8,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 8,
                widths: &[(4, 4), (8, 0)],
                incoming: 0,
            },
            Row {
                name: "AAPCS64 floating",
                layout: Layout::Aapcs64,
                floating: true,
                offset: Some(128),
                gp: 124,
                stack: 100,
                top: 116,
                fields: &[(100, 8), (108, 8), (116, 8), (124, 4), (128, 4)],
                states: &[-128, -112, -96, -80, -64, -48, -32, -16, 0],
                step: 16,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 8,
                widths: &[(8, 0)],
                incoming: 0,
            },
            Row {
                name: "Apple general",
                layout: Layout::Apple,
                floating: false,
                offset: None,
                gp: 100,
                stack: 100,
                top: 108,
                fields: &[(100, 8)],
                states: &[0],
                step: 8,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 8,
                widths: &[(4, 4), (8, 0)],
                incoming: 0,
            },
            Row {
                name: "Apple floating",
                layout: Layout::Apple,
                floating: true,
                offset: None,
                gp: 100,
                stack: 100,
                top: 116,
                fields: &[(100, 8)],
                states: &[0],
                step: 16,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 8,
                widths: &[(8, 0)],
                incoming: 0,
            },
            Row {
                name: "PowerPC general",
                layout: Layout::PowerPc,
                floating: false,
                offset: Some(100),
                gp: 100,
                stack: 104,
                top: 108,
                fields: &[(100, 1), (101, 1), (104, 4), (108, 4)],
                states: &[2, 3, 4, 5, 6, 7, 8],
                step: 1,
                counter: 0xff,
                saved: [0, 28],
                aligned: false,
                slot: 4,
                widths: &[(4, 0)],
                incoming: 8,
            },
            // A double is saved past the eight words, and taken from the
            // overflow area at the next multiple of eight.
            Row {
                name: "PowerPC floating",
                layout: Layout::PowerPc,
                floating: true,
                offset: Some(101),
                gp: 100,
                stack: 104,
                top: 108,
                fields: &[(100, 1), (101, 1), (104, 4), (108, 4)],
                states: &[0, 1, 2, 3, 4, 5, 6, 7, 8],
                step: 1,
                counter: 0xff,
                saved: [32, 88],
                aligned: true,
                slot: 8,
                widths: &[(8, 0)],
                incoming: 8,
            },
            Row {
                name: "64-bit pointer general",
                layout: Layout::Pointer { area: 32, word: 8 },
                floating: false,
                offset: None,
                gp: 100,
                stack: 100,
                top: 108,
                fields: &[(100, 8)],
                states: &[0],
                step: 8,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 8,
                widths: &[(4, 4), (8, 0)],
                incoming: 48,
            },
            // A word fills the slot of a 32-bit list.
            Row {
                name: "32-bit pointer general",
                layout: Layout::Pointer { area: -16, word: 4 },
                floating: false,
                offset: None,
                gp: 100,
                stack: 100,
                top: 104,
                fields: &[(100, 4)],
                states: &[0],
                step: 4,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: false,
                slot: 4,
                widths: &[(4, 0)],
                incoming: -8,
            },
            Row {
                name: "32-bit pointer floating",
                layout: Layout::Pointer { area: -16, word: 4 },
                floating: true,
                offset: None,
                gp: 100,
                stack: 100,
                top: 108,
                fields: &[(100, 4)],
                states: &[0],
                step: 8,
                counter: 0xffff_ffff,
                saved: [0, 7],
                aligned: true,
                slot: 8,
                widths: &[(8, 0)],
                incoming: -8,
            },
        ];
        let slot = Expr::reg(STACK, 64);
        for row in rows {
            let list = List {
                floating: row.floating,
                layout: row.layout,
                base: 100,
                sp: 0,
                named: 2,
            };
            let name = row.name;
            assert_eq!(list.offset(), row.offset, "{name}");
            assert_eq!(list.gp_offset(), row.gp, "{name}");
            assert_eq!(list.stack(), row.stack, "{name}");
            assert_eq!(
                list.base + row.layout.descriptor().tops[usize::from(row.floating)],
                row.top,
                "{name}"
            );
            assert_eq!(list.fields(), row.fields, "{name}");
            assert_eq!(list.states(), row.states, "{name}");
            assert_eq!(list.step(), row.step, "{name}");
            assert_eq!(list.counter(-1), Expr::Const(row.counter), "{name}");
            assert_eq!(
                [list.saved(0), list.saved(7)],
                row.saved.map(|offset| address(TOP, offset)),
                "{name}"
            );
            let (argument, next) = list.overflow();
            if row.aligned {
                let aligned = Expr::bin(BinOp::And, address(STACK, 7), Expr::Const(0xffff_fff8));
                assert_eq!(argument, aligned, "{name}");
                assert_eq!(
                    next,
                    Expr::bin(BinOp::Add, aligned, Expr::Const(row.slot)),
                    "{name}"
                );
            } else {
                assert_eq!(argument, slot, "{name}");
                assert_eq!(next, address(STACK, row.slot as i64), "{name}");
            }
            for width in [1, 2, 4, 8] {
                let start = row.widths.iter().find(|(taken, _)| *taken == width);
                assert_eq!(
                    list.argument_width(width),
                    start.is_some(),
                    "{name} {width}"
                );
                let Some(&(_, start)) = start else {
                    continue;
                };
                let big_endian = if start == 0 {
                    slot.clone()
                } else {
                    address(STACK, start as i64)
                };
                assert_eq!(
                    list.argument_address(&slot, width, true),
                    big_endian,
                    "{name} {width}"
                );
                assert_eq!(
                    list.argument_address(&slot, width, false),
                    slot,
                    "{name} {width}"
                );
            }
            assert_eq!(row.layout.incoming(2), row.incoming, "{name}");
        }
    }

    fn powerpc(floating: bool) -> List {
        List {
            floating,
            layout: Layout::PowerPc,
            base: -20,
            sp: 1,
            named: 1,
        }
    }

    #[test]
    fn a_32_bit_list_takes_the_low_word_of_an_address_as_the_address() {
        let pointer = List {
            layout: Layout::Pointer { area: -16, word: 4 },
            ..powerpc(false)
        };
        for list in [&powerpc(false), &pointer] {
            for address in [
                address(1, -20),
                Expr::reg(TOP, 64),
                address(STACK, 4),
                Expr::bin(BinOp::And, address(STACK, 7), Expr::Const(0xffff_fff8)),
            ] {
                assert_eq!(list.low_word(address.clone()), address);
            }
        }
        let list = powerpc(false);
        // Not an address, nor rounded to a power of two.
        for value in [
            Expr::reg(5, 64),
            Expr::bin(BinOp::And, address(STACK, 7), Expr::Const(0xffff_fff5)),
            Expr::bin(BinOp::And, address(STACK, 7), Expr::Const(0x1_ffff_fff8)),
        ] {
            assert_eq!(
                list.low_word(value.clone()),
                Expr::bin(BinOp::And, value, Expr::Const(0xffff_ffff))
            );
        }
        let wide = List {
            layout: Layout::SysV,
            ..powerpc(false)
        };
        assert_eq!(
            wide.low_word(address(1, -20)),
            Expr::bin(BinOp::And, address(1, -20), Expr::Const(0xffff_ffff))
        );
    }

    #[test]
    fn a_big_endian_state_reads_the_high_bytes_first() {
        let mut state = State {
            big_endian: true,
            ..State::default()
        };
        state.store(-20, 2, Expr::Const(0x0100)).unwrap();
        assert_eq!(state.read(-20, 1), Some(Expr::Const(1)));
        assert_eq!(state.read(-19, 1), Some(Expr::Const(0)));
        state.big_endian = false;
        assert_eq!(state.read(-20, 1), Some(Expr::Const(0)));
        assert_eq!(state.read(-19, 1), Some(Expr::Const(1)));
    }

    #[test]
    fn decided_selects_take_their_chosen_value() {
        let list = powerpc(false);
        let mut state = State::default();
        let select = |cond, lhs: u64| Expr::Select {
            cond,
            lhs: Box::new(Expr::Const(lhs)),
            rhs: Box::new(Expr::Const(7)),
            then: Box::new(Expr::Const(1)),
            els: Box::new(Expr::Const(0)),
        };
        assert_eq!(
            state.eval(&select(vlk_ir::ir::Cond::Hi, 8), &list, None, 0),
            Some(Expr::Const(1))
        );
        assert_eq!(
            state.eval(&select(vlk_ir::ir::Cond::Hi, 7), &list, None, 0),
            Some(Expr::Const(0))
        );
        let open = Expr::Select {
            cond: vlk_ir::ir::Cond::Hi,
            lhs: Box::new(Expr::reg(5, 64)),
            rhs: Box::new(Expr::Const(7)),
            then: Box::new(Expr::Const(1)),
            els: Box::new(Expr::Const(0)),
        };
        assert_eq!(state.eval(&open, &list, None, 0), None);
    }

    /// A 32-bit list walked by an optimized loop: the entering block reads
    /// the pointer and adds four, and each pass stores the pointer plus four
    /// times the count back.
    fn walked(entry: Expr, second_store: bool) -> FunctionIr {
        use vlk_ir::ir::{Block, Cond, RegRef};
        let sp = 29;
        let start = vlk_ir::ir::VARIABLE_BASE + 1;
        let counter = start + 1;
        let field = address(sp, -4);
        let assign = |index, value| Stmt::Assign {
            dest: RegRef { index, width: 32 },
            value,
            at: None,
        };
        let stored = Expr::bin(
            BinOp::Add,
            Expr::reg(start, 32),
            Expr::bin(BinOp::Shl, Expr::reg(counter, 32), Expr::Const(2)),
        );
        let mut body = vec![Stmt::Store {
            at: None,
            addr: field.clone(),
            value: stored,
            width: 4,
        }];
        if second_store {
            body.push(Stmt::Store {
                at: None,
                addr: field,
                value: Expr::Const(0),
                width: 4,
            });
        }
        body.push(assign(
            counter,
            Expr::bin(BinOp::Add, Expr::reg(counter, 32), Expr::Const(1)),
        ));
        body.push(Stmt::Brif {
            at: None,
            cond: Cond::Ne,
            lhs: Expr::reg(counter, 32),
            rhs: Expr::reg(4, 32),
            target: 1,
        });
        let mut ir = FunctionIr::single_block(
            Isa::Mips32,
            vec![assign(start, entry), assign(counter, Expr::Const(0))],
        );
        ir.blocks.push(Block {
            start: 1,
            stmts: body,
        });
        ir.blocks.push(Block {
            start: 2,
            stmts: vec![Stmt::Ret {
                value: Expr::Const(0),
                at: None,
            }],
        });
        ir
    }

    #[test]
    fn a_loop_that_stores_the_list_back_seeds_its_registers_from_the_list() {
        let list = List {
            floating: false,
            layout: Layout::Pointer { area: 0, word: 4 },
            base: -4,
            sp: 29,
            named: 1,
        };
        let read = Expr::Load {
            addr: Box::new(address(29, -4)),
            width: 4,
            signed: false,
        };
        let entry = Expr::bin(BinOp::Add, read.clone(), Expr::Const(4));
        let seed = loop_seed(&walked(entry.clone(), false), &list, 1).expect("a seed");
        let start = vlk_ir::ir::VARIABLE_BASE + 1;
        assert_eq!(seed.register, start);
        assert_eq!(seed.definition, (0, 0));
        assert_eq!(seed.symbols, [start + 1].into_iter().collect());
        // On entry to a pass the start is the list less four times the count,
        // plus the four the entering block added.
        assert_eq!(
            seed.value,
            Expr::bin(
                BinOp::Add,
                Expr::bin(
                    BinOp::Add,
                    Expr::reg(STACK, 64),
                    Expr::bin(
                        BinOp::Mul,
                        Expr::reg(start + 1, 32),
                        Expr::Const(0xffff_fffc)
                    ),
                ),
                Expr::Const(4),
            )
        );
        // Each pass cancels the count it stepped.
        let mut state = State {
            symbols: seed.symbols.clone(),
            bits: seed.bits,
            ..State::default()
        };
        state.regs.insert(seed.register, seed.value);
        let stored = Expr::bin(
            BinOp::Add,
            Expr::reg(start, 32),
            Expr::bin(BinOp::Shl, Expr::reg(start + 1, 32), Expr::Const(2)),
        );
        assert_eq!(state.eval(&stored, &list, None, 0), Some(address(STACK, 4)));
        // A start not read from the list, or a second store to it, gives no
        // seed.
        assert!(loop_seed(&walked(Expr::reg(5, 32), false), &list, 1).is_none());
        assert!(
            loop_seed(
                &walked(Expr::bin(BinOp::Add, read, Expr::Const(8)), false),
                &list,
                1
            )
            .is_none()
        );
        assert!(loop_seed(&walked(entry, true), &list, 1).is_none());
    }
}
