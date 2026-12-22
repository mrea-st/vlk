//! The x87 instructions that move values on the register stack and between
//! it and memory, without arithmetic: each register holds the 80-bit
//! extended format, its 64-bit significand in one slot and its sign and
//! exponent in the next. The other x87 instructions are left unmodeled,
//! with the registers they may write.

mod depth;

use super::{
    Decoded, Expr, Instruction, Lifter, Mnemonic, OpKind, Register, Stmt, Write, memory_address,
};
use depth::Depths;
use iced_x86::{CpuidFeature, MemorySize, OpAccess};
use rustc_hash::FxHashSet;
use vlk_arch::arch::x86::{RSP, X87_RESULT, st};
use vlk_base::target::Isa;
use vlk_ir::ir::temporaries::X86_HELD;
use vlk_ir::ir::{BinOp, Block, Operation, RegRef};
use vlk_types::types::Precision;

use crate::passes::frame::reads_outside_frame;

/// An extended value: its significand, then its sign and exponent.
type Extended = (Expr, Expr);

/// What the whole function tells of its x87 instructions.
#[derive(Default)]
pub(super) struct Stack {
    depths: Option<Depths>,
    /// Whether an instruction may set another rounding than to the nearest,
    /// which the ABIs promise at a function's entry.
    rounding_set: bool,
}

impl Stack {
    pub(super) fn of(
        decoded: &[Decoded<Instruction>],
        extra_targets: &FxHashSet<u64>,
        returns: &dyn Fn(u64) -> bool,
        target: &dyn Fn(&Instruction) -> Option<u64>,
    ) -> Self {
        if !decoded.iter().any(|decoded| is_x87(&decoded.instruction)) {
            return Self::default();
        }
        Self {
            depths: Depths::find(decoded, extra_targets, target, returns),
            rounding_set: decoded.iter().any(|decoded| {
                matches!(
                    decoded.instruction.mnemonic(),
                    Mnemonic::Fldcw
                        | Mnemonic::Fldenv
                        | Mnemonic::Frstor
                        | Mnemonic::Fxrstor
                        | Mnemonic::Fxrstor64
                        | Mnemonic::Xrstor
                        | Mnemonic::Xrstor64
                )
            }),
        }
    }

    /// How many registers from the top may hold a value before the
    /// instruction at `address`: all, where the depth is not known.
    fn live(&self, address: u64) -> u16 {
        self.depths
            .as_ref()
            .and_then(|depths| depths.before(address))
            .map_or(8, u16::from)
    }
}

fn is_x87(instruction: &Instruction) -> bool {
    instruction.mnemonic() == Mnemonic::Fisttp
        || instruction
            .cpuid_features()
            .iter()
            .any(|feature| matches!(feature, CpuidFeature::FPU | CpuidFeature::FPU387))
}

pub(super) fn lift_x87(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    if !is_x87(instruction) {
        return None;
    }
    let live = lifter.x87.live(instruction.ip());
    let lifted = match instruction.mnemonic() {
        Mnemonic::Fld => {
            loaded(lifter, instruction).map(|value| push(&mut lifter.out.stmts, live, value))
        }
        Mnemonic::Fldz => {
            push(&mut lifter.out.stmts, live, constant(0, 0));
            Some(())
        }
        Mnemonic::Fld1 => {
            push(&mut lifter.out.stmts, live, constant(1 << 63, 0x3fff));
            Some(())
        }
        Mnemonic::Fst | Mnemonic::Fstp => stored(lifter, instruction).map(|()| {
            if instruction.mnemonic() == Mnemonic::Fstp {
                pop(&mut lifter.out.stmts, live);
            }
        }),
        Mnemonic::Fxch => {
            position(instruction.op_register(instruction.op_count() - 1)).map(|other| {
                let out = &mut lifter.out.stmts;
                hold(out, &[0, other]);
                set(out, 0, held(1));
                set(out, other, held(0));
            })
        }
        _ => None,
    };
    if lifted.is_none() {
        unmodeled(lifter, instruction, live);
    }
    Some(())
}

/// The place on the register stack of x87 register `register`.
fn position(register: Register) -> Option<u16> {
    register
        .is_st()
        .then(|| (register as u32 - Register::ST0 as u32) as u16)
}

fn slot(position: u16) -> Extended {
    (
        Expr::reg(st(position, false), 64),
        Expr::reg(st(position, true), 64),
    )
}

fn widened(precision: Precision, value: &Expr) -> Extended {
    let of = |op| Expr::apply(op, vec![value.clone()]);
    (
        of(Operation::ExtendSignificand(precision)),
        of(Operation::ExtendTop(precision)),
    )
}

fn constant(significand: u64, top: u64) -> Extended {
    (Expr::constant(significand), Expr::constant(top))
}

fn held(index: u16) -> Extended {
    (
        Expr::reg(X86_HELD + 2 * index, 64),
        Expr::reg(X86_HELD + 2 * index + 1, 64),
    )
}

fn assign(out: &mut Vec<Stmt>, index: u16, value: Expr) {
    out.push(Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    });
}

fn set(out: &mut Vec<Stmt>, position: u16, (significand, top): Extended) {
    assign(out, st(position, false), significand);
    assign(out, st(position, true), top);
}

/// Copies the registers at `positions` aside, so that writing the stack
/// does not change what they give.
fn hold(out: &mut Vec<Stmt>, positions: &[u16]) {
    for (index, position) in positions.iter().enumerate() {
        let (significand, top) = slot(*position);
        let index = index as u16;
        assign(out, X86_HELD + 2 * index, significand);
        assign(out, X86_HELD + 2 * index + 1, top);
    }
}

/// Pushes `value`, which may read the registers as they were, on the `live`
/// values there. A value from memory or a constant goes straight to the top,
/// so that what reads the stack sees the load itself.
fn push(out: &mut Vec<Stmt>, live: u16, value: Extended) {
    let x87 = st(0, false)..st(8, false);
    let value = if matches!(&value.0, Expr::Reg { index, .. } if x87.contains(index)) {
        assign(out, X86_HELD, value.0);
        assign(out, X86_HELD + 1, value.1);
        held(0)
    } else {
        value
    };
    for position in (1..=live.min(7)).rev() {
        set(out, position, slot(position - 1));
    }
    set(out, 0, value);
}

/// Pops the top of the `live` values; the register left past the others is
/// empty.
fn pop(out: &mut Vec<Stmt>, live: u16) {
    let last = live.max(1) - 1;
    for position in 0..last {
        set(out, position, slot(position + 1));
    }
    let empty = || Expr::apply(Operation::Undefined, Vec::new());
    set(out, last, (empty(), empty()));
}

/// The value `fld` pushes: a register's, the extended value memory holds, or
/// the single or double memory holds, which the extended format holds exactly.
fn loaded(lifter: &mut Lifter, instruction: &Instruction) -> Option<Extended> {
    match instruction.op0_kind() {
        OpKind::Register => position(instruction.op0_register()).map(slot),
        OpKind::Memory => {
            let address = memory_address(instruction)?;
            let Some(precision) = narrower(instruction) else {
                return (instruction.memory_size() == MemorySize::Float80).then(|| memory(address));
            };
            assign(
                &mut lifter.out.stmts,
                X86_HELD,
                Expr::Load {
                    addr: Box::new(address),
                    width: precision.bits() / 8,
                    signed: false,
                },
            );
            Some(widened(precision, &Expr::reg(X86_HELD, precision.bits())))
        }
        _ => None,
    }
}

/// The precision of the single or double in memory that `instruction` names.
fn narrower(instruction: &Instruction) -> Option<Precision> {
    match instruction.memory_size() {
        MemorySize::Float32 => Some(Precision::Single),
        MemorySize::Float64 => Some(Precision::Double),
        _ => None,
    }
}

fn memory(address: Expr) -> Extended {
    let load = |offset: u64, width: u8| Expr::Load {
        addr: Box::new(Expr::bin(
            vlk_ir::ir::BinOp::Add,
            address.clone(),
            Expr::constant(offset),
        )),
        width,
        signed: false,
    };
    (load(0, 8), load(8, 2))
}

/// Stores the top of the stack where `fst` or `fstp` does: in a register, as
/// ten bytes of memory, or rounded to a single or double.
fn stored(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let (significand, top) = slot(0);
    if instruction.op0_kind() == OpKind::Register {
        let target = position(instruction.op0_register())?;
        set(&mut lifter.out.stmts, target, (significand, top));
        return Some(());
    }
    let address = memory_address(instruction)?;
    let stores = match narrower(instruction) {
        Some(_) if lifter.x87.rounding_set => return None,
        Some(precision) => vec![(
            0,
            Expr::apply(Operation::RoundExtended(precision), vec![significand, top]),
            precision.bits() / 8,
        )],
        None if instruction.memory_size() == MemorySize::Float80 => {
            vec![(0, significand, 8), (8, top, 2)]
        }
        None => return None,
    };
    lifter.out.preserve(Write::Memory);
    for (offset, value, width) in stores {
        lifter.out.stmts.push(Stmt::Store {
            addr: Expr::bin(
                vlk_ir::ir::BinOp::Add,
                address.clone(),
                Expr::constant(offset),
            ),
            value,
            width,
            at: None,
        });
    }
    Some(())
}

/// An x87 instruction left unmodeled, with the registers it may write: one
/// that pushes or pops moves every value on the stack.
fn unmodeled(lifter: &mut Lifter, instruction: &Instruction, live: u16) {
    let mut writes = super::written_registers(&mut lifter.info, instruction);
    let moved = instruction.fpu_stack_increment_info();
    let positions: Vec<u16> = if matches!(
        instruction.mnemonic(),
        Mnemonic::Fincstp | Mnemonic::Fdecstp
    ) || moved.writes_top() && moved.increment() == 0
    {
        (0..8).collect()
    } else if moved.increment() != 0 {
        let after = i32::from(live) - moved.increment();
        (0..live.max(after.clamp(0, 8) as u16)).collect()
    } else {
        lifter
            .info
            .info(instruction)
            .used_registers()
            .iter()
            .filter(|used| !matches!(used.access(), OpAccess::Read | OpAccess::CondRead))
            .filter_map(|used| position(used.register()))
            .collect()
    };
    writes.extend(
        positions
            .into_iter()
            .flat_map(|position| [st(position, false), st(position, true)]),
    );
    lifter.out.stmts.push(Stmt::Unsupported {
        at: None,
        text: format!("{:?} at 0x{:x}", instruction.mnemonic(), instruction.ip()),
        writes: Some(writes),
    });
}

/// Adds `call`, and after it a note where the code takes a value off the
/// register stack that the call left there: nothing says yet which.
pub(super) fn call_leaving_results(lifter: &mut Lifter, instruction: &Instruction, call: Stmt) {
    lifter.out.stmts.push(call);
    let results = lifter
        .x87
        .depths
        .as_ref()
        .and_then(|depths| depths.before(instruction.next_ip()))
        .unwrap_or(0);
    if results != 0 {
        lifter.out.stmts.push(Stmt::Unsupported {
            at: None,
            text: format!("x87 result of the call at 0x{:x}", instruction.ip()),
            writes: Some(
                (0..u16::from(results))
                    .flat_map(|position| [st(position, false), st(position, true)])
                    .collect(),
            ),
        });
    }
}

/// Whether `stmt` is the note of a call that left one value.
pub(in crate::lift) fn unknown_result(stmt: &Stmt) -> bool {
    matches!(stmt, Stmt::Unsupported { writes: Some(writes), .. }
        if *writes == [st(0, false), st(0, true)])
}

/// The statements that leave the float a call returned on the register stack,
/// which the caller has empty.
pub(in crate::lift) fn returned_float(precision: Precision) -> Vec<Stmt> {
    let mut out = Vec::new();
    let value = Expr::reg(X87_RESULT, precision.bits());
    set(&mut out, 0, widened(precision, &value));
    out
}

/// What a function returns that leaves a float on the register stack.
pub(crate) fn float_result(precision: Precision) -> Expr {
    let (significand, top) = slot(0);
    Expr::apply(Operation::RoundExtended(precision), vec![significand, top])
}

/// What a function returns that leaves a `long double` there, in the words of
/// `bits` bits it fills in memory.
pub(crate) fn long_double_result(bits: u8) -> Expr {
    let (significand, top) = slot(0);
    let words = if bits == 32 {
        let high = Expr::bin(BinOp::Shr, significand.clone(), Expr::constant(32));
        let low = Expr::bin(BinOp::And, significand, Expr::constant(0xffff_ffff));
        vec![low, high, top]
    } else {
        vec![significand, top]
    };
    Expr::apply(Operation::LongDouble(words.len() as u8), words)
}

/// Drops what is written on the register stack and never read. An unmodeled
/// instruction is printed as a note that names no value, so what only one of
/// those reads goes too; a load from memory other than the frame stays.
pub(crate) fn drop_unread(blocks: &mut [Block]) {
    let slot = |register: u16| {
        (st(0, false)..X87_RESULT).contains(&register)
            || (X86_HELD..X86_HELD + 4).contains(&register)
    };
    let mut live_in: Vec<FxHashSet<u16>> = vec![FxHashSet::default(); blocks.len()];
    let written = |stmt: &Stmt| matches!(stmt, Stmt::Assign { dest, .. } if slot(dest.index));
    let mut stmts = blocks.iter().flat_map(|block| &block.stmts);
    if !stmts.clone().any(written)
        || stmts.any(|stmt| {
            matches!(
                stmt,
                Stmt::BrIndirect { .. } | Stmt::Br { target: None, .. }
            )
        })
    {
        return;
    }
    let fp = vlk_arch::arch::frame_pointer(Isa::X86_64);
    let mut set = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match stmt {
            Stmt::Assign { dest, value, .. } if dest.index == fp => Some(value),
            _ => None,
        })
        // The caller's value put back.
        .filter(|value| !matches!(value, Expr::Load { .. }))
        .peekable();
    let frame_pointer = set.peek().is_some()
        && set.all(|value| {
            let mut reads = FxHashSet::default();
            vlk_ir::ir::visit::expr_reads(value, &mut reads);
            reads.contains(&RSP)
        });
    let outside = |value: &Expr| {
        reads_outside_frame(value, RSP) && (!frame_pointer || reads_outside_frame(value, fp))
    };
    let step = |stmt: &Stmt, live: &mut FxHashSet<u16>| {
        let mut read = true;
        if let Stmt::Assign { dest, value, .. } = stmt {
            read = !slot(dest.index) || live.contains(&dest.index) || outside(value);
        }
        if !read {
            return false;
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            live.remove(&register);
        });
        for operand in stmt.operands() {
            let mut reads = FxHashSet::default();
            vlk_ir::ir::visit::expr_reads(operand, &mut reads);
            live.extend(reads.into_iter().filter(|register| slot(*register)));
        }
        true
    };
    let successors = vlk_ir::ir::cfg::block_successors(blocks);
    let after = |index: usize, live_in: &[FxHashSet<u16>]| -> FxHashSet<u16> {
        successors[index]
            .iter()
            .flat_map(|next| live_in[*next].iter().copied())
            .collect()
    };
    loop {
        let mut changed = false;
        for (index, block) in blocks.iter().enumerate().rev() {
            let mut live = after(index, &live_in);
            for stmt in block.stmts.iter().rev() {
                step(stmt, &mut live);
            }
            changed |= live != live_in[index];
            live_in[index] = live;
        }
        if !changed {
            break;
        }
    }
    for (index, block) in blocks.iter_mut().enumerate() {
        let mut live = after(index, &live_in);
        let mut kept: Vec<Stmt> = std::mem::take(&mut block.stmts)
            .into_iter()
            .rev()
            .filter(|stmt| step(stmt, &mut live))
            .collect();
        kept.reverse();
        block.stmts = kept;
    }
}
