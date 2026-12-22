//! The x87 instructions that move values on the register stack and between it
//! and memory, compute, compare and convert: each register holds the 80-bit
//! extended format, its 64-bit significand in one slot and its sign and
//! exponent in the next. The others are left unmodeled, with the registers
//! they may write, as is one that rounds in a way not known here.

mod control;
mod depth;

use super::{
    Decoded, Expr, Instruction, Lifter, Mnemonic, OpKind, Register, Stmt, Write, memory_address,
};
use control::Modes;
pub(super) use control::SignificandBits;
use depth::Depths;
use iced_x86::{ConditionCode, CpuidFeature, FlowControl, MemorySize, OpAccess};
use rustc_hash::FxHashSet;
use vlk_arch::arch::x86::{RSP, X87_RESULT, X87_STATUS, st};
use vlk_base::target::Isa;
use vlk_ir::ir::temporaries::X86_HELD;
use vlk_ir::ir::{BinOp, Block, ExtendedArithmetic, ExtendedOp, Operation, RegRef, Rounding};
use vlk_loader::loader::X87Precision;
use vlk_types::types::Precision;

use crate::passes::frame::reads_outside_frame;

/// An extended value: its significand, then its sign and exponent.
type Extended = (Expr, Expr);

/// What the whole function tells of its x87 instructions.
#[derive(Default)]
pub(super) struct Stack {
    depths: Option<Depths>,
    modes: Modes,
    /// Whether the function may hold values on the stack that a double does not.
    extended: bool,
    /// Whether the stack holds one value at every return: the function's
    /// result, as the ABIs leave it empty otherwise.
    returns_value: bool,
}

impl Stack {
    pub(super) fn of(
        decoded: &[Decoded<Instruction>],
        extra_targets: &FxHashSet<u64>,
        returns: &dyn Fn(u64) -> bool,
        target: &dyn Fn(&Instruction) -> Option<u64>,
        keeps_stack: &dyn Fn(&Instruction) -> bool,
    ) -> Self {
        if !decoded.iter().any(|decoded| is_x87(&decoded.instruction)) {
            return Self::default();
        }
        let depths = Depths::find(decoded, extra_targets, target, returns);
        let mut held = decoded
            .iter()
            .filter(|decoded| decoded.instruction.flow_control() == FlowControl::Return)
            .map(|decoded| depths.as_ref()?.before(decoded.pc))
            .peekable();
        let returns_value = held.peek().is_some() && held.all(|held| held == Some(1));
        Self {
            depths,
            returns_value,
            extended: decoded
                .iter()
                .any(|decoded| loads_extended(&decoded.instruction)),
            modes: Modes::find(decoded, extra_targets, target, keeps_stack),
        }
    }

    /// What a return gives the caller there, in words of `bits` bits.
    pub(super) fn returned(&self, bits: u8) -> Option<Expr> {
        self.returns_value.then(|| long_double_result(bits))
    }

    fn rounding(&self, instruction: &Instruction) -> Option<Rounding> {
        self.modes.before(instruction.ip()).rounding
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

/// Whether `instruction` puts a value on the stack that may need more bits than a
/// double has.
fn loads_extended(instruction: &Instruction) -> bool {
    match instruction.mnemonic() {
        Mnemonic::Fld => instruction.memory_size() == MemorySize::Float80,
        Mnemonic::Fild => instruction.memory_size() == MemorySize::Int64,
        Mnemonic::Fldpi
        | Mnemonic::Fldl2t
        | Mnemonic::Fldl2e
        | Mnemonic::Fldlg2
        | Mnemonic::Fldln2
        | Mnemonic::Fbld
        | Mnemonic::Frstor
        | Mnemonic::Fxrstor => true,
        _ => false,
    }
}

fn is_x87(instruction: &Instruction) -> bool {
    instruction.mnemonic() == Mnemonic::Fisttp
        || instruction.cpuid_features().iter().any(|feature| {
            matches!(
                feature,
                CpuidFeature::FPU | CpuidFeature::FPU287 | CpuidFeature::FPU387
            )
        })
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
        mnemonic if let Some(value) = named_constant(mnemonic) => {
            (lifter.x87.rounding(instruction) == Some(Rounding::NearestEven))
                .then(|| push(&mut lifter.out.stmts, live, value))
        }
        Mnemonic::Fild => loaded_integer(lifter, instruction, 0)
            .map(|value| push(&mut lifter.out.stmts, live, value)),
        Mnemonic::Fist | Mnemonic::Fistp | Mnemonic::Fisttp => stored_integer(lifter, instruction)
            .map(|()| {
                if instruction.mnemonic() != Mnemonic::Fist {
                    pop(&mut lifter.out.stmts, live);
                }
            }),
        Mnemonic::Fchs | Mnemonic::Fabs => {
            let (_, top) = slot(0);
            let (op, bits) = if instruction.mnemonic() == Mnemonic::Fchs {
                (BinOp::Xor, 0x8000)
            } else {
                (BinOp::And, 0x7fff)
            };
            let top = Expr::bin(op, top, Expr::constant(bits));
            assign(&mut lifter.out.stmts, st(0, true), top);
            Some(())
        }
        Mnemonic::Fsqrt => calculated(lifter, instruction, live),
        mnemonic if operation(mnemonic).is_some() => calculated(lifter, instruction, live),
        mnemonic if comparison(mnemonic).is_some() => compared(lifter, instruction, live),
        Mnemonic::Fnstcw => stored_control(lifter, instruction),
        Mnemonic::Fldcw => {
            // What it asks for is told of each instruction after it.
            let mode = lifter.x87.modes.before(instruction.next_ip());
            (mode.rounding.is_some() && mode.bits.is_some()).then_some(())
        }
        mnemonic if let Some(condition) = moved_when(mnemonic) => {
            position(instruction.op1_register()).and_then(|other| {
                let test = lifter.condition_test(condition);
                let (from, current) = (slot(other), slot(0));
                let significand = test.clone().select(from.0, current.0)?;
                let top = test.select(from.1, current.1)?;
                let (low, high) = held_registers(0);
                let out = &mut lifter.out.stmts;
                assign(out, low, significand);
                assign(out, high, top);
                set(out, 0, held(0));
                Some(())
            })
        }
        Mnemonic::Fnstsw => stored_status(lifter, instruction),
        Mnemonic::Fnop | Mnemonic::Wait => Some(()),
        _ => None,
    };
    if lifted.is_none() {
        unmodeled(lifter, instruction, live);
    }
    Some(())
}

/// When `fcmov` moves the other register to the top.
fn moved_when(mnemonic: Mnemonic) -> Option<ConditionCode> {
    Some(match mnemonic {
        Mnemonic::Fcmovb => ConditionCode::b,
        Mnemonic::Fcmove => ConditionCode::e,
        Mnemonic::Fcmovbe => ConditionCode::be,
        Mnemonic::Fcmovu => ConditionCode::p,
        Mnemonic::Fcmovnb => ConditionCode::ae,
        Mnemonic::Fcmovne => ConditionCode::ne,
        Mnemonic::Fcmovnbe => ConditionCode::a,
        Mnemonic::Fcmovnu => ConditionCode::np,
        _ => return None,
    })
}

/// The constants that have an instruction, rounded to nearest.
fn named_constant(mnemonic: Mnemonic) -> Option<Extended> {
    let (significand, exponent) = match mnemonic {
        Mnemonic::Fldpi => (0xc90f_daa2_2168_c235, 0x4000),
        Mnemonic::Fldl2t => (0xd49a_784b_cd1b_8afe, 0x4000),
        Mnemonic::Fldl2e => (0xb8aa_3b29_5c17_f0bc, 0x3fff),
        Mnemonic::Fldlg2 => (0x9a20_9a84_fbcf_f799, 0x3ffd),
        Mnemonic::Fldln2 => (0xb172_17f7_d1cf_79ac, 0x3ffe),
        _ => return None,
    };
    Some(constant(significand, exponent))
}

/// The signed integer in memory at `instruction`'s operand, loaded aside to the
/// held pair `at`, as an extended value.
fn loaded_integer(lifter: &mut Lifter, instruction: &Instruction, at: u16) -> Option<Extended> {
    let width = match instruction.memory_size() {
        MemorySize::Int16 => 2,
        MemorySize::Int32 => 4,
        MemorySize::Int64 => 8,
        _ => return None,
    };
    let load = Expr::Load {
        addr: Box::new(memory_address(instruction)?),
        width,
        signed: width < 8,
    };
    let (register, _) = held_registers(at);
    if width == 8 {
        assign(&mut lifter.out.stmts, register, load);
        let of = |op| Expr::apply(Operation::Extended(op), vec![Expr::reg(register, 64)]);
        return Some((
            of(ExtendedOp::IntegerSignificand),
            of(ExtendedOp::IntegerTop),
        ));
    }
    // A double holds every such integer.
    let double = Operation::IntToFloat {
        signed: true,
        bits: 32,
        to: Precision::Double,
    };
    assign(
        &mut lifter.out.stmts,
        register,
        Expr::apply(double, vec![load]),
    );
    Some(widened(Precision::Double, &Expr::reg(register, 64)))
}

fn stored_integer(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let bits = match instruction.memory_size() {
        MemorySize::Int16 => 16,
        MemorySize::Int32 => 32,
        MemorySize::Int64 => 64,
        _ => return None,
    };
    let rounding = if instruction.mnemonic() == Mnemonic::Fisttp {
        Rounding::TowardZero
    } else {
        lifter.x87.rounding(instruction)?
    };
    let (significand, top) = slot(0);
    let value = Expr::apply(
        Operation::Extended(ExtendedOp::ToInteger { bits, rounding }),
        vec![significand, top],
    );
    store(lifter, memory_address(instruction)?, value, bits / 8);
    Some(())
}

fn store(lifter: &mut Lifter, addr: Expr, value: Expr, width: u8) {
    lifter.out.preserve(Write::Memory);
    lifter.out.stmts.push(Stmt::Store {
        addr,
        value,
        width,
        at: None,
    });
}

/// What `mnemonic` computes, and whether of its operands in reverse.
fn operation(mnemonic: Mnemonic) -> Option<(ExtendedArithmetic, bool)> {
    Some(match mnemonic {
        Mnemonic::Fadd | Mnemonic::Faddp | Mnemonic::Fiadd => (ExtendedArithmetic::Add, false),
        Mnemonic::Fmul | Mnemonic::Fmulp | Mnemonic::Fimul => (ExtendedArithmetic::Mul, false),
        Mnemonic::Fsub | Mnemonic::Fsubp | Mnemonic::Fisub => (ExtendedArithmetic::Sub, false),
        Mnemonic::Fsubr | Mnemonic::Fsubrp | Mnemonic::Fisubr => (ExtendedArithmetic::Sub, true),
        Mnemonic::Fdiv | Mnemonic::Fdivp | Mnemonic::Fidiv => (ExtendedArithmetic::Div, false),
        Mnemonic::Fdivr | Mnemonic::Fdivrp | Mnemonic::Fidivr => (ExtendedArithmetic::Div, true),
        _ => return None,
    })
}

/// The arithmetic instructions where the result rounds to nearest: with all bits
/// of the significand, or with a double's where the operands are doubles. The
/// latter are operations on doubles but for results outside a double's range.
fn calculated(lifter: &mut Lifter, instruction: &Instruction, live: u16) -> Option<()> {
    let mode = lifter.x87.modes.before(instruction.ip());
    if mode.rounding != Some(Rounding::NearestEven) {
        return None;
    }
    let precision = lifter.x87_precision(mode.bits?)?;
    if precision == X87Precision::Double && lifter.x87.extended {
        return None;
    }
    let (op, target, args) = if instruction.mnemonic() == Mnemonic::Fsqrt {
        let (significand, top) = slot(0);
        (ExtendedArithmetic::Sqrt, 0, vec![significand, top])
    } else {
        let (op, reversed) = operation(instruction.mnemonic())?;
        let (target, other) = if instruction.op0_kind() == OpKind::Register {
            (
                position(instruction.op0_register())?,
                slot(position(instruction.op1_register())?),
            )
        } else {
            (0, operand(lifter, instruction, 0)?)
        };
        let (a, b) = if reversed {
            (other, slot(target))
        } else {
            (slot(target), other)
        };
        (op, target, vec![a.0, a.1, b.0, b.1])
    };
    // Both halves are computed before either is written.
    let (low, high) = held_registers(1);
    let out = &mut lifter.out.stmts;
    match precision {
        X87Precision::Extended => {
            let of = |op| Expr::apply(Operation::Extended(op), args.clone());
            assign(out, low, of(ExtendedOp::Significand(op)));
            assign(out, high, of(ExtendedOp::Top(op)));
            set(out, target, held(1));
        }
        X87Precision::Double => {
            let doubles = args
                .chunks(2)
                .map(|pair| Expr::apply(Operation::RoundExtended(Precision::Double), pair.to_vec()))
                .collect();
            let op = match op {
                ExtendedArithmetic::Add => Operation::FloatAdd(Precision::Double),
                ExtendedArithmetic::Sub => Operation::FloatSub(Precision::Double),
                ExtendedArithmetic::Mul => Operation::FloatMul(Precision::Double),
                ExtendedArithmetic::Div => Operation::FloatDiv(Precision::Double),
                ExtendedArithmetic::Sqrt => Operation::FloatSqrt(Precision::Double),
            };
            assign(out, low, Expr::apply(op, doubles));
            set(out, target, widened(Precision::Double, &Expr::reg(low, 64)));
        }
    }
    if instruction.fpu_stack_increment_info().increment() > 0 {
        pop(out, live);
    }
    Some(())
}

/// The float or integer in memory at `instruction`'s operand, loaded aside to
/// the held pair `at`.
fn operand(lifter: &mut Lifter, instruction: &Instruction, at: u16) -> Option<Extended> {
    if instruction.op0_kind() != OpKind::Memory {
        return None;
    }
    match narrower(instruction) {
        Some(precision) => {
            let address = memory_address(instruction)?;
            Some(loaded_float(lifter, address, precision, at))
        }
        None => loaded_integer(lifter, instruction, at),
    }
}

/// How many values `mnemonic`, a comparison, takes off the stack.
fn comparison(mnemonic: Mnemonic) -> Option<u8> {
    Some(match mnemonic {
        Mnemonic::Fcom
        | Mnemonic::Fucom
        | Mnemonic::Ficom
        | Mnemonic::Ftst
        | Mnemonic::Fcomi
        | Mnemonic::Fucomi => 0,
        Mnemonic::Fcomp
        | Mnemonic::Fucomp
        | Mnemonic::Ficomp
        | Mnemonic::Fcomip
        | Mnemonic::Fucomip => 1,
        Mnemonic::Fcompp | Mnemonic::Fucompp => 2,
        _ => return None,
    })
}

fn compared(lifter: &mut Lifter, instruction: &Instruction, live: u16) -> Option<()> {
    let pops = comparison(instruction.mnemonic())?;
    let other = match instruction.mnemonic() {
        Mnemonic::Ftst => constant(0, 0),
        _ if instruction.op_count() == 0 => slot(1),
        _ if instruction.op0_kind() == OpKind::Memory => operand(lifter, instruction, 0)?,
        _ => slot(position(
            instruction.op_register(instruction.op_count() - 1),
        )?),
    };
    let (significand, top) = slot(0);
    let relation = Expr::apply(
        Operation::Extended(ExtendedOp::Relation),
        vec![significand, top, other.0, other.1],
    );
    lifter.out.preserve(Write::Register(X87_STATUS, None));
    assign(&mut lifter.out.stmts, X87_STATUS, relation);
    if matches!(
        instruction.mnemonic(),
        Mnemonic::Fcomi | Mnemonic::Fcomip | Mnemonic::Fucomi | Mnemonic::Fucomip
    ) {
        // C0, C2 and C3 lie over the carry, parity and zero flags.
        let byte = Expr::bin(BinOp::Shr, Expr::reg(X87_STATUS, 64), Expr::constant(8));
        lifter.set_flags(super::Flags::stored(byte, Some(Expr::constant(0))));
    }
    for popped in 0..u16::from(pops) {
        pop(&mut lifter.out.stmts, live.saturating_sub(popped));
    }
    Some(())
}

/// Stores the control word.
fn stored_control(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let address = memory_address(instruction)?;
    let word = read_word(lifter, false);
    store(lifter, address, word, 2);
    Some(())
}

/// Stores the status word: the last comparison, and what else the unit holds.
fn stored_status(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let compared = vlk_ir::ir::RELATIONS[3];
    let others = Expr::constant(0xffff & !compared);
    let word = Expr::bin(BinOp::And, read_word(lifter, true), others);
    let value = Expr::bin(BinOp::Or, Expr::reg(X87_STATUS, 64), word);
    if instruction.op0_kind() == OpKind::Memory {
        let address = memory_address(instruction)?;
        store(lifter, address, value, 2);
    } else {
        super::write_destination(lifter, instruction, value);
    }
    Some(())
}

fn read_word(lifter: &mut Lifter, status: bool) -> Expr {
    let output = super::machine::OUTPUT;
    lifter
        .out
        .preserve(crate::lift::Write::Register(output, None));
    lifter.out.stmts.push(Stmt::Machine {
        at: None,
        instruction: vlk_ir::ir::MachineInstruction::X87Word { status },
        inputs: Vec::new(),
        outputs: vec![vlk_ir::ir::RegRef {
            index: output,
            width: 64,
        }],
    });
    Expr::reg(output, 64)
}

fn empty() -> Expr {
    Expr::apply(Operation::Undefined, Vec::new())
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

fn held_registers(index: u16) -> (u16, u16) {
    (X86_HELD + 2 * index, X86_HELD + 2 * index + 1)
}

fn held(index: u16) -> Extended {
    let (significand, top) = held_registers(index);
    (Expr::reg(significand, 64), Expr::reg(top, 64))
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
            Some(loaded_float(lifter, address, precision, 0))
        }
        _ => None,
    }
}

fn loaded_float(lifter: &mut Lifter, address: Expr, precision: Precision, at: u16) -> Extended {
    let (register, _) = held_registers(at);
    assign(
        &mut lifter.out.stmts,
        register,
        Expr::Load {
            addr: Box::new(address),
            width: precision.bits() / 8,
            signed: false,
        },
    );
    widened(precision, &Expr::reg(register, precision.bits()))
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
        Some(_) if lifter.x87.rounding(instruction) != Some(Rounding::NearestEven) => {
            return None;
        }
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
    lifter.out.preserve(Write::Register(X87_STATUS, None));
    writes.push(X87_STATUS);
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
pub(crate) fn unknown_result(stmt: &Stmt) -> bool {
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
