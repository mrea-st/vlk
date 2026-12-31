//! The x87 instructions that move values on the register stack and between it
//! and memory, compute, compare and convert: each register holds the 80-bit
//! extended format, its 64-bit significand in one slot and its sign and
//! exponent in the next. The others are left unmodeled, with the registers
//! they may write, as is one that rounds in a way not known here.

mod control;
mod depth;

use super::{
    Decoded, Expr, Instruction, Lifter, Mnemonic, OpKind, Register, Stmt, StmtKind, Write,
    memory_address,
};
use control::Modes;
pub(super) use control::SignificandBits;
use depth::Depths;
use iced_x86::{ConditionCode, CpuidFeature, FlowControl, MemorySize, OpAccess};
use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::x86::{X87_RESULT, X87_STATUS, st};
use vlk_ir::ir::temporaries::X86_HELD;
use vlk_ir::ir::x86::{Plain, System};
use vlk_ir::ir::{
    Approximated, BinOp, CallOutput, Cond, ExtendedArithmetic, ExtendedOp, Operation, RegRef,
    Rounding,
};
use vlk_loader::loader::X87Precision;
use vlk_types::types::Precision;

/// An extended value: its significand, then its sign and exponent.
type Extended = (Expr, Expr);

/// What the whole function tells of its x87 instructions.
#[derive(Default)]
pub(super) struct Stack {
    depths: Depths,
    modes: Modes,
    /// Whether the function may hold values on the stack that a double does not.
    extended: bool,
    /// Whether the stack holds one value at every return: the function's
    /// result, as the ABIs leave it empty otherwise.
    returns_value: bool,
    remainders: Remainders,
}

/// Where C1 of the status word tells of a remainder or of the sign of a value examined.
#[derive(Default)]
struct Remainders {
    /// Whether the function computes or examines any.
    any: bool,
    /// The instructions with nothing but a wait between them and that one on the only way
    /// there: C1, which most x87 instructions clear, is still its.
    after: FxHashSet<u64>,
}

impl Remainders {
    fn find(
        decoded: &[Decoded<Instruction>],
        extra_targets: &FxHashSet<u64>,
        target: &dyn Fn(&Instruction) -> Option<u64>,
    ) -> Self {
        let computes = |decoded: &Decoded<Instruction>| {
            matches!(
                decoded.instruction.mnemonic(),
                Mnemonic::Fprem | Mnemonic::Fprem1 | Mnemonic::Fxam
            )
        };
        if !decoded.iter().any(computes) {
            return Self::default();
        }
        let targets: FxHashSet<u64> = decoded
            .iter()
            .filter_map(|decoded| target(&decoded.instruction))
            .chain(extra_targets.iter().copied())
            .collect();
        let mut after = FxHashSet::default();
        let mut next = None;
        for decoded in decoded {
            let follows = next == Some(decoded.pc) && !targets.contains(&decoded.pc);
            if follows {
                after.insert(decoded.pc);
            }
            let waits = follows && decoded.instruction.mnemonic() == Mnemonic::Wait;
            next = (computes(decoded) || waits).then_some(decoded.next);
        }
        Self { any: true, after }
    }
}

impl Stack {
    pub(super) fn of(
        decoded: &[Decoded<Instruction>],
        extra_targets: &FxHashSet<u64>,
        returns: &dyn Fn(u64) -> bool,
        target: &dyn Fn(&Instruction) -> Option<u64>,
        keeps_stack: &dyn Fn(&Instruction) -> bool,
    ) -> Self {
        if !decoded
            .iter()
            .any(|decoded| is_x87(&decoded.instruction) || is_multimedia(&decoded.instruction))
        {
            return Self::default();
        }
        let depths = Depths::find(decoded, extra_targets, target, returns);
        let mut held = decoded
            .iter()
            .filter(|decoded| decoded.instruction.flow_control() == FlowControl::Return)
            .map(|decoded| depths.before(decoded.pc))
            .peekable();
        let returns_value = held.peek().is_some() && held.all(|held| held == Some(1));
        Self {
            depths,
            returns_value,
            extended: decoded
                .iter()
                .any(|decoded| loads_extended(&decoded.instruction)),
            modes: Modes::find(decoded, extra_targets, target, keeps_stack),
            remainders: Remainders::find(decoded, extra_targets, target),
        }
    }

    /// What a return gives the caller there.
    pub(super) fn returned(&self) -> Option<Expr> {
        self.returns_value.then(long_double_result)
    }

    fn rounding(&self, instruction: &Instruction) -> Option<Rounding> {
        self.modes.before(instruction.ip()).rounding
    }

    /// How many registers from the top may hold a value before the
    /// instruction at `address`: all, where the depth is not known.
    fn live(&self, address: u64) -> u16 {
        self.depths.before(address).map_or(8, u16::from)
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
        | Mnemonic::Fbld => true,
        other => restores_registers(other),
    }
}

/// Whether the instruction loads all of the x87 state from memory.
fn restores_registers(mnemonic: Mnemonic) -> bool {
    matches!(
        mnemonic,
        Mnemonic::Frstor
            | Mnemonic::Fxrstor
            | Mnemonic::Fxrstor64
            | Mnemonic::Xrstor
            | Mnemonic::Xrstor64
    )
}

/// Whether the instruction works on multimedia registers, which are the significands of
/// the x87 ones: it makes register 0 the top of the stack.
pub(super) fn is_multimedia(instruction: &Instruction) -> bool {
    (0..instruction.op_count()).any(|operand| {
        instruction.op_kind(operand) == OpKind::Register && instruction.op_register(operand).is_mm()
    })
}

pub(super) fn is_x87(instruction: &Instruction) -> bool {
    instruction.mnemonic() == Mnemonic::Fisttp
        || instruction.cpuid_features().iter().any(|feature| {
            matches!(
                feature,
                CpuidFeature::FPU | CpuidFeature::FPU287 | CpuidFeature::FPU387
            )
        })
}

impl Lifter<'_> {
    /// Whether the registers of the stack stand where `instruction` works on them as
    /// multimedia registers; a value on the stack leaves open which is its top.
    pub(super) fn multimedia_in_place(&self, instruction: &Instruction) -> bool {
        self.x87.depths.at_first(instruction.ip())
    }
}

/// The registers an instruction on multimedia registers may write that is not modeled.
pub(super) fn multimedia_writes(
    lifter: &mut Lifter,
    instruction: &Instruction,
) -> Vec<RegisterIndex> {
    let first = lifter.x87.depths.at_first(instruction.ip());
    let written = lifter
        .info
        .info(instruction)
        .used_registers()
        .iter()
        .filter(|used| !matches!(used.access(), OpAccess::Read | OpAccess::CondRead))
        .filter(|used| used.register().is_mm())
        .map(|used| used.register().number() as u16)
        .collect::<Vec<_>>();
    // Another top gives every position another register.
    let positions = if first { written } else { (0..8).collect() };
    positions
        .into_iter()
        .flat_map(|position| [st(position, false), st(position, true)])
        .chain([X87_STATUS])
        .collect()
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
            let top = Expr::bin(op, top, Expr::number(bits));
            assign(&mut lifter.out.stmts, st(0, true), top);
            Some(())
        }
        Mnemonic::Fsqrt => calculated(lifter, instruction, live),
        // The precision the control word asks for says nothing of these.
        Mnemonic::Frndint => lifter.x87.rounding(instruction).map(|rounding| {
            let op = ExtendedArithmetic::Round(rounding);
            replace_top(&mut lifter.out.stmts, op);
        }),
        Mnemonic::Fscale => (lifter.x87.rounding(instruction) == Some(Rounding::NearestEven))
            .then(|| replace_top(&mut lifter.out.stmts, ExtendedArithmetic::Scale)),
        Mnemonic::Fprem | Mnemonic::Fprem1 => {
            let nearest = instruction.mnemonic() == Mnemonic::Fprem1;
            let ((a, a_top), (b, b_top)) = (slot(0), slot(1));
            let status = Expr::apply(
                Operation::Extended(ExtendedOp::RemainderStatus { nearest }),
                vec![a, a_top, b, b_top],
            );
            set_status(lifter, status);
            let op = ExtendedArithmetic::PartialRemainder { nearest };
            replace_top(&mut lifter.out.stmts, op);
            Some(())
        }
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
        // Of an empty register it tells that, and which are empty is not known everywhere.
        Mnemonic::Fxam => match lifter.x87.depths.before(instruction.ip()) {
            Some(1..) => {
                let value = Vec::from(<[Expr; 2]>::from(slot(0)));
                let class = Expr::apply(Operation::Extended(ExtendedOp::Class), value);
                set_status(lifter, class);
                Some(())
            }
            _ => None,
        },
        Mnemonic::Fninit => {
            plain(lifter, Plain::ResetFloats);
            set_status(lifter, Expr::number(0));
            for position in 0..8 {
                set(&mut lifter.out.stmts, position, (empty(), empty()));
            }
            Some(())
        }
        Mnemonic::Fnclex => {
            plain(lifter, Plain::ClearFloatExceptions);
            Some(())
        }
        Mnemonic::Ffree => position(instruction.op0_register()).map(|freed| {
            set(&mut lifter.out.stmts, freed, (empty(), empty()));
        }),
        // These two move the top without a value: every register takes another place.
        Mnemonic::Fincstp => {
            let out = &mut lifter.out.stmts;
            hold(out, &[0]);
            for position in 0..7 {
                set(out, position, slot(position + 1));
            }
            set(out, 7, held(0));
            Some(())
        }
        Mnemonic::Fdecstp => {
            let out = &mut lifter.out.stmts;
            hold(out, &[7]);
            for position in (1..8).rev() {
                set(out, position, slot(position - 1));
            }
            set(out, 0, held(0));
            Some(())
        }
        Mnemonic::Fxtract => {
            let out = &mut lifter.out.stmts;
            let of = |op| parts(op, slot(0));
            let (exponent, fraction) = (
                of(ExtendedArithmetic::Exponent),
                of(ExtendedArithmetic::Fraction),
            );
            set_held(out, 0, exponent);
            set_held(out, 1, fraction);
            set(out, 0, held(0));
            push(out, live, held(1));
            Some(())
        }
        Mnemonic::Fbld => loaded_decimal(lifter, instruction)
            .map(|value| push(&mut lifter.out.stmts, live, value)),
        Mnemonic::Fbstp => {
            stored_decimal(lifter, instruction).map(|()| pop(&mut lifter.out.stmts, live))
        }
        mnemonic if approximated(mnemonic).is_some() => approximate(lifter, instruction, live),
        Mnemonic::Fnop | Mnemonic::Wait => Some(()),
        _ => None,
    };
    if lifted.is_none() {
        unmodeled(lifter, instruction, live);
    }
    Some(())
}

/// Sets the top to what `op` makes of it and, where it takes two values, of the next.
fn replace_top(out: &mut Vec<Stmt>, op: ExtendedArithmetic) {
    let args: Vec<Expr> = (0..op.values() as u16)
        .flat_map(|position| <[Expr; 2]>::from(slot(position)))
        .collect();
    let of = |half| Expr::apply(Operation::Extended(half), args.clone());
    let (low, high) = held_registers(0);
    assign(out, low, of(ExtendedOp::Significand(op)));
    assign(out, high, of(ExtendedOp::Top(op)));
    set(out, 0, held(0));
}

/// Both halves of what `op` makes of `value`.
fn parts(op: ExtendedArithmetic, value: Extended) -> Extended {
    let args = Vec::from(<[Expr; 2]>::from(value));
    let of = |half| Expr::apply(Operation::Extended(half), args.clone());
    (of(ExtendedOp::Significand(op)), of(ExtendedOp::Top(op)))
}

/// The functions an instruction approximates: of the top, or of the next register and the
/// top.
fn approximated(mnemonic: Mnemonic) -> Option<&'static [Approximated]> {
    use Approximated::*;
    Some(match mnemonic {
        Mnemonic::Fsin => &[Sine],
        Mnemonic::Fcos => &[Cosine],
        Mnemonic::Fsincos => &[Sine, Cosine],
        Mnemonic::Fptan => &[Tangent],
        Mnemonic::Fpatan => &[ArcTangent],
        Mnemonic::Fyl2x => &[TimesLogarithm],
        Mnemonic::Fyl2xp1 => &[TimesLogarithmOfNext],
        Mnemonic::F2xm1 => &[PowerLessOne],
        _ => return None,
    })
}

fn approximate(lifter: &mut Lifter, instruction: &Instruction, live: u16) -> Option<()> {
    if lifter.x87.rounding(instruction)? != Rounding::NearestEven {
        return None;
    }
    let functions = approximated(instruction.mnemonic())?;
    let op = ExtendedArithmetic::Approximate(functions[0]);
    if op.values() == 2 {
        let args: Vec<Expr> = [slot(1), slot(0)]
            .into_iter()
            .flat_map(<[Expr; 2]>::from)
            .collect();
        let of = |half| Expr::apply(Operation::Extended(half), args.clone());
        let result = (of(ExtendedOp::Significand(op)), of(ExtendedOp::Top(op)));
        let out = &mut lifter.out.stmts;
        set_held(out, 0, result);
        set(out, 1, held(0));
        pop(out, live);
        return Some(());
    }
    if functions[0] == Approximated::PowerLessOne {
        replace_top(&mut lifter.out.stmts, op);
        return Some(());
    }
    // C2 says that the value is too large, and stays, with nothing pushed.
    let size = Expr::bin(BinOp::And, slot(0).1, Expr::number(0x7fff));
    let compared = |op, a: Extended, b: Extended| {
        Expr::apply(Operation::Extended(op), vec![a.0, a.1, b.0, b.1])
    };
    let limit = constant(1 << 63, 0x403e);
    let infinity = constant(1 << 63, 0x7fff);
    let finite = compared(ExtendedOp::Less, (slot(0).0, size.clone()), infinity);
    let large = compared(ExtendedOp::LessEqual, limit, (slot(0).0, size));
    let too_large = lifter.out.hold(Expr::bin(BinOp::And, large, finite));
    let choose = |large: Expr, else_: Expr| {
        Expr::select(
            Cond::Ne,
            64,
            too_large.clone(),
            Expr::number(0),
            large,
            else_,
        )
    };
    set_status(lifter, choose(Expr::number(0x400), Expr::number(0)));
    // `fptan` pushes a one, or the NaN that it gives for what has no tangent.
    let pushed = match instruction.mnemonic() {
        Mnemonic::Fsincos => Some(parts(
            ExtendedArithmetic::Approximate(Approximated::Cosine),
            slot(0),
        )),
        Mnemonic::Fptan => Some(tangent_one(slot(0))),
        _ => None,
    };
    let out = &mut lifter.out.stmts;
    let Some(pushed) = pushed else {
        replace_top(out, op);
        return Some(());
    };
    set_held(out, 0, parts(op, slot(0)));
    set_held(out, 1, pushed);
    // Where a value below is held, it is the next one when nothing is pushed.
    let either =
        |stays: Extended, moves: Extended| (choose(stays.0, moves.0), choose(stays.1, moves.1));
    for position in (2..=live.min(7)).rev() {
        let moved = slot(position - 1);
        let value = if position < live {
            either(slot(position), moved)
        } else {
            moved
        };
        set(out, position, value);
    }
    let below = if live > 1 {
        either(slot(1), held(0))
    } else {
        held(0)
    };
    set(out, 1, below);
    set(out, 0, held(1));
    Some(())
}

/// What `fptan` leaves on the top: one, but the value itself where it stays, and the NaN
/// it gives instead of a tangent.
fn tangent_one(value: Extended) -> Extended {
    let tangent = parts(
        ExtendedArithmetic::Approximate(Approximated::Tangent),
        value.clone(),
    );
    let (significand, top) = value;
    let size = Expr::bin(BinOp::And, top, Expr::number(0x7fff));
    let limit = constant(1 << 63, 0x403e);
    let small = Expr::apply(
        Operation::Extended(ExtendedOp::Less),
        vec![significand, size, limit.0, limit.1],
    );
    let small = |one: u64, other: Expr| {
        let zero = Expr::number(0);
        Expr::select(Cond::Ne, 64, small.clone(), zero, Expr::number(one), other)
    };
    (small(1 << 63, tangent.0), small(0x3fff, tangent.1))
}

/// The number of 18 decimal digits, each in four bits, and the sign above them.
fn loaded_decimal(lifter: &mut Lifter, instruction: &Instruction) -> Option<Extended> {
    let out = &mut lifter.out.stmts;
    set_held(out, 0, memory(memory_address(instruction)?));
    let (digits, top) = held(0);
    let number = |digits| Expr::apply(Operation::FromDecimal, vec![digits]);
    let first = Expr::bin(BinOp::And, top.clone(), Expr::number(0xff));
    let first = Expr::bin(BinOp::Mul, number(first), Expr::number(DIGITS_BELOW));
    let value = Expr::bin(BinOp::Add, first, number(digits));
    assign(out, held_registers(0).0, value);
    let of = |op| Expr::apply(Operation::Extended(op), vec![held(0).0]);
    let sign = Expr::bin(BinOp::And, top, Expr::number(0x8000));
    Some((
        of(ExtendedOp::IntegerSignificand),
        Expr::bin(BinOp::Or, of(ExtendedOp::IntegerTop), sign),
    ))
}

/// What the first two of the 18 digits count.
const DIGITS_BELOW: u64 = 10u64.pow(16);

fn stored_decimal(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let rounding = lifter.x87.rounding(instruction)?;
    let address = memory_address(instruction)?;
    let (significand, top) = slot(0);
    let sign = Expr::bin(BinOp::And, top.clone(), Expr::number(0x8000));
    let integer = ExtendedOp::ToInteger { bits: 64, rounding };
    let integer = Expr::apply(Operation::Extended(integer), vec![significand, top]);
    let integer = lifter.out.hold(integer);
    let zero = Expr::number(0);
    let negated = Expr::bin(BinOp::Sub, zero.clone(), integer.clone());
    let size = Expr::select(Cond::Lt, 64, integer.clone(), zero, negated, integer);
    let size = lifter.out.hold(size);
    let digits = |value| Expr::apply(Operation::ToDecimal, vec![value]);
    // More digits, and what is no number, give a pattern of its own.
    let fitting = |then, or: u64| {
        let limit = Expr::number(100 * DIGITS_BELOW);
        Expr::select(Cond::Cc, 64, size.clone(), limit, then, Expr::number(or))
    };
    let first = Expr::bin(BinOp::DivU, size.clone(), Expr::number(DIGITS_BELOW));
    let first = Expr::bin(BinOp::Or, digits(first), sign);
    let (low, high) = (
        fitting(digits(size.clone()), 0xc000 << 48),
        fitting(first, 0xffff),
    );
    let next = Expr::bin(BinOp::Add, address.clone(), Expr::number(8));
    lifter.out.store(address, low, 8);
    lifter.out.store(next, high, 2);
    Some(())
}

fn set_status(lifter: &mut Lifter, status: Expr) {
    lifter.out.preserve(Write::Register(X87_STATUS, None));
    assign(&mut lifter.out.stmts, X87_STATUS, status);
}

fn plain(lifter: &mut Lifter, instruction: Plain) {
    lifter.out.preserve(Write::Memory);
    lifter.out.stmts.push(Stmt::machine(
        vlk_ir::ir::MachineInstruction::X86System(System::Plain(instruction)),
        Vec::new(),
        Vec::new(),
    ));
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
fn loaded_integer(
    lifter: &mut Lifter,
    instruction: &Instruction,
    at: RegisterIndex,
) -> Option<Extended> {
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
    Some(widened(Precision::Double, &Expr::reg(register, 64), true))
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
    lifter
        .out
        .store(memory_address(instruction)?, value, bits / 8);
    Some(())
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
                ExtendedArithmetic::Round(_)
                | ExtendedArithmetic::Scale
                | ExtendedArithmetic::PartialRemainder { .. }
                | ExtendedArithmetic::Exponent
                | ExtendedArithmetic::Fraction
                | ExtendedArithmetic::Approximate(_) => {
                    unreachable!("no instruction the precision is told of")
                }
            };
            assign(out, low, Expr::apply(op, doubles));
            set(
                out,
                target,
                widened(Precision::Double, &Expr::reg(low, 64), true),
            );
        }
    }
    if instruction.fpu_stack_increment_info().increment() > 0 {
        pop(out, live);
    }
    Some(())
}

/// The float or integer in memory at `instruction`'s operand, loaded aside to
/// the held pair `at`.
fn operand(lifter: &mut Lifter, instruction: &Instruction, at: RegisterIndex) -> Option<Extended> {
    if instruction.op0_kind() != OpKind::Memory {
        return None;
    }
    match narrower(instruction) {
        Some(precision) => {
            let address = memory_address(instruction)?;
            // The instruction chooses between NaNs before it makes one quiet.
            Some(loaded_float(lifter, address, precision, at, false))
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
    if matches!(
        instruction.mnemonic(),
        Mnemonic::Fcomi | Mnemonic::Fcomip | Mnemonic::Fucomi | Mnemonic::Fucomip
    ) {
        // C0, C2 and C3 of the relation lie over the carry, parity and zero
        // flags. The status word keeps those of the last other comparison.
        let relation = lifter.out.hold(relation);
        let byte = Expr::bin(BinOp::Shr, relation, Expr::number(8));
        lifter.set_flags(super::Flags::stored(byte, Some(Expr::number(0))));
    } else {
        set_status(lifter, relation);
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
    lifter.out.store(address, word, 2);
    Some(())
}

/// Stores the status word: the condition bits known, and what else the unit holds.
fn stored_status(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let compared = vlk_ir::ir::RELATIONS[3];
    let remainders = &lifter.x87.remainders;
    let status = Expr::reg(X87_STATUS, 64);
    let (known, status) = if remainders.after.contains(&instruction.ip()) {
        (vlk_ir::ir::CONDITION_BITS, status)
    } else if remainders.any {
        let status = Expr::bin(BinOp::And, status, Expr::number(compared));
        (compared, status)
    } else {
        (compared, status)
    };
    let others = Expr::number(0xffff & !known);
    let word = Expr::bin(BinOp::And, read_word(lifter, true), others);
    let value = Expr::bin(BinOp::Or, status, word);
    if instruction.op0_kind() == OpKind::Memory {
        let address = memory_address(instruction)?;
        lifter.out.store(address, value, 2);
    } else {
        super::write_destination(lifter, instruction, value)?;
    }
    Some(())
}

fn read_word(lifter: &mut Lifter, status: bool) -> Expr {
    let output = super::machine::OUTPUT;
    lifter
        .out
        .preserve(crate::lift::Write::Register(output, None));
    lifter.out.stmts.push(Stmt::machine(
        vlk_ir::ir::MachineInstruction::X87Word { status },
        Vec::new(),
        vec![vlk_ir::ir::RegRef {
            index: output,
            width: 64,
        }],
    ));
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

fn widened(from: Precision, value: &Expr, quiet: bool) -> Extended {
    let of = |op| Expr::apply(op, vec![value.clone()]);
    (
        of(Operation::ExtendSignificand { from, quiet }),
        of(Operation::ExtendTop(from)),
    )
}

fn constant(significand: u64, top: u64) -> Extended {
    (Expr::number(significand), Expr::number(top))
}

fn held_registers(index: RegisterIndex) -> (RegisterIndex, RegisterIndex) {
    (X86_HELD + 2 * index, X86_HELD + 2 * index + 1)
}

fn held(index: RegisterIndex) -> Extended {
    let (significand, top) = held_registers(index);
    (Expr::reg(significand, 64), Expr::reg(top, 64))
}

fn set_held(out: &mut Vec<Stmt>, index: RegisterIndex, (significand, top): Extended) {
    let (low, high) = held_registers(index);
    assign(out, low, significand);
    assign(out, high, top);
}

fn assign(out: &mut Vec<Stmt>, index: RegisterIndex, value: Expr) {
    out.push(Stmt::assign(RegRef { index, width: 64 }, value));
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
        let (low, high) = held_registers(index as RegisterIndex);
        assign(out, low, significand);
        assign(out, high, top);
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
            Some(loaded_float(lifter, address, precision, 0, true))
        }
        _ => None,
    }
}

fn loaded_float(
    lifter: &mut Lifter,
    address: Expr,
    precision: Precision,
    at: RegisterIndex,
    quiet: bool,
) -> Extended {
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
    widened(precision, &Expr::reg(register, precision.bits()), quiet)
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
            Expr::number(offset),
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
    for (offset, value, width) in stores {
        let address = Expr::bin(BinOp::Add, address.clone(), Expr::number(offset));
        lifter.out.store(address, value, width);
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
    writes.push(X87_STATUS);
    writes.extend(
        positions
            .into_iter()
            .flat_map(|position| [st(position, false), st(position, true)]),
    );
    lifter.out.push_writing(Stmt {
        at: None,
        kind: StmtKind::Unsupported {
            text: format!("{:?} at 0x{:x}", instruction.mnemonic(), instruction.ip()),
            writes: Some(writes),
            reads: None,
        },
    });
}

/// Adds `call`, which leaves the value the code takes off the register stack after it.
/// Several are only noted.
pub(super) fn call_leaving_results(lifter: &mut Lifter, instruction: &Instruction, mut call: Stmt) {
    let results = lifter.x87.depths.before(instruction.next_ip()).unwrap_or(0);
    if results == 1 {
        leave_extended(&mut call);
    }
    lifter.out.stmts.push(call);
    if results > 1 {
        lifter.out.stmts.push(Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: format!("x87 result of the call at 0x{:x}", instruction.ip()),
                writes: Some(
                    (0..u16::from(results))
                        .flat_map(|position| [st(position, false), st(position, true)])
                        .collect(),
                ),
                reads: None,
            },
        });
    }
}

/// Whether `stmt` is the note of a call that left values.
pub(crate) fn unknown_results(stmt: &Stmt) -> bool {
    matches!(&stmt.kind, StmtKind::Unsupported { writes: Some(writes), .. }
        if !writes.is_empty()
            && (0..writes.len() as u16 / 2)
                .flat_map(|position| [st(position, false), st(position, true)])
                .eq(writes.iter().copied()))
}

/// Makes the two words of st(0) results of `call`, unless it returns a float whose
/// precision is known.
pub(crate) fn leave_extended(call: &mut Stmt) {
    let StmtKind::Call(call) = &mut call.kind else {
        return;
    };
    let known = [X87_RESULT, st(0, false)];
    if call
        .outputs
        .iter()
        .any(|output| known.contains(&output.register))
    {
        return;
    }
    for register in [st(0, false), st(0, true)] {
        if let Some(clobbers) = &mut call.clobbers {
            clobbers.insert(register);
        }
        call.outputs.push(CallOutput {
            register,
            dest: RegRef {
                index: register,
                width: 64,
            },
        });
    }
}

/// Whether `stmt` is a call that returns both words of st(0).
pub(crate) fn leaves_extended(stmt: &Stmt) -> bool {
    stmt.call_outputs()
        .iter()
        .any(|output| output.register == st(0, false))
}

/// The statements that leave the float a call returned on the register stack,
/// which the caller has empty.
pub(in crate::lift) fn returned_float(precision: Precision) -> Vec<Stmt> {
    let mut out = Vec::new();
    let value = Expr::reg(X87_RESULT, precision.bits());
    set(&mut out, 0, widened(precision, &value, true));
    out
}

/// What a function returns that leaves a float on the register stack.
pub(crate) fn float_result(precision: Precision) -> Expr {
    let (significand, top) = slot(0);
    Expr::apply(Operation::RoundExtended(precision), vec![significand, top])
}

/// What a function returns that leaves a `long double` there.
pub(crate) fn long_double_result() -> Expr {
    let (significand, top) = slot(0);
    Expr::apply(Operation::LongDouble, vec![significand, top])
}
