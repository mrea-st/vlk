//! The x87 instructions that move values on the register stack and between
//! it and memory, without arithmetic: each register holds the 80-bit
//! extended format, its 64-bit significand in one slot and its sign and
//! exponent in the next. The other x87 instructions are left unmodeled,
//! with the registers they may write.

use super::{Expr, Instruction, Lifter, Mnemonic, OpKind, Register, Stmt, Write, memory_address};
use iced_x86::{CpuidFeature, MemorySize};
use vlk_arch::arch::x86::st;
use vlk_ir::ir::RegRef;
use vlk_ir::ir::temporaries::X86_HELD;

/// An extended value: its significand, then its sign and exponent.
type Extended = (Expr, Expr);

pub(super) fn lift_x87(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    if !instruction
        .cpuid_features()
        .iter()
        .any(|feature| matches!(feature, CpuidFeature::FPU | CpuidFeature::FPU387))
    {
        return None;
    }
    let lifted = match instruction.mnemonic() {
        Mnemonic::Fld => loaded(lifter, instruction).map(|value| push(lifter, value)),
        Mnemonic::Fldz => {
            push(lifter, constant(0, 0));
            Some(())
        }
        Mnemonic::Fld1 => {
            push(lifter, constant(1 << 63, 0x3fff));
            Some(())
        }
        Mnemonic::Fst | Mnemonic::Fstp => stored(lifter, instruction).map(|()| {
            if instruction.mnemonic() == Mnemonic::Fstp {
                pop(lifter);
            }
        }),
        Mnemonic::Fxch => {
            position(instruction.op_register(instruction.op_count() - 1)).map(|other| {
                hold(lifter, &[0, other]);
                set(lifter, 0, held(1));
                set(lifter, other, held(0));
            })
        }
        _ => None,
    };
    if lifted.is_none() {
        unmodeled(lifter, instruction);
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

fn constant(significand: u64, top: u64) -> Extended {
    (Expr::constant(significand), Expr::constant(top))
}

fn held(index: u16) -> Extended {
    (
        Expr::reg(X86_HELD + 2 * index, 64),
        Expr::reg(X86_HELD + 2 * index + 1, 64),
    )
}

fn assign(lifter: &mut Lifter, index: u16, value: Expr) {
    lifter.out.stmts.push(Stmt::Assign {
        dest: RegRef { index, width: 64 },
        value,
        at: None,
    });
}

fn set(lifter: &mut Lifter, position: u16, (significand, top): Extended) {
    assign(lifter, st(position, false), significand);
    assign(lifter, st(position, true), top);
}

/// Copies the registers at `positions` aside, so that writing the stack
/// does not change what they give.
fn hold(lifter: &mut Lifter, positions: &[u16]) {
    for (index, position) in positions.iter().enumerate() {
        let (significand, top) = slot(*position);
        let index = index as u16;
        assign(lifter, X86_HELD + 2 * index, significand);
        assign(lifter, X86_HELD + 2 * index + 1, top);
    }
}

/// Pushes `value`, which may read the registers as they were.
fn push(lifter: &mut Lifter, value: Extended) {
    assign(lifter, X86_HELD, value.0);
    assign(lifter, X86_HELD + 1, value.1);
    for position in (1..8).rev() {
        set(lifter, position, slot(position - 1));
    }
    set(lifter, 0, held(0));
}

/// Pops the top of the stack; the register left past the others is empty.
fn pop(lifter: &mut Lifter) {
    for position in 0..7 {
        set(lifter, position, slot(position + 1));
    }
    let empty = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    set(lifter, 7, (empty(), empty()));
}

/// The value `fld` pushes: a register's, the extended value memory holds,
/// or a single or double the image fixes, which the extended format holds
/// exactly.
fn loaded(lifter: &Lifter, instruction: &Instruction) -> Option<Extended> {
    match instruction.op0_kind() {
        OpKind::Register => position(instruction.op0_register()).map(slot),
        OpKind::Memory => {
            let address = memory_address(instruction)?;
            match instruction.memory_size() {
                MemorySize::Float80 => Some(memory(address)),
                size @ (MemorySize::Float32 | MemorySize::Float64) => {
                    let Expr::Const(address) = address else {
                        return None;
                    };
                    let bytes = if size == MemorySize::Float32 { 4 } else { 8 };
                    let bits =
                        crate::analysis::constant_data::constant(lifter.image, address, bytes)?;
                    let (significand, top) = extend(bits, bytes);
                    Some(constant(significand, u64::from(top)))
                }
                _ => None,
            }
        }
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

/// Stores the top of the stack where `fst` or `fstp` does: in a register,
/// or as ten bytes of memory. A narrower store rounds, which is left
/// unmodeled.
fn stored(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    match instruction.op0_kind() {
        OpKind::Register => {
            let target = position(instruction.op0_register())?;
            set(lifter, target, slot(0));
            Some(())
        }
        OpKind::Memory if instruction.memory_size() == MemorySize::Float80 => {
            let address = memory_address(instruction)?;
            let (significand, top) = slot(0);
            lifter.out.preserve(Write::Memory);
            for (offset, value, width) in [(0, significand, 8), (8, top, 2)] {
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
        _ => None,
    }
}

/// An x87 instruction left unmodeled: one that writes only the register
/// stack may change any of its registers, and one that writes memory, the
/// flags or a general register anything.
fn unmodeled(lifter: &mut Lifter, instruction: &Instruction) {
    let writes_elsewhere = (0..instruction.op_count()).any(|operand| {
        instruction.op_kind(operand) == OpKind::Memory && operand == 0
            || instruction.op_kind(operand) == OpKind::Register
                && !instruction.op_register(operand).is_st()
    }) || matches!(
        instruction.mnemonic(),
        Mnemonic::Fcomi
            | Mnemonic::Fcomip
            | Mnemonic::Fucomi
            | Mnemonic::Fucomip
            | Mnemonic::Fnstsw
            | Mnemonic::Fstsw
            | Mnemonic::Fnstcw
            | Mnemonic::Fstcw
            | Mnemonic::Fnstenv
            | Mnemonic::Fstenv
            | Mnemonic::Fnsave
            | Mnemonic::Fsave
            | Mnemonic::Fxsave
            | Mnemonic::Fxsave64
    );
    let writes = (!writes_elsewhere).then(|| {
        (0..8)
            .flat_map(|position| [st(position, false), st(position, true)])
            .collect()
    });
    lifter.out.stmts.push(Stmt::Unsupported {
        at: None,
        text: format!("{:?} at 0x{:x}", instruction.mnemonic(), instruction.ip()),
        writes,
    });
}

/// The extended format of the IEEE single (`bytes` 4) or double (8) with
/// the bits `bits`: its significand, with the integer bit explicit, and
/// its sign and 15-bit exponent.
pub(in crate::lift) fn extend(bits: u64, bytes: u8) -> (u64, u16) {
    let (fraction_bits, exponent_bits) = if bytes == 4 { (23, 8) } else { (52, 11) };
    let bias = (1i32 << (exponent_bits - 1)) - 1;
    let sign = ((bits >> (fraction_bits + exponent_bits)) & 1) as u16;
    let exponent = ((bits >> fraction_bits) & ((1 << exponent_bits) - 1)) as i32;
    let fraction = bits & ((1u64 << fraction_bits) - 1);
    let top = |exponent: i32| (sign << 15) | exponent as u16;
    if exponent == (1 << exponent_bits) - 1 {
        return (1 << 63 | fraction << (63 - fraction_bits), top(0x7fff));
    }
    if exponent != 0 {
        return (
            1 << 63 | fraction << (63 - fraction_bits),
            top(exponent - bias + 16383),
        );
    }
    if fraction == 0 {
        return (0, top(0));
    }
    // A subnormal: its leading bit becomes the integer bit.
    let zeros = fraction.leading_zeros();
    let unbiased = 63 - zeros as i32 - (bias - 1 + fraction_bits);
    (fraction << zeros, top(unbiased + 16383))
}
