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
use vlk_loader::loader::Image;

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
        Mnemonic::Fld => {
            loaded(lifter, instruction).map(|value| push(&mut lifter.out.stmts, value))
        }
        Mnemonic::Fldz => {
            push(&mut lifter.out.stmts, constant(0, 0));
            Some(())
        }
        Mnemonic::Fld1 => {
            push(&mut lifter.out.stmts, constant(1 << 63, 0x3fff));
            Some(())
        }
        Mnemonic::Fst | Mnemonic::Fstp => stored(lifter, instruction).map(|()| {
            if instruction.mnemonic() == Mnemonic::Fstp {
                pop(&mut lifter.out.stmts);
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

/// Pushes `value`, which may read the registers as they were. A value
/// from memory or a constant goes straight to the top, so that what reads
/// the stack sees the load itself.
fn push(out: &mut Vec<Stmt>, value: Extended) {
    let x87 = vlk_arch::arch::x86::ST0..vlk_arch::arch::x86::SLOTS;
    let value = if matches!(&value.0, Expr::Reg { index, .. } if x87.contains(index)) {
        assign(out, X86_HELD, value.0);
        assign(out, X86_HELD + 1, value.1);
        held(0)
    } else {
        value
    };
    for position in (1..8).rev() {
        set(out, position, slot(position - 1));
    }
    set(out, 0, value);
}

/// Pops the top of the stack; the register left past the others is empty.
fn pop(out: &mut Vec<Stmt>) {
    for position in 0..7 {
        set(out, position, slot(position + 1));
    }
    let empty = || Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new());
    set(out, 7, (empty(), empty()));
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
                MemorySize::Float32 | MemorySize::Float64 => {
                    let Expr::Const(address) = address else {
                        return None;
                    };
                    fixed(lifter.image, address, widened_bytes(instruction)?)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The bytes of the single or double an `fld` widens.
fn widened_bytes(instruction: &Instruction) -> Option<u8> {
    match instruction.memory_size() {
        MemorySize::Float32 => Some(4),
        MemorySize::Float64 => Some(8),
        _ => None,
    }
}

/// The extended value of the single or double of `bytes` bytes the image
/// fixes at `address`.
fn fixed(image: &Image, address: u64, bytes: u8) -> Option<Extended> {
    let bits = crate::analysis::constant_data::constant(image, address, bytes)?;
    let (significand, top) = extend(bits, bytes);
    Some(constant(significand, u64::from(top)))
}

/// An `fld` of a single or double whose address the instruction alone
/// does not fix, as a position-independent one through the global offset
/// table's address is, is left unmodeled at its address. Where the values
/// known in the function then fix the address in constant data, it pushes
/// that constant.
pub(in crate::lift) fn fold_constant_loads(
    image: &Image,
    rules: &crate::lift::constants::Rules,
    extra_targets: &rustc_hash::FxHashSet<u64>,
    blocks: &mut [vlk_ir::ir::Block],
) {
    let widened = |stmt: &Stmt| {
        let Stmt::Unsupported { at: Some(ip), .. } = stmt else {
            return None;
        };
        let bitness = if image.isa == vlk_base::target::Isa::I386 {
            32
        } else {
            64
        };
        let code = image
            .read_vaddr(*ip, 15)
            .or_else(|| image.read_vaddr(*ip, 1))?;
        let instruction =
            iced_x86::Decoder::with_ip(bitness, code, *ip, iced_x86::DecoderOptions::NONE).decode();
        (instruction.mnemonic() == Mnemonic::Fld && instruction.op0_kind() == OpKind::Memory)
            .then(|| Some((memory_address(&instruction)?, widened_bytes(&instruction)?)))
            .flatten()
    };
    if !blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| widened(stmt).is_some())
    {
        return;
    }
    // The address a call pushes and a pop reads back, as code finds its
    // own address, is known too.
    let rules = &crate::lift::constants::Rules {
        frame: &[super::RSP],
        folds: true,
        ..rules.clone()
    };
    let begins = crate::lift::constants::entries(image, blocks, extra_targets, rules);
    for block in blocks {
        let mut known = begins.get(&block.start).cloned().unwrap_or_default();
        let mut stmts = Vec::with_capacity(block.stmts.len());
        for stmt in std::mem::take(&mut block.stmts) {
            let value = widened(&stmt).and_then(|(address, bytes)| {
                let address = crate::lift::constants::value(&known, &address, image, rules)?;
                fixed(image, address, bytes)
            });
            let from = stmts.len();
            match value {
                Some(value) => push(&mut stmts, value),
                None => stmts.push(stmt),
            }
            for stmt in &stmts[from..] {
                crate::lift::constants::apply(&mut known, stmt, image, rules);
            }
        }
        block.stmts = stmts;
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
            set(&mut lifter.out.stmts, target, slot(0));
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
    // A widened load keeps its address, for the constants found later.
    let widened = instruction.mnemonic() == Mnemonic::Fld
        && instruction.op0_kind() == OpKind::Memory
        && widened_bytes(instruction).is_some();
    lifter.out.stmts.push(Stmt::Unsupported {
        at: widened.then(|| instruction.ip()),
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
