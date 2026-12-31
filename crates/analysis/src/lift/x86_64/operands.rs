use super::{BinOp, Expr, Instruction, Lifter, OpKind, Register};
use vlk_arch::arch::RegisterIndex;

/// The slot of a general register, and how many of its low bits `reg` names.
pub(super) fn gpr(reg: Register) -> Option<(RegisterIndex, u8)> {
    (reg.is_gpr() && high_byte(reg).is_none()).then(|| {
        (
            reg.full_register().number() as RegisterIndex,
            reg.size() as u8 * 8,
        )
    })
}

/// The register whose second byte `reg` names (`ah`, `ch`, `dh`, `bh`).
fn high_byte(reg: Register) -> Option<RegisterIndex> {
    match reg {
        Register::AH => Some(0),
        Register::CH => Some(1),
        Register::DH => Some(2),
        Register::BH => Some(3),
        _ => None,
    }
}

pub(super) fn memory_width(instruction: &Instruction) -> Option<u8> {
    Some(match instruction.memory_size().size() {
        1 => 1,
        2 => 2,
        4 => 4,
        8 => 8,
        _ => return None,
    })
}

pub(super) fn memory_address(instruction: &Instruction) -> Option<Expr> {
    Some(in_segment(instruction, effective_address(instruction)))
}

/// The offset of `instruction`'s operand in memory in its segment.
pub(super) fn effective_address(instruction: &Instruction) -> Expr {
    let index = gpr(instruction.memory_index());
    offset(
        instruction,
        index.map(|(index, width)| (Lifter::read_reg(index, width), width)),
    )
}

/// The address of the element that `index`, one of those in the index vector, numbers.
pub(super) fn element_address(instruction: &Instruction, index: Expr) -> Expr {
    let bits = if instruction.code_size() == iced_x86::CodeSize::Code32 {
        32
    } else {
        64
    };
    in_segment(instruction, offset(instruction, Some((index, bits))))
}

fn offset(instruction: &Instruction, index: Option<(Expr, u8)>) -> Expr {
    if instruction.memory_base() == Register::RIP {
        return Expr::address(instruction.ip_rel_memory_address());
    }
    let mut address: Option<Expr> = None;
    if let Some((index, width)) = gpr(instruction.memory_base()) {
        address = Some(Lifter::read_reg(index, width));
    }
    let index_bits = index.as_ref().map(|(_, width)| *width);
    if let Some((mut value, _)) = index {
        let scale = instruction.memory_index_scale();
        if scale > 1 {
            value = Expr::bin(BinOp::Mul, value, Expr::number(scale as u64));
        }
        address = Some(match address {
            Some(base) => Expr::bin(BinOp::Add, base, value),
            None => value,
        });
    }
    let displacement = if instruction.code_size() == iced_x86::CodeSize::Code32
        && (instruction.memory_base() != Register::None
            || instruction.memory_index() != Register::None)
    {
        instruction.memory_displacement32() as i32 as i64 as u64
    } else {
        instruction.memory_displacement64()
    };
    if displacement != 0 {
        address = Some(match address {
            Some(base) => Expr::bin(BinOp::Add, base, Expr::number(displacement)),
            None => Expr::number(displacement),
        });
    }
    let address_bits = gpr(instruction.memory_base())
        .map(|(_, width)| width)
        .or(index_bits)
        .unwrap_or_else(|| match instruction.code_size() {
            iced_x86::CodeSize::Code32 => 32,
            iced_x86::CodeSize::Code16 => 16,
            _ => 64,
        });
    if address_bits < 64 {
        address = address.map(|address| {
            Expr::bin(
                BinOp::And,
                address,
                Expr::number(vlk_ir::ir::semantics::mask(u32::from(address_bits))),
            )
        });
    }
    address.unwrap_or(Expr::number(0))
}

/// `address` in the segment of `instruction`'s operand in memory.
pub(super) fn in_segment(instruction: &Instruction, address: Expr) -> Expr {
    let base = match instruction.memory_segment() {
        Register::FS => vlk_arch::arch::x86::FS_BASE,
        Register::GS => vlk_arch::arch::x86::GS_BASE,
        _ => return address,
    };
    let linear = |offset| Expr::bin(BinOp::Add, Expr::reg(base, 64), offset);
    if instruction.code_size() != iced_x86::CodeSize::Code32 {
        return linear(address);
    }
    // The sum wraps at 32 bits: an offset in the upper half lies below the base.
    match address {
        Expr::Const(offset, _) => linear(Expr::number(offset as i32 as u64)),
        address => Expr::bin(
            BinOp::And,
            linear(address),
            Expr::number(vlk_ir::ir::semantics::mask(32)),
        ),
    }
}

pub(super) fn load_at(addr: Expr, width: u8) -> Expr {
    Expr::Load {
        addr: Box::new(addr),
        width,
        signed: false,
    }
}

fn immediate(instruction: &Instruction, index: u32) -> Option<Expr> {
    let value = match instruction.op_kind(index) {
        OpKind::Immediate8 => instruction.immediate8() as u64,
        OpKind::Immediate8_2nd => instruction.immediate8_2nd() as u64,
        OpKind::Immediate8to16 => instruction.immediate8to16() as u16 as u64,
        OpKind::Immediate8to32 => instruction.immediate8to32() as i64 as u64,
        OpKind::Immediate8to64 => instruction.immediate8to64() as u64,
        OpKind::Immediate16 => instruction.immediate16() as u64,
        OpKind::Immediate32 => instruction.immediate32() as u64,
        OpKind::Immediate32to64 => instruction.immediate32to64() as u64,
        OpKind::Immediate64 => instruction.immediate64(),
        OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64 => {
            instruction.near_branch_target()
        }
        _ => return None,
    };
    Some(Expr::number(value))
}

pub(super) fn operand(instruction: &Instruction, index: u32) -> Option<Expr> {
    match instruction.op_kind(index) {
        OpKind::Register => {
            let register = instruction.op_register(index);
            match gpr(register) {
                Some((register, width)) => Some(Lifter::read_reg(register, width)),
                None => high_byte(register).map(|register| {
                    let shifted = Expr::bin(BinOp::Shr, Expr::reg(register, 64), Expr::number(8));
                    Expr::bin(BinOp::And, shifted, Expr::number(0xff))
                }),
            }
        }
        OpKind::Memory => Some(load_at(
            memory_address(instruction)?,
            memory_width(instruction)?,
        )),
        _ => immediate(instruction, index),
    }
}

pub(super) fn write_destination(
    lifter: &mut Lifter,
    instruction: &Instruction,
    value: Expr,
) -> Option<()> {
    write_operand(lifter, instruction, 0, value)
}

pub(super) fn write_operand(
    lifter: &mut Lifter,
    instruction: &Instruction,
    index: u32,
    value: Expr,
) -> Option<()> {
    match instruction.op_kind(index) {
        OpKind::Register => {
            let register = instruction.op_register(index);
            if let Some((index, width)) = gpr(register) {
                lifter.assign(index, width, value);
            } else {
                // The second byte replaces bits 8..16 and keeps the rest.
                let index = high_byte(register)?;
                let kept = Expr::bin(BinOp::And, Expr::reg(index, 64), Expr::number(!0xff00));
                let placed = Expr::bin(
                    BinOp::Shl,
                    Expr::bin(BinOp::And, value, Expr::number(0xff)),
                    Expr::number(8),
                );
                lifter.assign(index, 64, Expr::bin(BinOp::Or, kept, placed));
            }
        }
        OpKind::Memory => {
            let (address, width) = (memory_address(instruction)?, memory_width(instruction)?);
            lifter.out.store(address, value, width);
        }
        _ => return None,
    }
    Some(())
}

pub(super) fn operand_width(instruction: &Instruction, index: u32) -> Option<u8> {
    match instruction.op_kind(index) {
        OpKind::Register if high_byte(instruction.op_register(index)).is_some() => Some(8),
        OpKind::Register => gpr(instruction.op_register(index)).map(|(_, width)| width),
        OpKind::Memory => memory_width(instruction).map(|bytes| bytes * 8),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn general_registers_have_the_slots_of_their_encoding() {
        use Register::*;
        let names = [
            ([RAX, EAX, AX, AL], AH),
            ([RCX, ECX, CX, CL], CH),
            ([RDX, EDX, DX, DL], DH),
            ([RBX, EBX, BX, BL], BH),
            ([RSP, ESP, SP, SPL], None),
            ([RBP, EBP, BP, BPL], None),
            ([RSI, ESI, SI, SIL], None),
            ([RDI, EDI, DI, DIL], None),
            ([R8, R8D, R8W, R8L], None),
            ([R15, R15D, R15W, R15L], None),
        ];
        for (slot, (registers, high)) in (0..8).chain([8, 15]).zip(names) {
            for (register, width) in registers.into_iter().zip([64, 32, 16, 8]) {
                assert_eq!(gpr(register), Some((slot, width)), "{register:?}");
            }
            assert_eq!(gpr(high), Option::None, "{high:?}");
        }
        for register in Register::values().filter(|register| !register.is_gpr()) {
            assert_eq!(gpr(register), Option::None, "{register:?}");
        }
    }
}
