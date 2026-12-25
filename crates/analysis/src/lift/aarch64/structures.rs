use super::{
    BinOp, Expr, Instruction, Lifter, MemoryAccess, Operand, RegRef, Vector, a64, element_bits,
    lane_value, lanes_in_memory, memory,
};
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::mask;

/// The structure elements an instruction moves, whether it stores them, and whether
/// it loads one structure into every lane.
pub(super) fn structures(opcode: a64::Opcode) -> Option<(u8, MemoryAccess, bool)> {
    use MemoryAccess::{Load, Store};
    use a64::Opcode as O;
    Some(match opcode {
        O::LD1 => (1, Load, false),
        O::LD2 => (2, Load, false),
        O::LD3 => (3, Load, false),
        O::LD4 => (4, Load, false),
        O::ST1 => (1, Store, false),
        O::ST2 => (2, Store, false),
        O::ST3 => (3, Store, false),
        O::ST4 => (4, Store, false),
        O::LD1R => (1, Load, true),
        O::LD2R => (2, Load, true),
        O::LD3R => (3, Load, true),
        O::LD4R => (4, Load, true),
        _ => return None,
    })
}

pub(super) fn lift(
    lifter: &mut Lifter,
    ins: &Instruction,
    (structures, access, replicate): (u8, MemoryAccess, bool),
) -> Option<()> {
    let store = matches!(access, MemoryAccess::Store);
    let (first, count, full, element, lane_index) = match ins.operands[0] {
        Operand::SIMDRegisterGroup(size, first, element, count) => {
            (first, count, size == a64::SIMDSizeCode::Q, element, None)
        }
        Operand::SIMDRegisterGroupLane(first, element, count, lane_index) => {
            (first, count, true, element, Some(lane_index))
        }
        _ => return None,
    };
    let bits = element_bits(element)?;
    if !(1..=4).contains(&count)
        || (structures != 1 && count != structures)
        || lane_index.is_some_and(|lane_index| u16::from(lane_index) * u16::from(bits) >= 128)
    {
        return None;
    }
    let mem = memory::memory(ins.operands[1])?;
    let at = |offset| Expr::bin(BinOp::Add, mem.address.clone(), Expr::number(offset));
    let bytes = bits / 8;
    let load = |offset| memory::load(at(offset), bytes, false);
    for register_index in 0..count {
        let number = (RegisterIndex::from(first) + RegisterIndex::from(register_index)) % 32;
        let slot = vlk_arch::arch::aarch64::V0 + 2 * number;
        let offset = u64::from(register_index) * u64::from(bytes);
        if let Some(lane_index) = lane_index {
            let shift = u64::from(lane_index) * u64::from(bits);
            let slot = slot + (shift / 64) as RegisterIndex;
            let shift = shift % 64;
            let mask = mask(bits.into());
            if store {
                lifter.out.store(
                    at(offset),
                    lane_value((slot, shift, u64::from(bits))),
                    bytes,
                );
            } else {
                let value = Expr::bin(
                    BinOp::Or,
                    Expr::bin(
                        BinOp::And,
                        Expr::reg(slot, 64),
                        Expr::number(!(mask << shift)),
                    ),
                    Expr::bin(BinOp::Shl, load(offset), Expr::number(shift)),
                );
                lifter.assign(
                    RegRef {
                        index: slot,
                        width: 64,
                    },
                    value,
                );
            }
        } else if structures == 1 && !replicate {
            let image = lifter.image;
            let parts = if full { 2 } else { 1 };
            let part_at = |part: RegisterIndex| {
                at(8 * u64::from(RegisterIndex::from(register_index) * parts + part))
            };
            if store {
                for part in 0..parts {
                    let value = lanes_in_memory(Expr::reg(slot + part, 64), bits, image);
                    lifter.out.store(part_at(part), value, 8);
                }
            } else {
                let half = |part| memory::load(part_at(part), 8, false);
                lifter.write_vector(Vector { slot, full, bits }, half(0), half(1));
                for index in slot..slot + parts {
                    let loaded = Expr::reg(index, 64);
                    let value = lanes_in_memory(loaded.clone(), bits, image);
                    if value != loaded {
                        lifter.assign(RegRef { index, width: 64 }, value);
                    }
                }
            }
        } else if replicate {
            let value = lifter.hold(load(offset));
            let half = super::replicate(value, bits);
            lifter.write_vector(Vector { slot, full, bits }, half.clone(), half);
        } else {
            let lanes = if full { 128 / bits } else { 64 / bits };
            let mut halves = [Expr::number(0), Expr::number(0)];
            for index in 0..lanes {
                let shift = u64::from(index) * u64::from(bits);
                let offset = (u64::from(index) * u64::from(count) + u64::from(register_index))
                    * u64::from(bytes);
                if store {
                    lifter.out.store(
                        at(offset),
                        lane_value((
                            slot + (shift / 64) as RegisterIndex,
                            shift % 64,
                            u64::from(bits),
                        )),
                        bytes,
                    );
                } else {
                    let half = &mut halves[(shift / 64) as usize];
                    *half = Expr::bin(
                        BinOp::Or,
                        half.clone(),
                        Expr::bin(BinOp::Shl, load(offset), Expr::number(shift % 64)),
                    );
                }
            }
            if !store {
                let [low, high] = halves;
                lifter.write_vector(Vector { slot, full, bits }, low, high);
            }
        }
    }
    memory::write_back(lifter, mem.writeback);
    Some(())
}
