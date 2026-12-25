use super::{
    BinOp, Expr, Lifter, MemoryAccess, Operand, RegRef, SizeCode, destination, extend_shift,
    register_width, simd,
};

pub(super) struct Memory {
    pub(super) address: Expr,
    pub(super) writeback: Option<(RegRef, Expr)>,
}

pub(super) fn memory(operand: Operand) -> Option<Memory> {
    let moved = |base: &Expr, offset: i32| match offset {
        0 => base.clone(),
        _ => Expr::bin(
            BinOp::Add,
            base.clone(),
            Expr::number(i64::from(offset) as u64),
        ),
    };
    let register = |index| RegRef { index, width: 64 };
    Some(match operand {
        Operand::RegPreIndex(base, offset, writeback) => {
            let address = moved(&Expr::reg(base.into(), 64), offset);
            Memory {
                address: address.clone(),
                writeback: writeback.then_some((register(base.into()), address)),
            }
        }
        Operand::RegPostIndex(base, offset) => {
            let address = Expr::reg(base.into(), 64);
            let updated = moved(&address, offset);
            Memory {
                address,
                writeback: Some((register(base.into()), updated)),
            }
        }
        Operand::RegPostIndexReg(base, increment) => {
            let address = Expr::reg(base.into(), 64);
            let updated = Expr::bin(BinOp::Add, address.clone(), Expr::reg(increment.into(), 64));
            Memory {
                address,
                writeback: Some((register(base.into()), updated)),
            }
        }
        Operand::RegRegOffset(base, index, size, style, amount) => {
            let index_width = if size == SizeCode::X { 64 } else { 32 };
            let index = Lifter::read_reg(index.into(), index_width);
            let index = extend_shift(style, u64::from(amount), index, size);
            Memory {
                address: Expr::bin(BinOp::Add, Expr::reg(base.into(), 64), index),
                writeback: None,
            }
        }
        Operand::RegisterOrSP(_, base) | Operand::Register(_, base) => Memory {
            address: Expr::reg(base.into(), 64),
            writeback: None,
        },
        _ => return None,
    })
}

pub(super) fn write_back(lifter: &mut Lifter, writeback: Option<(RegRef, Expr)>) {
    if let Some((dest, value)) = writeback {
        lifter.assign(dest, value);
    }
}

/// A load of `bytes`, or of as many as the register has.
pub(super) fn lift_load(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    bytes: Option<u8>,
    signed: bool,
    pc: u64,
) -> Option<()> {
    let mem = match ops[1] {
        Operand::PCOffset(offset) => Memory {
            address: Expr::number(pc.checked_add_signed(offset)?),
            writeback: None,
        },
        operand => memory(operand)?,
    };
    if let Some((slot, bits)) = simd(ops[0]) {
        let halves = simd_load(lifter, &mem.address, bits);
        lifter.write_simd(slot, bits, halves);
    } else {
        // A load into the zero register discards the value.
        let width = bytes.unwrap_or(register_width(ops[0])? / 8);
        lifter.put(ops[0], load(mem.address, width, signed))?;
    }
    write_back(lifter, mem.writeback);
    Some(())
}

/// A store of `bytes`, or of as many as the register has.
pub(super) fn lift_store(lifter: &mut Lifter, ops: [Operand; 4], bytes: Option<u8>) -> Option<()> {
    let mem = memory(ops[1])?;
    if let Some((slot, bits)) = simd(ops[0]) {
        lifter.simd_store(slot, bits, &mem.address);
    } else {
        let bits = register_width(ops[0])?;
        let value = lifter.operand(ops[0], bits)?;
        lifter
            .out
            .store(mem.address, value, bytes.unwrap_or(bits / 8));
    }
    write_back(lifter, mem.writeback);
    Some(())
}

/// Two registers and memory; `bytes` where the elements are narrower than the
/// registers, which then take them sign-extended.
pub(super) fn lift_pair(
    lifter: &mut Lifter,
    ops: [Operand; 4],
    access: MemoryAccess,
    bytes: Option<u8>,
) -> Option<()> {
    let mem = memory(ops[2])?;
    let after = |bytes: u8| Expr::bin(BinOp::Add, mem.address.clone(), Expr::number(bytes.into()));
    if let (Some((first, bits)), Some((second, _))) = (simd(ops[0]), simd(ops[1])) {
        let second_address = after((bits / 8) as u8);
        match access {
            MemoryAccess::Store => {
                lifter.simd_store(first, bits, &mem.address);
                lifter.simd_store(second, bits, &second_address);
            }
            // Both loads read memory as it was before either write.
            MemoryAccess::Load => {
                let (a, b) = (
                    simd_load(lifter, &mem.address, bits),
                    simd_load(lifter, &second_address, bits),
                );
                lifter.write_simd(first, bits, a);
                lifter.write_simd(second, bits, b);
            }
        }
        write_back(lifter, mem.writeback);
        return Some(());
    }
    let bits = register_width(ops[0])?;
    let width = bytes.unwrap_or(bits / 8);
    let second_address = after(width);
    match access {
        MemoryAccess::Store => {
            let (a, b) = (lifter.operand(ops[0], bits)?, lifter.operand(ops[1], bits)?);
            lifter.out.store(mem.address, a, width);
            lifter.out.store(second_address, b, width);
        }
        MemoryAccess::Load => {
            let signed = bytes.is_some();
            let a = load(mem.address, width, signed);
            let mut b = load(second_address, width, signed);
            // The second address may read the register the first load writes.
            if let Some(first) = destination(ops[0])
                && vlk_ir::ir::visit::count_register(&b, first.index) != 0
            {
                b = lifter.hold(b);
            }
            lifter.put(ops[0], a)?;
            lifter.put(ops[1], b)?;
        }
    }
    write_back(lifter, mem.writeback);
    Some(())
}

pub(super) fn load(address: Expr, width: u8, signed: bool) -> Expr {
    Expr::Load {
        addr: Box::new(address),
        width,
        signed,
    }
}

/// The low and high halves `bits` of memory at `address` fill.
fn simd_load(lifter: &Lifter, address: &Expr, bits: u16) -> (Expr, Expr) {
    if bits == 128 {
        lifter
            .half_addresses(address)
            .map(|address| load(address, 8, false))
            .into()
    } else {
        (
            load(address.clone(), (bits / 8) as u8, false),
            Expr::number(0),
        )
    }
}
