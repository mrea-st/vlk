use super::{
    BinOp, Cond, EncodingKind, Expr, Flags, Instruction, Lifter, Mnemonic, OpKind, Operation,
    Precision, Rounding, gpr, load_at, memory_address, operand, operand_width, xmm,
};

/// The legacy SSE form of a VEX scalar floating-point instruction.
fn legacy(mnemonic: Mnemonic) -> Mnemonic {
    use Mnemonic::*;
    match mnemonic {
        Vaddsd => Addsd,
        Vaddss => Addss,
        Vsubsd => Subsd,
        Vsubss => Subss,
        Vmulsd => Mulsd,
        Vmulss => Mulss,
        Vdivsd => Divsd,
        Vdivss => Divss,
        Vsqrtsd => Sqrtsd,
        Vsqrtss => Sqrtss,
        Vminsd => Minsd,
        Vminss => Minss,
        Vmaxsd => Maxsd,
        Vmaxss => Maxss,
        Vucomisd => Ucomisd,
        Vucomiss => Ucomiss,
        Vcomisd => Comisd,
        Vcomiss => Comiss,
        Vcvtsi2sd => Cvtsi2sd,
        Vcvtsi2ss => Cvtsi2ss,
        Vcvttsd2si => Cvttsd2si,
        Vcvttss2si => Cvttss2si,
        Vcvtsd2si => Cvtsd2si,
        Vcvtss2si => Cvtss2si,
        Vcvtsd2ss => Cvtsd2ss,
        Vcvtss2sd => Cvtss2sd,
        Vroundsd => Roundsd,
        Vroundss => Roundss,
        other => other,
    }
}

/// The scalar SSE floating-point instructions: arithmetic on the low double
/// or single of an xmm register, which keeps the register's other bits,
/// conversions, and the compares that set the flags. A VEX form that writes
/// an xmm register takes those other bits from its first source, an
/// operand before those of the legacy form, and clears the bits above the
/// xmm register.
pub(super) fn lift_float(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    use Mnemonic::*;
    let vex = instruction.encoding() == EncodingKind::VEX;
    let mnemonic = if vex {
        legacy(instruction.mnemonic())
    } else {
        instruction.mnemonic()
    };
    let precision = match mnemonic {
        Addsd | Subsd | Mulsd | Divsd | Sqrtsd | Minsd | Maxsd | Ucomisd | Comisd | Cvtsi2sd
        | Cvttsd2si | Cvtsd2si | Cvtsd2ss | Roundsd => Precision::Double,
        Addss | Subss | Mulss | Divss | Sqrtss | Minss | Maxss | Ucomiss | Comiss | Cvtsi2ss
        | Cvttss2si | Cvtss2si | Cvtss2sd | Roundss => Precision::Single,
        _ => return None,
    };
    let writes_vector = !matches!(
        mnemonic,
        Ucomisd | Comisd | Ucomiss | Comiss | Cvttsd2si | Cvtsd2si | Cvttss2si | Cvtss2si
    );
    // How far past the legacy form's the operands are.
    let shift = u32::from(vex && writes_vector);
    // The register the destination keeps its other bits from.
    let kept = xmm(instruction.op_register(shift));
    let float_operand = |index: u32, precision: Precision| -> Option<Expr> {
        let index = index + shift;
        match instruction.op_kind(index) {
            OpKind::Register => {
                let Some(slot) = xmm(instruction.op_register(index)) else {
                    return None;
                };
                Some(Lifter::read_reg(slot, precision.bits()))
            }
            OpKind::Memory => {
                let Some(address) = memory_address(instruction) else {
                    return None;
                };
                Some(load_at(address, precision.bits() / 8))
            }
            _ => None,
        }
    };
    let write_low = |lifter: &mut Lifter, value: Expr, precision: Precision| -> Option<()> {
        let (Some(slot), Some(kept)) = (xmm(instruction.op0_register()), kept) else {
            return None;
        };
        let merged = match precision {
            Precision::Double => value,
            Precision::Single => Expr::bin(
                BinOp::Or,
                Expr::bin(
                    BinOp::And,
                    Lifter::read_reg(kept, 64),
                    Expr::constant(!0xffff_ffff),
                ),
                value,
            ),
        };
        lifter.assign(slot, 64, merged);
        if vex {
            if slot != kept {
                lifter.assign(slot + 1, 64, Lifter::read_reg(kept + 1, 64));
            }
            let number = (slot - vlk_arch::arch::x86::XMM0) / 2;
            for part in 2..8 {
                if let Some(upper) = vlk_arch::arch::x86::vector_slot(number, part) {
                    lifter.assign(upper, 64, Expr::constant(0));
                }
            }
        }
        Some(())
    };
    match mnemonic {
        Addsd | Addss | Subsd | Subss | Mulsd | Mulss | Divsd | Divss => {
            let op = match mnemonic {
                Addsd | Addss => Operation::FloatAdd(precision),
                Subsd | Subss => Operation::FloatSub(precision),
                Mulsd | Mulss => Operation::FloatMul(precision),
                _ => Operation::FloatDiv(precision),
            };
            let Some(a) = float_operand(0, precision) else {
                return None;
            };
            let Some(b) = float_operand(1, precision) else {
                return None;
            };
            if write_low(lifter, Expr::apply(op, vec![a, b]), precision).is_none() {
                return None;
            }
        }
        Sqrtsd | Sqrtss => {
            let Some(a) = float_operand(1, precision) else {
                return None;
            };
            if write_low(
                lifter,
                Expr::apply(Operation::FloatSqrt(precision), vec![a]),
                precision,
            )
            .is_none()
            {
                return None;
            }
        }
        // The second operand unless the first is strictly smaller (larger),
        // which a NaN or two zeros never are.
        Minsd | Minss | Maxsd | Maxss => {
            let Some(a) = float_operand(0, precision) else {
                return None;
            };
            let Some(b) = float_operand(1, precision) else {
                return None;
            };
            let (smaller, larger) = if matches!(mnemonic, Minsd | Minss) {
                (a.clone(), b.clone())
            } else {
                (b.clone(), a.clone())
            };
            let first = Expr::Select {
                cond: Cond::Ne,
                lhs: Box::new(Expr::apply(
                    Operation::FloatLess(precision),
                    vec![smaller, larger],
                )),
                rhs: Box::new(Expr::constant(0)),
                then: Box::new(a),
                els: Box::new(b),
            };
            if write_low(lifter, first, precision).is_none() {
                return None;
            }
        }
        Ucomisd | Comisd | Ucomiss | Comiss => {
            let Some(a) = float_operand(0, precision) else {
                return None;
            };
            let Some(b) = float_operand(1, precision) else {
                return None;
            };
            lifter.set_flags(Flags::float_compare(a, b, precision));
        }
        Cvtsi2sd | Cvtsi2ss => {
            let Some(bits) = operand_width(instruction, 1 + shift) else {
                return None;
            };
            let Some(value) = operand(lifter, instruction, 1 + shift) else {
                return None;
            };
            let converted = Expr::apply(
                Operation::IntToFloat {
                    signed: true,
                    bits,
                    to: precision,
                },
                vec![value],
            );
            if write_low(lifter, converted, precision).is_none() {
                return None;
            }
        }
        // The rounding ones round as the default mode does.
        Cvttsd2si | Cvttss2si | Cvtsd2si | Cvtss2si => {
            let Some((index, bits)) = gpr(instruction.op0_register()) else {
                return None;
            };
            let Some(value) = float_operand(1, precision) else {
                return None;
            };
            let rounding = match mnemonic {
                Cvttsd2si | Cvttss2si => Rounding::TowardZero,
                _ => Rounding::NearestEven,
            };
            let converted = Expr::apply(
                Operation::FloatToInt {
                    signed: true,
                    bits,
                    from: precision,
                    invalid: vlk_ir::ir::Unrepresentable::constant(vlk_ir::ir::Limit::Least),
                    rounding,
                },
                vec![value],
            );
            lifter.assign(index, bits, converted);
        }
        // The immediate names the rounding, or with bit 2 the current mode.
        Roundsd | Roundss => {
            let Some(value) = float_operand(1, precision) else {
                return None;
            };
            let rounding = match instruction.immediate8() {
                mode if mode & 4 != 0 => Rounding::NearestEven,
                mode => match mode & 3 {
                    0 => Rounding::NearestEven,
                    1 => Rounding::Down,
                    2 => Rounding::Up,
                    _ => Rounding::TowardZero,
                },
            };
            let rounded = Expr::apply(Operation::FloatRound(precision, rounding), vec![value]);
            if write_low(lifter, rounded, precision).is_none() {
                return None;
            }
        }
        Cvtsd2ss | Cvtss2sd => {
            let to = match precision {
                Precision::Double => Precision::Single,
                Precision::Single => Precision::Double,
            };
            let Some(value) = float_operand(1, precision) else {
                return None;
            };
            let converted = Expr::apply(
                Operation::FloatConvert {
                    from: precision,
                    to,
                },
                vec![value],
            );
            if write_low(lifter, converted, to).is_none() {
                return None;
            }
        }
        _ => return None,
    }
    Some(())
}
