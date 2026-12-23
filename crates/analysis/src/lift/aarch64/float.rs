use super::{
    BinOp, Expr, Flags, Instruction, LaneParity, Lifter, Operand, Operation, Precision, Rounding,
    Stmt, Vector, a64, immediate, register_width, simd, source_halves, unzip, vector, write_narrow,
};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Estimated, Limit, Unrepresentable};

fn unary_operation(opcode: a64::Opcode, precision: Precision) -> Option<Operation> {
    use a64::Opcode as O;
    Some(match opcode {
        O::FABS => Operation::FloatAbs(precision),
        O::FNEG => Operation::FloatNegate(precision),
        O::FSQRT => Operation::FloatSqrt(precision),
        O::FRINTA => Operation::FloatRound(precision, Rounding::NearestAway),
        O::FRINTM => Operation::FloatRound(precision, Rounding::Down),
        O::FRINTP => Operation::FloatRound(precision, Rounding::Up),
        O::FRINTZ => Operation::FloatRound(precision, Rounding::TowardZero),
        O::FRINTN | O::FRINTX | O::FRINTI => {
            Operation::FloatRound(precision, Rounding::NearestEven)
        }
        _ => return None,
    })
}

fn binary_operation(opcode: a64::Opcode, precision: Precision) -> Option<Operation> {
    use a64::Opcode as O;
    let extreme = |larger, numbers| Operation::FloatExtreme {
        precision,
        larger,
        numbers,
    };
    Some(match opcode {
        O::FADD => Operation::FloatAdd(precision),
        O::FSUB => Operation::FloatSub(precision),
        O::FMUL => Operation::FloatMul(precision),
        O::FDIV => Operation::FloatDiv(precision),
        O::FMAX => extreme(true, false),
        O::FMIN => extreme(false, false),
        O::FMAXNM => extreme(true, true),
        O::FMINNM => extreme(false, true),
        _ => return None,
    })
}

fn integer_conversion(opcode: a64::Opcode) -> Option<(bool, Rounding)> {
    use a64::Opcode as O;
    Some(match opcode {
        O::FCVTZS => (true, Rounding::TowardZero),
        O::FCVTZU => (false, Rounding::TowardZero),
        O::FCVTNS => (true, Rounding::NearestEven),
        O::FCVTNU => (false, Rounding::NearestEven),
        O::FCVTAS => (true, Rounding::NearestAway),
        O::FCVTAU => (false, Rounding::NearestAway),
        O::FCVTMS => (true, Rounding::Down),
        O::FCVTMU => (false, Rounding::Down),
        O::FCVTPS => (true, Rounding::Up),
        O::FCVTPU => (false, Rounding::Up),
        _ => return None,
    })
}

fn power_of_two(exponent: u64, precision: Precision) -> Expr {
    Expr::number(pattern(2f64.powi(exponent as i32), precision))
}

pub(super) fn pattern(value: f64, precision: Precision) -> u64 {
    match precision {
        Precision::Double => value.to_bits(),
        Precision::Single => u64::from((value as f32).to_bits()),
    }
}

pub(super) fn precision(bits: u16) -> Option<Precision> {
    match bits {
        32 => Some(Precision::Single),
        64 => Some(Precision::Double),
        _ => None,
    }
}

/// An integer of `bits`, its last `fraction` bits below the point, as a float; dividing
/// by a power of two adds no rounding.
fn from_integer(value: Expr, signed: bool, bits: u8, fraction: u64, to: Precision) -> Expr {
    let converted = Expr::apply(Operation::IntToFloat { signed, bits, to }, vec![value]);
    if fraction == 0 {
        return converted;
    }
    Expr::apply(
        Operation::FloatDiv(to),
        vec![converted, power_of_two(fraction, to)],
    )
}

fn to_integer(
    value: Expr,
    (signed, rounding): (bool, Rounding),
    bits: u8,
    fraction: u64,
    from: Precision,
) -> Expr {
    let value = if fraction == 0 {
        value
    } else {
        Expr::apply(
            Operation::FloatMul(from),
            vec![value, power_of_two(fraction, from)],
        )
    };
    let op = Operation::FloatToInt {
        signed,
        bits,
        from,
        invalid: Unrepresentable::saturating(Limit::Zero),
        rounding,
    };
    Expr::apply(op, vec![value])
}

/// `f` on each float lane of `bits` of `args`, taken lane by lane: a
/// double in each half, or two singles. A scalar keeps only the lowest.
fn float_lanes(
    (bits, full, scalar): (u8, bool, bool),
    args: &[(Expr, Expr)],
    f: impl Fn(Vec<Expr>) -> Expr,
) -> (Expr, Expr) {
    let half = |part: fn(&(Expr, Expr)) -> Expr| {
        let parts: Vec<Expr> = args.iter().map(part).collect();
        if bits == 64 {
            return f(parts);
        }
        let low = f(parts
            .iter()
            .map(|part| Expr::bin(BinOp::And, part.clone(), Expr::number(0xffff_ffff)))
            .collect());
        if scalar {
            return low;
        }
        let high = f(parts
            .iter()
            .map(|part| Expr::bin(BinOp::Shr, part.clone(), Expr::number(32)))
            .collect());
        Expr::bin(
            BinOp::Or,
            low,
            Expr::bin(BinOp::Shl, high, Expr::number(32)),
        )
    };
    let low = half(|part| part.0.clone());
    let high = if full {
        half(|part| part.1.clone())
    } else {
        Expr::number(0)
    };
    (low, high)
}

/// The float lanes an instruction writes.
struct Shape {
    dest: Vector,
    /// Whether it writes one lane and clears the rest of the register.
    scalar: bool,
    precision: Precision,
}

fn shape(operand: Operand) -> Option<Shape> {
    let (dest, scalar) = match operand {
        Operand::SIMDRegister(..) => {
            let (slot, bits) = simd(operand)?;
            let bits = u8::try_from(bits).ok()?;
            let full = false;
            (Vector { slot, full, bits }, true)
        }
        _ => (vector(operand)?, false),
    };
    Some(Shape {
        dest,
        scalar,
        precision: precision(dest.bits.into())?,
    })
}

fn source(operand: Operand) -> Option<(Expr, Expr)> {
    match operand {
        Operand::SIMDRegister(..) => Some((Expr::reg(simd(operand)?.0, 64), Expr::number(0))),
        operand => source_halves(operand),
    }
}

pub(super) fn lift_float(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use a64::Opcode as O;
    let ops = ins.operands;
    if let Some(form) = integer_conversion(ins.opcode)
        && let Some(bits) = register_width(ops[0])
    {
        let (value, from) = scalar(lifter, ops[1])?;
        let fraction = immediate(ops[2]).unwrap_or(0);
        return lifter.put(ops[0], to_integer(value, form, bits, fraction, from));
    }
    let compare = |lifter: &Lifter| {
        let (a, precision) = scalar(lifter, ops[0])?;
        let b = match ops[1] {
            Operand::ImmediateDouble(_) => Expr::number(0),
            operand => scalar(lifter, operand)?.0,
        };
        Some(Flags::float_compare(a, b, precision))
    };
    match ins.opcode {
        O::FCMP | O::FCMPE => {
            let flags = compare(lifter)?;
            lifter.out.set_flags(Some(flags));
            return Some(());
        }
        // Compare when the condition holds, and otherwise set the flags to the
        // immediate, as ccmp does.
        O::FCCMP | O::FCCMPE => {
            let earlier = lifter.earlier_condition(ops[3]);
            let otherwise = immediate(ops[2])? as u8;
            let flags = compare(lifter)?.chosen_by(earlier, otherwise);
            lifter.out.set_flags(flags);
            return Some(());
        }
        O::FCVT => {
            let ((from, from_bits), (to, bits)) = (simd(ops[1])?, simd(ops[0])?);
            let value = convert(from_bits, bits, lifter.read_simd(from, from_bits))?;
            lifter.write_simd(to, bits, (value, zero()));
            return Some(());
        }
        // An integer a double does not hold is past the range of the halves; one with bits
        // after the point may not be.
        O::SCVTF | O::UCVTF
            if let (Some((slot, 16)), Some(bits)) = (simd(ops[0]), register_width(ops[1])) =>
        {
            let fraction = immediate(ops[2]).unwrap_or(0);
            if bits == 64 && fraction != 0 {
                return None;
            }
            let value = lifter.operand(ops[1], bits)?;
            let signed = ins.opcode == O::SCVTF;
            let double = from_integer(value, signed, bits, fraction, Precision::Double);
            lifter.write_simd(slot, 16, (convert(64, 16, double)?, zero()));
            return Some(());
        }
        // Each lane at half its width, into the low half or, for fcvtn2, the high one.
        O::FCVTN | O::FCVTN2 => {
            let dest = vector(ops[0])?;
            let (low, high) = source(ops[1])?;
            let value = converted_lanes(&[low, high], 2 * dest.bits, dest.bits)?.pop()?;
            write_narrow(lifter, dest, ins.opcode == O::FCVTN2, value);
            return Some(());
        }
        // At twice its width, from the low half or, for fcvtl2, the high one.
        O::FCVTL | O::FCVTL2 => {
            let dest = vector(ops[0])?;
            let (low, high) = source(ops[1])?;
            let half = if ins.opcode == O::FCVTL2 { high } else { low };
            let mut halves = converted_lanes(&[half], dest.bits / 2, dest.bits)?.into_iter();
            lifter.write_vector(dest, halves.next()?, halves.next()?);
            return Some(());
        }
        _ => {}
    }
    let shape = shape(ops[0])?;
    if shape.scalar
        && let Some(value) = scalar_value(lifter, ins, shape.precision)
    {
        let Some(value) = value else {
            lifter.out.stmts.push(Stmt::unsupported(
                "conditional select on flags not modelled here",
            ));
            return Some(());
        };
        lifter.write_simd(shape.dest.slot, shape.dest.bits.into(), (value, zero()));
        return Some(());
    }
    let (low, high) = lanes(ins, &shape)?;
    if shape.scalar {
        lifter.write_simd(shape.dest.slot, shape.dest.bits.into(), (low, high));
    } else {
        lifter.write_vector(shape.dest, low, high);
    }
    Some(())
}

fn zero() -> Expr {
    Expr::number(0)
}

/// A float of `from` bits as one of `to`.
fn convert(from: u16, to: u16, value: Expr) -> Option<Expr> {
    let op = match (precision(from), precision(to)) {
        (Some(from), Some(to)) => Operation::FloatConvert { from, to },
        (None, Some(to)) if from == 16 => Operation::HalfToFloat(to),
        (Some(from), None) if to == 16 => Operation::FloatToHalf(from),
        _ => return None,
    };
    Some(Expr::apply(op, vec![value]))
}

/// The lanes of `from` bits of `halves` as floats of `to`, in as many halves as they fill.
fn converted_lanes(halves: &[Expr], from: u8, to: u8) -> Option<Vec<Expr>> {
    let lanes: Vec<Expr> = halves
        .iter()
        .flat_map(|half| {
            (0..64 / from).map(move |index| {
                let start = index * from;
                let lane = Expr::bin(BinOp::Shr, half.clone(), Expr::number(start.into()));
                if start + from == 64 {
                    lane
                } else {
                    Expr::bin(BinOp::And, lane, Expr::number(mask(from.into())))
                }
            })
        })
        .map(|lane| convert(from.into(), to.into(), lane))
        .collect::<Option<_>>()?;
    let packed = lanes.chunks(usize::from(64 / to)).map(|lanes| {
        (0..)
            .zip(lanes)
            .map(|(index, lane)| {
                let shift = u64::from(to) * index;
                Expr::bin(BinOp::Shl, lane.clone(), Expr::number(shift))
            })
            .reduce(|all, lane| Expr::bin(BinOp::Or, all, lane))
    });
    packed.collect()
}

/// A scalar and its precision; a half as the double that holds it.
fn scalar(lifter: &Lifter, operand: Operand) -> Option<(Expr, Precision)> {
    let (slot, bits) = simd(operand)?;
    let value = lifter.read_simd(slot, bits);
    if bits == 16 {
        return Some((convert(16, 64, value)?, Precision::Double));
    }
    Some((value, precision(bits)?))
}

/// The result of an instruction only scalars have, or none within where it depends on
/// flags that are not known.
fn scalar_value(lifter: &Lifter, ins: &Instruction, precision: Precision) -> Option<Option<Expr>> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let read = |operand| Some(scalar(lifter, operand)?.0);
    let negate = |value| Expr::apply(Operation::FloatNegate(precision), vec![value]);
    Some(Some(match ins.opcode {
        // fmadd d, n, m, a is a + n * m; fmsub negates the product, fnmadd
        // both the product and the addend, and fnmsub the addend.
        O::FMADD | O::FMSUB | O::FNMADD | O::FNMSUB => {
            let (mut n, m, mut a) = (read(ops[1])?, read(ops[2])?, read(ops[3])?);
            if matches!(ins.opcode, O::FMSUB | O::FNMADD) {
                n = negate(n);
            }
            if matches!(ins.opcode, O::FNMADD | O::FNMSUB) {
                a = negate(a);
            }
            Expr::apply(Operation::FloatMulAdd(precision), vec![n, m, a])
        }
        O::FNMUL => negate(Expr::apply(
            Operation::FloatMul(precision),
            vec![read(ops[1])?, read(ops[2])?],
        )),
        O::FCSEL => {
            let Operand::ConditionCode(code) = ops[3] else {
                return None;
            };
            let (then, els) = (read(ops[1])?, read(ops[2])?);
            return Some(lifter.test_code(code).select(then, els));
        }
        O::SCVTF | O::UCVTF => {
            let bits = register_width(ops[1])?;
            let value = lifter.operand(ops[1], bits)?;
            let fraction = immediate(ops[2]).unwrap_or(0);
            from_integer(value, ins.opcode == O::SCVTF, bits, fraction, precision)
        }
        _ => return None,
    }))
}

/// What an instruction compares lanes by, whether it does so in the other order, and
/// whether it takes their absolute values.
fn comparison(opcode: a64::Opcode, p: Precision) -> Option<(Operation, bool, bool)> {
    use a64::Opcode as O;
    Some(match opcode {
        O::FCMEQ => (Operation::FloatEqual(p), false, false),
        O::FCMGE => (Operation::FloatLessEqual(p), true, false),
        O::FCMGT => (Operation::FloatLess(p), true, false),
        O::FCMLE => (Operation::FloatLessEqual(p), false, false),
        O::FCMLT => (Operation::FloatLess(p), false, false),
        O::FACGE => (Operation::FloatLessEqual(p), true, true),
        O::FACGT => (Operation::FloatLess(p), true, true),
        _ => return None,
    })
}

/// The result of an instruction that treats each float lane alike.
fn lanes(ins: &Instruction, shape: &Shape) -> Option<(Expr, Expr)> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let &Shape {
        dest,
        scalar,
        precision: p,
    } = shape;
    let shape = (dest.bits, dest.full, scalar);
    let fraction = immediate(ops[2]).unwrap_or(0);
    if let Some(op) = binary_operation(ins.opcode, p) {
        let args = [source(ops[1])?, source(ops[2])?];
        return Some(float_lanes(shape, &args, |lane| Expr::apply(op, lane)));
    }
    if let Some(op) = unary_operation(ins.opcode, p) {
        return Some(float_lanes(shape, &[source(ops[1])?], |lane| {
            Expr::apply(op, lane)
        }));
    }
    if let Some(form) = integer_conversion(ins.opcode) {
        return Some(float_lanes(shape, &[source(ops[1])?], |mut lane| {
            to_integer(lane.remove(0), form, dest.bits, fraction, p)
        }));
    }
    let abs = |value| Expr::apply(Operation::FloatAbs(p), vec![value]);
    Some(match ins.opcode {
        O::SCVTF | O::UCVTF => float_lanes(shape, &[source(ops[1])?], |mut lane| {
            let signed = ins.opcode == O::SCVTF;
            from_integer(lane.remove(0), signed, dest.bits, fraction, p)
        }),
        O::FABD => {
            let args = [source(ops[1])?, source(ops[2])?];
            float_lanes(shape, &args, |lane| {
                abs(Expr::apply(Operation::FloatSub(p), lane))
            })
        }
        // The product added to the destination, or for fmls the first
        // source negated, rounded once.
        O::FMLA | O::FMLS => {
            let accumulator = (Expr::reg(dest.slot, 64), Expr::reg(dest.slot + 1, 64));
            let args = [source(ops[1])?, source(ops[2])?, accumulator];
            float_lanes(shape, &args, |mut lane| {
                if ins.opcode == O::FMLS {
                    let negated = lane.remove(0);
                    lane.insert(0, Expr::apply(Operation::FloatNegate(p), vec![negated]));
                }
                Expr::apply(Operation::FloatMulAdd(p), lane)
            })
        }
        // All ones where the comparison holds.
        opcode if let Some((op, swapped, absolute)) = comparison(opcode, p) => {
            let args = [source(ops[1])?, source(ops[2])?];
            float_lanes(shape, &args, |mut lane| {
                if swapped {
                    lane.swap(0, 1);
                }
                if absolute {
                    lane = lane.into_iter().map(abs).collect();
                }
                let ones = Expr::number(mask(dest.bits.into()));
                Expr::bin(BinOp::Mul, Expr::apply(op, lane), ones)
            })
        }
        O::FRECPS | O::FRSQRTS => {
            let op = Operation::ReciprocalStep {
                precision: p,
                square_root: ins.opcode == O::FRSQRTS,
            };
            let args = [source(ops[1])?, source(ops[2])?];
            float_lanes(shape, &args, |lane| Expr::apply(op, lane))
        }
        O::FRECPE | O::FRSQRTE if p == Precision::Single => {
            let op = Operation::ReciprocalEstimate {
                square_root: ins.opcode == O::FRSQRTE,
                of: Estimated::Single { flushed: false },
            };
            float_lanes(shape, &[source(ops[1])?], |lane| Expr::apply(op, lane))
        }
        O::URECPE | O::URSQRTE if dest.bits == 32 => {
            let op = Operation::ReciprocalEstimate {
                square_root: ins.opcode == O::URSQRTE,
                of: Estimated::Fraction,
            };
            float_lanes(shape, &[source(ops[1])?], |lane| Expr::apply(op, lane))
        }
        // Neighbouring lanes of the two sources taken as one added, or the
        // two lanes of one source for the scalar form.
        O::FADDP | O::FMAXP | O::FMINP | O::FMAXNMP | O::FMINNMP => {
            let extreme = |larger, numbers| Operation::FloatExtreme {
                precision: p,
                larger,
                numbers,
            };
            let op = match ins.opcode {
                O::FADDP => Operation::FloatAdd(p),
                O::FMAXP => extreme(true, false),
                O::FMINP => extreme(false, false),
                O::FMAXNMP => extreme(true, true),
                _ => extreme(false, true),
            };
            let a = source(ops[1])?;
            if ops[2] == Operand::Nothing {
                let pair = if dest.bits == 64 {
                    vec![a.0, a.1]
                } else {
                    vec![
                        Expr::bin(BinOp::And, a.0.clone(), Expr::number(mask(32))),
                        Expr::bin(BinOp::Shr, a.0, Expr::number(32)),
                    ]
                };
                (Expr::apply(op, pair), zero())
            } else {
                let b = source(ops[2])?;
                let even = unzip(a.clone(), b.clone(), dest.bits, dest.full, LaneParity::Even);
                let odd = unzip(a, b, dest.bits, dest.full, LaneParity::Odd);
                float_lanes(shape, &[even, odd], |lane| Expr::apply(op, lane))
            }
        }
        _ => return None,
    })
}
