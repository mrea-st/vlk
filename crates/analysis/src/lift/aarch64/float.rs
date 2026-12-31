use super::{
    BinOp, Cond, Expr, Flags, Instruction, LaneParity, Lifter, Operand, Operation, Precision,
    Rounding, Stmt, Vector, a64, immediate, register_width, simd, source_halves, unzip, vector,
    write_narrow,
};
use crate::lift::lanes::{computed_as, computed_from};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{Estimated, Limit, Unrepresentable};

/// `current` is the mode in force.
fn unary_operation(
    opcode: a64::Opcode,
    precision: Precision,
    current: Rounding,
) -> Option<Operation> {
    use a64::Opcode as O;
    Some(match opcode {
        O::FABS => Operation::FloatAbs(precision),
        O::FNEG => Operation::FloatNegate(precision),
        O::FSQRT => Operation::FloatSqrt(precision),
        O::FRINTA => Operation::FloatRound(precision, Rounding::NearestAway),
        O::FRINTM => Operation::FloatRound(precision, Rounding::Down),
        O::FRINTP => Operation::FloatRound(precision, Rounding::Up),
        O::FRINTZ => Operation::FloatRound(precision, Rounding::TowardZero),
        O::FRINTN => Operation::FloatRound(precision, Rounding::NearestEven),
        O::FRINTX | O::FRINTI => Operation::FloatRound(precision, current),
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
    divided(converted, fraction, to)
}

fn divided(value: Expr, fraction: u64, precision: Precision) -> Expr {
    if fraction == 0 {
        return value;
    }
    Expr::apply(
        Operation::FloatDiv(precision),
        vec![value, power_of_two(fraction, precision)],
    )
}

/// An integer of 64 bits as a double, one that no double holds as the neighbour whose last
/// bit is set, so that rounding it to fewer bits gives what rounding once does.
fn integer_to_odd(value: Expr, signed: bool) -> Expr {
    let (bits, to) = (64, Precision::Double);
    let narrow = Operation::IntToFloat { signed, bits, to }.rounded(Rounding::TowardZero);
    let double = Expr::apply(narrow, vec![value.clone()]);
    let form = (signed, Rounding::TowardZero);
    let back = to_integer(double.clone(), form, bits, 0, to);
    let inexact = Expr::holds(Cond::Ne, 64, back, value);
    Expr::bin(BinOp::Or, double, inexact)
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

/// `f` on the bits of each lane of `bits` of `args`. A scalar keeps only the lowest.
fn bit_lanes(
    (bits, full, scalar): (u8, bool, bool),
    args: &[(Expr, Expr)],
    f: impl Fn(Vec<Expr>) -> Expr,
) -> (Expr, Expr) {
    let half = |part: fn(&(Expr, Expr)) -> Expr| {
        let count = if scalar { 1 } else { 64 / bits };
        let lanes = (0..count)
            .map(|index| {
                f(args
                    .iter()
                    .map(|arg| lane(part(arg), index, bits))
                    .collect())
            })
            .collect();
        packed(lanes, bits)
    };
    let low = half(|part| part.0.clone());
    let high = if full {
        half(|part| part.1.clone())
    } else {
        Expr::number(0)
    };
    (low, high)
}

/// The same on the floats of the lanes, for a float. One of half precision is computed as
/// a double and rounded again, which gives what rounding once does.
fn float_lanes(
    shape: (u8, bool, bool),
    args: &[(Expr, Expr)],
    f: impl Fn(Vec<Expr>) -> Expr,
) -> (Expr, Expr) {
    bit_lanes(shape, args, |lane| {
        narrowed(shape.0, f(widened(shape.0, lane)))
    })
}

/// What `op` gives on the bits of lanes of `bits`.
fn operation(op: Operation, bits: u8, mut lane: Vec<Expr>) -> Expr {
    match op {
        // They keep a NaN as it is.
        Operation::FloatNegate(_) if bits == 16 => {
            Expr::bin(BinOp::Xor, lane.remove(0), Expr::number(0x8000))
        }
        Operation::FloatAbs(_) if bits == 16 => {
            Expr::bin(BinOp::And, lane.remove(0), Expr::number(0x7fff))
        }
        _ => narrowed(bits, Expr::apply(op, widened(bits, lane))),
    }
}

fn widened(bits: u8, lane: Vec<Expr>) -> Vec<Expr> {
    computed_as(bits.into(), lane)
}

fn narrowed(bits: u8, value: Expr) -> Expr {
    computed_from(bits.into(), value, Rounding::NearestEven)
}

/// Lane `index` of `bits` of a 64-bit half.
fn lane(half: Expr, index: u8, bits: u8) -> Expr {
    let start = index * bits;
    let lane = Expr::bin(BinOp::Shr, half, Expr::number(start.into()));
    if start + bits == 64 {
        lane
    } else {
        Expr::bin(BinOp::And, lane, Expr::number(mask(bits.into())))
    }
}

/// The lanes of `bits` side by side in a 64-bit half.
fn packed(lanes: Vec<Expr>, bits: u8) -> Expr {
    (0..)
        .zip(lanes)
        .map(|(index, lane)| {
            let shift = u64::from(bits) * index;
            Expr::bin(BinOp::Shl, lane, Expr::number(shift))
        })
        .reduce(|all, lane| Expr::bin(BinOp::Or, all, lane))
        .unwrap_or(Expr::number(0))
}

/// The lanes of `bits` of a vector, the lowest first.
fn every_lane((low, high): (Expr, Expr), bits: u8, full: bool) -> Vec<Expr> {
    let halves = if full { vec![low, high] } else { vec![low] };
    halves
        .into_iter()
        .flat_map(|half| (0..64 / bits).map(move |index| lane(half.clone(), index, bits)))
        .collect()
}

/// The vector such lanes make.
fn gathered(lanes: &[Expr], bits: u8) -> (Expr, Expr) {
    let mut halves = lanes
        .chunks(usize::from(64 / bits))
        .map(|lanes| packed(lanes.to_vec(), bits));
    let mut half = || halves.next().unwrap_or(zero());
    (half(), half())
}

/// The float lanes an instruction writes.
struct Shape {
    dest: Vector,
    /// Whether it writes one lane and clears the rest of the register.
    scalar: bool,
    /// What its lanes are computed in: for halves, doubles.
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
        precision: if dest.bits == 16 {
            Precision::Double
        } else {
            precision(dest.bits.into())?
        },
    })
}

/// `fjcvtzs`: the low 32 bits of a double without its fraction, however large, or zero for an
/// infinity or a NaN. The zero flag tells whether they are the double itself.
fn wrapped_integer(lifter: &mut Lifter, ops: [Operand; 4]) -> Option<()> {
    let precision = Precision::Double;
    let value = Expr::reg(simd(ops[1])?.0, 64);
    let moved = Expr::bin(BinOp::Shr, value.clone(), Expr::number(52));
    let exponent = Expr::bin(BinOp::And, moved, Expr::number(0x7ff));
    // From 2^63 on the fraction ends above the point.
    let shift = Expr::bin(BinOp::Sub, exponent.clone(), Expr::number(1075));
    let fraction = Expr::bin(BinOp::And, value.clone(), Expr::number(mask(52)));
    let fraction = Expr::bin(BinOp::Or, fraction, Expr::number(1 << 52));
    let magnitude = Expr::bin(BinOp::Shl, fraction, shift.clone());
    let negated = Expr::bin(BinOp::Sub, zero(), magnitude.clone());
    let sign = Expr::bin(BinOp::Shr, value.clone(), Expr::number(63));
    let large = Expr::select(Cond::Ne, 64, sign, zero(), negated, magnitude);
    let large = Expr::select(Cond::Cc, 64, shift, Expr::number(32), large, zero());
    let form = (true, Rounding::TowardZero);
    let small = to_integer(value.clone(), form, 64, 0, precision);
    let result = Expr::select(Cond::Cc, 64, exponent, Expr::number(1086), small, large);
    let result = lifter.hold(Expr::bin(BinOp::And, result, Expr::number(mask(32))));
    let back = Operation::IntToFloat {
        signed: true,
        bits: 32,
        to: precision,
    };
    let back = Expr::apply(back, vec![result.clone()]);
    let exact = Expr::holds(Cond::Eq, 64, back, value);
    let exact = Expr::bin(BinOp::Shl, exact, Expr::number(6));
    let no_carry = Expr::number(1);
    let byte = Expr::bin(BinOp::Or, exact, no_carry);
    lifter
        .out
        .set_flags(Some(Flags::stored(byte, Some(zero()))));
    lifter.put(ops[0], result)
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
    let current = match ins.opcode {
        O::FRINTX | O::FRINTI | O::FRINT32X | O::FRINT64X => lifter.out.current_rounding(),
        // What stands for these rounds to the nearest alone.
        O::FRECPE | O::FRECPS | O::FRSQRTS
            if lifter.out.control.rounding != Some(Rounding::NearestEven) =>
        {
            return None;
        }
        _ => Rounding::NearestEven,
    };
    if let Some(form) = integer_conversion(ins.opcode)
        && let Some(bits) = register_width(ops[0])
    {
        let (value, from) = scalar(lifter, ops[1])?;
        let fraction = immediate(ops[2]).unwrap_or(0);
        return lifter.put(ops[0], to_integer(value, form, bits, fraction, from));
    }
    if ins.opcode == O::FJCVTZS {
        return wrapped_integer(lifter, ops);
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
        // Each lane at half its width, into the low half or, for fcvtn2, the high one.
        O::FCVTN | O::FCVTN2 => {
            let dest = vector(ops[0])?;
            let (low, high) = source(ops[1])?;
            let value = converted_lanes(&[low, high], 2 * dest.bits, dest.bits)?.pop()?;
            write_narrow(lifter, dest, ins.opcode == O::FCVTN2, value);
            return Some(());
        }
        O::FCVTXN | O::FCVTXN2 => {
            if let Some((slot, 32)) = simd(ops[0]) {
                let value = to_odd(lifter.read_simd(simd(ops[1])?.0, 64));
                lifter.write_simd(slot, 32, (value, zero()));
            } else {
                let (low, high) = source(ops[1])?;
                let value = packed(vec![to_odd(low), to_odd(high)], 32);
                write_narrow(lifter, vector(ops[0])?, ins.opcode == O::FCVTXN2, value);
            }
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
        let bits = shape.dest.bits;
        // It chooses bits, whatever float they are.
        let value = if ins.opcode == O::FCSEL {
            value
        } else {
            narrowed(bits, value)
        };
        lifter.write_simd(shape.dest.slot, bits.into(), (value, zero()));
        return Some(());
    }
    let (low, high) = lanes(ins, &shape, current)?;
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
        (None, Some(to)) if from == 16 => Operation::HalfToFloat { to, quiet: true },
        (Some(from), None) if to == 16 => Operation::FloatToHalf(from),
        _ => return None,
    };
    Some(Expr::apply(op, vec![value]))
}

/// The lanes of `from` bits of `halves` as floats of `to`, in as many halves as they fill.
fn converted_lanes(halves: &[Expr], from: u8, to: u8) -> Option<Vec<Expr>> {
    let lanes: Vec<Expr> = halves
        .iter()
        .flat_map(|half| (0..64 / from).map(move |index| lane(half.clone(), index, from)))
        .map(|lane| convert(from.into(), to.into(), lane))
        .collect::<Option<_>>()?;
    let halves = lanes.chunks(usize::from(64 / to));
    Some(halves.map(|lanes| packed(lanes.to_vec(), to)).collect())
}

/// A double as a single, one that no single holds as the neighbour whose last bit is set.
fn to_odd(value: Expr) -> Expr {
    let (from, to) = (Precision::Double, Precision::Single);
    let narrow = Operation::FloatConvert { from, to }.rounded(Rounding::TowardZero);
    let single = Expr::apply(narrow, vec![value.clone()]);
    let widen = Operation::FloatConvert { from: to, to: from };
    let back = Expr::apply(widen, vec![single.clone()]);
    let less = |a, b| Expr::apply(Operation::FloatLess(from), vec![a, b]);
    let inexact = Expr::bin(
        BinOp::Or,
        less(back.clone(), value.clone()),
        less(value, back),
    );
    Expr::bin(BinOp::Or, single, inexact)
}

/// The product, but two with its sign for an infinity times zero.
fn product_extended(p: Precision, lane: Vec<Expr>) -> Expr {
    let sign = 1 << (p.bits() - 1);
    let signs = Expr::bin(BinOp::Xor, lane[0].clone(), lane[1].clone());
    let signs = Expr::bin(BinOp::And, signs, Expr::number(sign));
    let two = Expr::bin(BinOp::Or, signs, Expr::number(pattern(2.0, p)));
    let unordered = |args| Expr::apply(Operation::FloatUnordered(p), args);
    let product = Expr::apply(Operation::FloatMul(p), lane.clone());
    let numbers = Expr::bin(BinOp::Xor, unordered(lane), Expr::number(1));
    let none = unordered(vec![product.clone(), product.clone()]);
    Expr::select(
        Cond::Ne,
        64,
        Expr::bin(BinOp::And, none, numbers),
        Expr::number(0),
        two,
        product,
    )
}

/// The sums or the products of complex numbers, each in two lanes, the real part first. The
/// second one is turned by `rotation` degrees; a product takes one part of the first, and
/// is added to the destination.
fn complex(ins: &Instruction, shape: &Shape, rotation: u64) -> Option<(Expr, Expr)> {
    let &Shape {
        dest, precision, ..
    } = shape;
    let lanes = |source| widened(dest.bits, every_lane(source, dest.bits, dest.full));
    let a = lanes(source(ins.operands[1])?);
    let b = lanes(match ins.operands[2] {
        // An index counts pairs.
        Operand::SIMDRegisterElementsLane(size, number, element, index) => {
            let pair = match element {
                a64::SIMDSizeCode::H => a64::SIMDSizeCode::S,
                a64::SIMDSizeCode::S => a64::SIMDSizeCode::D,
                _ => return None,
            };
            source(Operand::SIMDRegisterElementsLane(size, number, pair, index))?
        }
        operand => source(operand)?,
    });
    let old = lanes(dest.halves());
    let crossed = usize::from(!rotation.is_multiple_of(180));
    let results: Vec<Expr> = (0..a.len())
        .map(|index| {
            let (real, imaginary) = (index & !1, index & 1);
            let mut turned = b[real + (imaginary ^ crossed)].clone();
            let negative = match rotation {
                0 => false,
                90 => imaginary == 0,
                180 => true,
                _ => imaginary != 0,
            };
            if negative {
                turned = Expr::apply(Operation::FloatNegate(precision), vec![turned]);
            }
            let value = if ins.opcode == a64::Opcode::FCADD {
                let args = vec![a[index].clone(), turned];
                Expr::apply(Operation::FloatAdd(precision), args)
            } else {
                let args = vec![a[real + crossed].clone(), turned, old[index].clone()];
                Expr::apply(Operation::FloatMulAdd(precision), args)
            };
            narrowed(dest.bits, value)
        })
        .collect();
    Some(gathered(&results, dest.bits))
}

/// The products of halves, of the upper ones of the sources with `upper`, added to singles,
/// each rounded once.
fn widening_products(
    ins: &Instruction,
    dest: Vector,
    (upper, subtracted): (bool, bool),
) -> Option<(Expr, Expr)> {
    let single = Precision::Single;
    let widen = Operation::HalfToFloat {
        to: single,
        quiet: false,
    };
    let halves = |operand| {
        let lanes = every_lane(source(operand)?, 16, dest.full);
        let count = lanes.len() / 2;
        let start = if upper { count } else { 0 };
        let used = lanes.into_iter().skip(start).take(count);
        Some(used.map(move |lane| Expr::apply(widen, vec![lane])))
    };
    let old = every_lane(dest.halves(), 32, dest.full);
    let sums: Vec<Expr> = halves(ins.operands[1])?
        .zip(halves(ins.operands[2])?)
        .zip(old)
        .map(|((mut a, b), old)| {
            if subtracted {
                a = Expr::apply(Operation::FloatNegate(single), vec![a]);
            }
            Expr::apply(Operation::FloatMulAdd(single), vec![a, b, old])
        })
        .collect();
    Some(gathered(&sums, 32))
}

/// The float of `bits` with each bit of the exponent inverted and no fraction, or for a zero
/// or a subnormal the largest power of two; a NaN is made quiet.
fn exponent_inverted(bits: u8, value: Expr) -> Expr {
    let fraction = match bits {
        16 => 10,
        32 => 23,
        _ => 52,
    };
    let sign = 1u64 << (bits - 1);
    let infinity = (sign - 1) & !mask(fraction);
    let and = |value, bits| Expr::bin(BinOp::And, value, Expr::number(bits));
    let exponent = and(value.clone(), infinity);
    let inverted = Expr::bin(BinOp::Xor, value.clone(), Expr::number(infinity));
    let number = Expr::select(
        Cond::Eq,
        64,
        exponent,
        zero(),
        Expr::bin(
            BinOp::Or,
            and(value.clone(), sign),
            Expr::number(infinity - (1 << fraction)),
        ),
        and(inverted, sign | infinity),
    );
    Expr::select(
        Cond::Hi,
        64,
        and(value.clone(), sign - 1),
        Expr::number(infinity),
        Expr::bin(BinOp::Or, value, Expr::number(1 << (fraction - 1))),
        number,
    )
}

/// A scalar and its precision; a half as the double that holds it.
fn scalar(lifter: &Lifter, operand: Operand) -> Option<(Expr, Precision)> {
    let (slot, bits) = simd(operand)?;
    let value = lifter.read_simd(slot, bits);
    if bits == 16 {
        let value = computed_as(16, vec![value]).pop()?;
        return Some((value, Precision::Double));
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
            let bits = |operand| simd(operand).map(|(slot, bits)| lifter.read_simd(slot, bits));
            let (then, els) = (bits(ops[1])?, bits(ops[2])?);
            return Some(lifter.test_code(code).select(then, els));
        }
        O::SCVTF | O::UCVTF => {
            let bits = register_width(ops[1])?;
            let value = lifter.operand(ops[1], bits)?;
            let fraction = immediate(ops[2]).unwrap_or(0);
            // A double may round what the half would round again. One that does so for an
            // integer is past the range of the halves.
            if bits == 64 && fraction != 0 && simd(ops[0])?.1 == 16 {
                let double = integer_to_odd(value, ins.opcode == O::SCVTF);
                return Some(Some(divided(double, fraction, precision)));
            }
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
fn lanes(ins: &Instruction, whole: &Shape, current: Rounding) -> Option<(Expr, Expr)> {
    use a64::Opcode as O;
    let ops = ins.operands;
    let &Shape {
        dest,
        scalar,
        precision: p,
    } = whole;
    let shape = (dest.bits, dest.full, scalar);
    let fraction = immediate(ops[2]).unwrap_or(0);
    match ins.opcode {
        O::FCADD | O::FCMLA => return complex(ins, whole, immediate(ops[3])?),
        O::FMLAL => return widening_products(ins, dest, (false, false)),
        O::FMLAL2 => return widening_products(ins, dest, (true, false)),
        O::FMLSL => return widening_products(ins, dest, (false, true)),
        O::FMLSL2 => return widening_products(ins, dest, (true, true)),
        _ => {}
    }
    if let Some(op) = binary_operation(ins.opcode, p) {
        let args = [source(ops[1])?, source(ops[2])?];
        return Some(bit_lanes(shape, &args, |lane| {
            operation(op, dest.bits, lane)
        }));
    }
    if let Some(op) = unary_operation(ins.opcode, p, current) {
        return Some(bit_lanes(shape, &[source(ops[1])?], |lane| {
            operation(op, dest.bits, lane)
        }));
    }
    if let Some(form) = integer_conversion(ins.opcode) {
        return Some(bit_lanes(shape, &[source(ops[1])?], |lane| {
            let value = widened(dest.bits, lane).remove(0);
            to_integer(value, form, dest.bits, fraction, p)
        }));
    }
    let abs = |value| Expr::apply(Operation::FloatAbs(p), vec![value]);
    Some(match ins.opcode {
        O::SCVTF | O::UCVTF => bit_lanes(shape, &[source(ops[1])?], |mut lane| {
            let signed = ins.opcode == O::SCVTF;
            let value = from_integer(lane.remove(0), signed, dest.bits, fraction, p);
            narrowed(dest.bits, value)
        }),
        O::FRINT32X | O::FRINT32Z | O::FRINT64X | O::FRINT64Z => {
            let (bits, rounding) = match ins.opcode {
                O::FRINT32X => (32, current),
                O::FRINT32Z => (32, Rounding::TowardZero),
                O::FRINT64X => (64, current),
                _ => (64, Rounding::TowardZero),
            };
            let limit = 2f64.powi(bits - 1);
            let least = Expr::number(pattern(-limit, p));
            float_lanes(shape, &[source(ops[1])?], |lane| {
                let value = Expr::apply(Operation::FloatRound(p, rounding), lane);
                let holds = |op, a, b| Expr::apply(op, vec![a, b]);
                let within = Expr::bin(
                    BinOp::And,
                    holds(Operation::FloatLessEqual(p), least.clone(), value.clone()),
                    holds(
                        Operation::FloatLess(p),
                        value.clone(),
                        Expr::number(pattern(limit, p)),
                    ),
                );
                Expr::select(Cond::Ne, 64, within, zero(), value, least.clone())
            })
        }
        O::FMULX => {
            let args = [source(ops[1])?, source(ops[2])?];
            float_lanes(shape, &args, |lane| product_extended(p, lane))
        }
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
            bit_lanes(shape, &args, |lane| {
                let mut lane = widened(dest.bits, lane);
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
        O::FRECPX => bit_lanes(shape, &[source(ops[1])?], |mut lane| {
            exponent_inverted(dest.bits, lane.remove(0))
        }),
        // The estimate has fewer bits than a half, and its table is the same.
        O::FRECPE | O::FRSQRTE if dest.bits == 16 => {
            let (single, half) = (Precision::Single, Operation::FloatToHalf(Precision::Single));
            let widen = Operation::HalfToFloat {
                to: single,
                quiet: true,
            };
            let estimate = Operation::ReciprocalEstimate {
                square_root: ins.opcode == O::FRSQRTE,
                of: Estimated::Single { flushed: false },
            };
            bit_lanes(shape, &[source(ops[1])?], |lane| {
                [widen, estimate, half]
                    .into_iter()
                    .fold(lane, |lane, op| vec![Expr::apply(op, lane)])
                    .remove(0)
            })
        }
        O::FRECPE | O::FRSQRTE => {
            let op = Operation::ReciprocalEstimate {
                square_root: ins.opcode == O::FRSQRTE,
                of: match p {
                    Precision::Single => Estimated::Single { flushed: false },
                    Precision::Double => Estimated::Double,
                },
            };
            bit_lanes(shape, &[source(ops[1])?], |lane| Expr::apply(op, lane))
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
                    vec![lane(a.0.clone(), 0, dest.bits), lane(a.0, 1, dest.bits)]
                };
                (operation(op, dest.bits, pair), zero())
            } else {
                let b = source(ops[2])?;
                let even = unzip(a.clone(), b.clone(), dest.bits, dest.full, LaneParity::Even);
                let odd = unzip(a, b, dest.bits, dest.full, LaneParity::Odd);
                bit_lanes(shape, &[even, odd], |lane| operation(op, dest.bits, lane))
            }
        }
        O::FMAXV | O::FMINV | O::FMAXNMV | O::FMINNMV => {
            let op = Operation::FloatExtreme {
                precision: p,
                larger: matches!(ins.opcode, O::FMAXV | O::FMAXNMV),
                numbers: matches!(ins.opcode, O::FMAXNMV | O::FMINNMV),
            };
            let from = vector(ops[1])?;
            let mut values = every_lane(source(ops[1])?, from.bits, from.full);
            while values.len() > 1 {
                values = values
                    .chunks(2)
                    .map(|pair| operation(op, from.bits, pair.to_vec()))
                    .collect();
            }
            (values.pop()?, zero())
        }
        _ => return None,
    })
}
