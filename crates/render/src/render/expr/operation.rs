use super::memory::copied_load;
use super::{Ctx, binary, integral, print, signed_constant, type_of};
use crate::render::float_conversions::rounding_function;
use crate::render::globals::View;
use crate::render::int::{ALL, Int, Printed, Range};
use crate::render::locals::part_of;
use crate::render::naming::{global_pointer, member_access};
use vlk_ir::ir::{BinOp, Expr, Operation, StringFunction};
use vlk_types::types::{CType, Precision};

pub(super) fn unmasked_float(expr: &Expr, precision: Precision) -> Option<&Expr> {
    let Expr::Bin {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    let Expr::Apply { op, .. } = lhs.as_ref() else {
        return None;
    };
    let kept = vlk_ir::ir::semantics::mask(u32::from(precision.bits()));
    (op.result_precision() == Some(precision)
        && matches!(rhs.as_ref(), Expr::Const(mask) if mask & kept == kept))
    .then_some(lhs.as_ref())
}

/// The text of [`float`] as an operand of an operator with binding strength `parent`.
pub(crate) fn float_operand(
    expr: &Expr,
    precision: Precision,
    ctx: &Ctx<'_>,
    parent: u8,
    right: bool,
) -> String {
    float(expr, precision, ctx).within(parent, right).text
}

/// `expr` as a float of `precision`: a constant reads as the number its bits hold.
pub(crate) fn float(expr: &Expr, precision: Precision, ctx: &Ctx<'_>) -> Printed {
    let value = |text, precedence| Printed::float(text, precision, precedence);
    let expr = unmasked_float(expr, precision).unwrap_or(expr);
    match expr {
        Expr::Const(bits) => {
            let number = match precision {
                Precision::Double => f64::from_bits(*bits),
                Precision::Single => f64::from(f32::from_bits(*bits as u32)),
            };
            if !number.is_finite() {
                return bits_to_float(print(expr, ctx, 64), precision);
            }
            let text = if number == number.trunc() && number.abs() < 1e15 {
                format!("{number:.1}{}", precision.suffix())
            } else {
                format!("{number:e}{}", precision.suffix())
            };
            value(text, 13)
        }
        Expr::Reg { index, width }
            if *width >= precision.bits()
                && let Some((text, known)) = ctx.readonly_floats.get(index)
                && *known == precision =>
        {
            value(text.clone(), 13)
        }
        Expr::Reg { index, width }
            if *width >= precision.bits() && ctx.floats.get(index) == Some(&precision) =>
        {
            value(ctx.register(*index, 64), 13)
        }
        Expr::Apply { op, args } if op.result_precision() == Some(precision) => {
            operation(*op, args, ctx)
        }
        Expr::Apply {
            op: Operation::Undefined,
            args,
        } => operation(Operation::Undefined, args, ctx),
        // A single in a wider register: the bits above it are no part of it.
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if precision == Precision::Single
            && matches!(lhs.as_ref(), Expr::Reg { .. })
            && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) =>
        {
            float(lhs, precision, ctx)
        }
        // RISC-V sets them.
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
        } if precision == Precision::Single
            && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff_0000_0000)) =>
        {
            float(lhs, precision, ctx)
        }
        // Memory read as a float names the float type.
        Expr::Load { addr, width, .. } if u32::from(*width) * 8 == u32::from(precision.bits()) => {
            loaded(addr, *width, precision, ctx)
        }
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } if [then, els]
            .into_iter()
            .any(|arm| is_float(arm, precision, ctx)) =>
        {
            value(
                format!(
                    "({} ? {} : {})",
                    super::condition(*cond, lhs, rhs, ctx),
                    float_operand(then, precision, ctx, 1, false),
                    float_operand(els, precision, ctx, 1, true)
                ),
                13,
            )
        }
        // Of any other value, as of an integer variable, C would convert the number.
        _ => bits_to_float(print(expr, ctx, 64), precision),
    }
}

/// Whether C has a float of `precision` for `expr`, not its bits.
fn is_float(expr: &Expr, precision: Precision, ctx: &Ctx<'_>) -> bool {
    match unmasked_float(expr, precision).unwrap_or(expr) {
        Expr::Reg { index, width } => {
            *width >= precision.bits() && ctx.floats.get(index) == Some(&precision)
        }
        Expr::Load { width, .. } => u32::from(*width) * 8 == u32::from(precision.bits()),
        Expr::Apply { op, .. } => op.result_precision() == Some(precision),
        Expr::Select { then, els, .. } => {
            is_float(then, precision, ctx) || is_float(els, precision, ctx)
        }
        _ => false,
    }
}

fn loaded(addr: &Expr, width: u8, precision: Precision, ctx: &Ctx<'_>) -> Printed {
    let value = |text, precedence| Printed::float(text, precision, precedence);
    let unmasked = super::memory::unmasked_object_address(addr, ctx);
    let addr = unmasked.as_ref();
    if let Some(member) = member_access(addr, width, ctx)
        && member.precision() == Some(precision)
    {
        return value(member.text, 13);
    }
    if let Some(bits) = copied_load(addr, width, ctx) {
        return bits_to_float(Printed::opaque(bits, 12), precision);
    }
    let view = View::Float(precision);
    if let Some(indexed) = crate::render::naming::array_access(addr, view, ctx) {
        return indexed;
    }
    let ty = precision.name();
    match ctx.variable_at(addr) {
        Some(variable) if variable.precision() == Some(precision) => {
            value(variable.name.clone(), 13)
        }
        Some(variable) => value(format!("*({ty} *)&{}", variable.name), 12),
        None => match global_pointer(addr, view, ctx) {
            Some(pointer) => value(crate::render::naming::dereferenced(&pointer), 12),
            None => value(super::dereferenced(ty, addr, ctx), 12),
        },
    }
}

pub(in crate::render) fn bits_to_float(bits: Printed, precision: Precision) -> Printed {
    let (float, integer) = (precision.name(), type_of(precision.bits() / 8, false));
    let bits = bits.address_integer().text;
    Printed::float(
        format!("((union {{ {integer} bits; {float} value; }}){{ .bits = {bits} }}).value"),
        precision,
        13,
    )
}

/// A cast where the input is known to round into the integer type, and
/// otherwise a call of the helper defining every other input's result.
fn float_to_int(op: Operation, value: &Expr, ctx: &Ctx<'_>) -> Printed {
    let Operation::FloatToInt {
        signed,
        bits,
        from,
        rounding,
        ..
    } = op
    else {
        unreachable!("a float-to-integer conversion");
    };
    let (text, precedence) = if !super::conversion::representable(value, op, ctx) {
        let name = crate::render::float_conversions::name(op).expect("a conversion helper");
        (format!("{name}({})", float(value, from, ctx).text), 13)
    } else {
        let ty = type_of(bits / 8, signed);
        let operand = match rounding_function(rounding) {
            None => float_operand(value, from, ctx, 12, false),
            Some(function) => format!(
                "{function}{}({})",
                from.suffix(),
                float(value, from, ctx).text
            ),
        };
        (format!("({ty}){operand}"), 12)
    };
    let bits = u32::from(bits);
    // The IR holds a narrower result with zeros above it, where C extends a
    // signed one with its sign.
    let exact = if signed && bits < 64 { bits } else { ALL };
    Printed::new(text, Int::promoted(bits, signed), exact, precedence)
}

fn zero_count(name: &str, bits: u8, value: &Expr, ctx: &Ctx<'_>) -> Printed {
    let width = u32::from(bits);
    let value = integral(value, ctx, width);
    let value = if bits < 32 {
        format!("(uint{bits}_t){}", value.within(12, false).text)
    } else {
        value.cast(width, /* signed */ false, width).text
    };
    bit_count(format!("__builtin_{name}g({value}, {bits})"))
}

fn bit_count(text: String) -> Printed {
    Printed::new(text, Int::INT, ALL, 13).ranging(Range::Unsigned(7))
}

/// `op` applied to `args`.
pub(super) fn operation(op: Operation, args: &[Expr], ctx: &Ctx<'_>) -> Printed {
    let infix = |precision, symbol: &str, strength| {
        let mut operands = [
            float_operand(&args[0], precision, ctx, strength, false),
            float_operand(&args[1], precision, ctx, strength, true),
        ];
        if precision == Precision::Double {
            // Keep one double operand so C performs the operation in double.
            for index in 0..2 {
                let other = &args[1 - index];
                if (matches!(other, Expr::Const(_)) || is_float(other, precision, ctx))
                    && let Some(value) = implicit_conversion(&args[index], precision, ctx)
                {
                    operands[index] = value.within(strength, index == 1).text;
                    break;
                }
            }
        }
        format!("{} {symbol} {}", operands[0], operands[1])
    };
    let float_infix = |p, symbol, strength| Printed::float(infix(p, symbol, strength), p, strength);
    let comparison = |text, strength| Printed::new(text, Int::INT, ALL, strength);
    let call = |name: &str, precision: Option<Precision>| {
        let parts: Vec<String> = args
            .iter()
            .map(|arg| match precision {
                Some(precision) => float(arg, precision, ctx).text,
                None => integral(arg, ctx, 64).text,
            })
            .collect();
        format!("{name}({})", parts.join(", "))
    };
    let function = |name: &str, p: Precision| {
        Printed::float(call(&format!("{name}{}", p.suffix()), Some(p)), p, 13)
    };
    let cast = |to: Precision, operand: String| {
        Printed::float(format!("({}){operand}", to.name()), to, 12)
    };
    let helper =
        |precision| Printed::opaque(call(&super::super::vector_helpers::name(op), precision), 13);
    match op {
        Operation::FloatAdd(p) => float_infix(p, "+", 10),
        Operation::FloatSub(p) => float_infix(p, "-", 10),
        Operation::FloatMul(p) => float_infix(p, "*", 11),
        Operation::FloatDiv(p) => float_infix(p, "/", 11),
        Operation::FloatEqual(p) => comparison(infix(p, "==", 7), 7),
        Operation::FloatLess(p) => comparison(infix(p, "<", 8), 8),
        Operation::FloatLessEqual(p) => comparison(infix(p, "<=", 8), 8),
        Operation::FloatUnordered(p) => comparison(call("isunordered", Some(p)), 13),
        Operation::FloatSqrt(p) => function("sqrt", p),
        Operation::FloatAbs(p) => function("fabs", p),
        Operation::FloatNegate(p) => {
            let operand = float_operand(&args[0], p, ctx, 12, false);
            // Two signs in a row would be a decrement.
            let text = match unmasked_float(&args[0], p).unwrap_or(&args[0]) {
                Expr::Const(_)
                | Expr::Apply {
                    op: Operation::FloatNegate(_),
                    ..
                } => format!("-({operand})"),
                _ => format!("-{operand}"),
            };
            Printed::float(text, p, 12)
        }
        Operation::FloatMulAdd(p) => function("fma", p),
        Operation::FloatExtreme { precision, .. } => Printed::float(
            call(&super::super::vector_helpers::name(op), Some(precision)),
            precision,
            13,
        ),
        Operation::FloatRound(p, rounding) => {
            function(rounding_function(rounding).unwrap_or("trunc"), p)
        }
        // C does not say whether a copy of a signalling NaN is quiet.
        Operation::FloatQuiet(p) => float(&args[0], p, ctx),
        Operation::IntToFloat { signed, bits, to } => cast(
            to,
            converted_integer(&args[0], bits, signed, ctx)
                .within(12, false)
                .text,
        ),
        Operation::FloatToInt { .. } => float_to_int(op, &args[0], ctx),
        Operation::FloatConvert { from, to } => {
            cast(to, float_operand(&args[0], from, ctx, 12, false))
        }
        Operation::RoundExtended(to) => match super::extended::rounded(to, args, ctx) {
            Some(value) => value,
            None => Printed::float(call(&super::super::vector_helpers::name(op), None), to, 13),
        },
        Operation::Extended(op) => super::extended::operation(op, args, ctx),
        Operation::ExtendSignificand(p) | Operation::ExtendTop(p) => helper(Some(p)),
        Operation::Lanes(vlk_ir::ir::LaneOp::Add, 64) if let [lhs, rhs] = args => binary(
            BinOp::Add,
            (integral(lhs, ctx, 64), lhs),
            (integral(rhs, ctx, 64), rhs),
            64,
            ctx,
        ),
        Operation::Lanes(..)
        | Operation::InterleaveLow(_)
        | Operation::InterleaveHigh(_)
        | Operation::Widen { .. }
        | Operation::Narrow(_)
        | Operation::SignBits(_)
        | Operation::SumLanes(_)
        | Operation::Aes { .. }
        | Operation::Pack { .. }
        | Operation::MultiplyAddPairs
        | Operation::SumAbsoluteDifferences
        | Operation::SumLanesLong { .. }
        | Operation::Crc32 { .. }
        | Operation::GatherBits
        | Operation::ScatterBits
        | Operation::Permute { .. }
        | Operation::Lookup { .. }
        | Operation::Gf2Affine(_)
        | Operation::Compress { .. }
        | Operation::LaneMask(_)
        | Operation::HalfToFloat(_)
        | Operation::FloatToHalf(_)
        | Operation::ReciprocalEstimate { .. } => helper(None),
        Operation::Results => Printed::opaque(call(&vlk_ir::ir::operation_name(op), None), 13),
        Operation::LongDouble(words) => {
            let pair = extended_words(args);
            if let Some(value) = pair
                .as_ref()
                .filter(|_| !vlk_arch::arch::x87_registers(ctx.isa).is_empty())
                .and_then(|[significand, top]| super::extended::known(significand, top, ctx))
            {
                return value;
            }
            if let Some(name) = extended_parameter(args, ctx) {
                return Printed::opaque(name, 13);
            }
            let bits = u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8;
            let parts: Vec<String> = args
                .iter()
                .map(|arg| integral(arg, ctx, bits).text)
                .collect();
            Printed::opaque(
                format!(
                    "(union {{ uint{bits}_t words[{words}]; long double value; }}){{ {{ {} }} }}.value",
                    parts.join(", ")
                ),
                13,
            )
        }
        Operation::VaList => Printed::opaque(super::super::variadic::address(ctx), 13),
        Operation::String(function) => string_function(function, args, ctx),
        // Any value would do; the comment says none was meant.
        Operation::Undefined => Printed::opaque("0 /* undefined */".to_owned(), 13),
        Operation::CountLeadingZeros(bits) => zero_count("clz", bits, &args[0], ctx),
        Operation::CountTrailingZeros(bits) => zero_count("ctz", bits, &args[0], ctx),
        Operation::PopCount(bits) => {
            let (suffix, width) = if bits == 64 { ("ll", 64) } else { ("", 32) };
            bit_count(format!(
                "__builtin_popcount{suffix}({})",
                integral(&args[0], ctx, width).text
            ))
        }
        Operation::ReverseBits(bits) => Printed::new(
            format!(
                "__builtin_bitreverse{bits}({})",
                integral(&args[0], ctx, u32::from(bits)).text
            ),
            Int::promoted(u32::from(bits), false),
            ALL,
            13,
        ),
        Operation::WideDivide { .. } => wide_division(op, args, ctx),
    }
}

fn string_function(function: StringFunction, args: &[Expr], ctx: &Ctx<'_>) -> Printed {
    let string = |value: &Expr| {
        let text = CType::pointer_to(CType::Named("const char".to_owned()));
        let printed = super::print_value_at(value, ctx, 64, false);
        super::super::conformed(value, printed, Some(&text), ctx).text
    };
    match (function, args) {
        (StringFunction::Length, [text]) => Printed::new(
            format!("__builtin_strlen({})", string(text)),
            Int::U64,
            ALL,
            13,
        ),
        (StringFunction::Find, [text, byte]) => Printed::pointer(
            format!(
                "__builtin_strchr({}, {})",
                string(text),
                integral(byte, ctx, 32).text
            ),
            13,
            Some(CType::Named("char".to_owned())),
        ),
        (StringFunction::Compare, [left, right]) => Printed::new(
            format!("__builtin_strcmp({}, {})", string(left), string(right)),
            Int::INT,
            64,
            13,
        ),
        (StringFunction::CompareCounted, [left, right, count]) => Printed::new(
            format!(
                "__builtin_strncmp({}, {}, {})",
                string(left),
                string(right),
                integral(count, ctx, 64).text
            ),
            Int::INT,
            64,
            13,
        ),
        _ => unreachable!("the arguments of a string function"),
    }
}

/// A division of the dividend whose halves are the first two of `args`. C
/// has to see its low half without a sign, and the whole of it and the
/// divisor with that of the division.
fn wide_division(op: Operation, args: &[Expr], ctx: &Ctx<'_>) -> Printed {
    let Operation::WideDivide {
        signed,
        remainder,
        bits,
    } = op
    else {
        unreachable!("a wide division");
    };
    let bits = u32::from(bits);
    let part = |value: &Expr, signed: bool| {
        let printed = integral(value, ctx, bits);
        let fits = if signed {
            printed.signed_bits()
        } else {
            printed.unsigned_bits()
        };
        if fits <= bits && printed.exact >= bits {
            printed
        } else {
            printed.cast(bits, signed, bits)
        }
    };
    let (wide, whole) = match bits {
        64 => ("__int128", "unsigned __int128"),
        32 => ("int64_t", "uint64_t"),
        16 => ("int32_t", "uint32_t"),
        _ => ("int16_t", "uint16_t"),
    };
    let dividend = format!(
        "({whole}){} << {bits} | {}",
        part(&args[0], false).within(12, false).text,
        part(&args[1], false).within(4, true).text
    );
    let dividend = if signed {
        format!("({wide})({dividend})")
    } else {
        format!("({dividend})")
    };
    let divisor = match &args[2] {
        Expr::Const(value) if signed => signed_constant(*value, bits),
        divisor => part(divisor, signed),
    };
    // The IR holds a narrower result with zeros above it, where C extends a
    // signed one with its sign.
    let exact = if signed && bits < 64 { bits } else { ALL };
    Printed::new(
        format!(
            "{dividend} {} {}",
            if remainder { "%" } else { "/" },
            divisor.within(11, true).text
        ),
        Int {
            bits: (2 * bits).max(32),
            signed: signed || bits < 16,
        },
        bits,
        11,
    )
    .cast(bits, signed, exact)
}

/// The float whose widened significand and top `args` are, with its precision.
pub(super) fn widened(args: &[Expr]) -> Option<(Precision, &Expr)> {
    let [
        Expr::Apply {
            op: Operation::ExtendSignificand(from),
            args: value,
        },
        Expr::Apply {
            op: Operation::ExtendTop(other),
            args: same,
        },
    ] = args
    else {
        return None;
    };
    (from == other && value == same).then(|| (*from, &value[0]))
}

/// The significand and top of the extended value whose words in memory `args`
/// are.
pub(in crate::render) fn extended_words(args: &[Expr]) -> Option<[Expr; 2]> {
    match args {
        [significand, top] => Some([significand.clone(), top.clone()]),
        [
            low,
            Expr::Bin {
                op: BinOp::Shr,
                lhs: significand,
                rhs,
            },
            top,
        ] if **rhs == Expr::Const(32) => {
            let low = match low {
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } if **rhs == Expr::Const(0xffff_ffff) => lhs,
                low => low,
            };
            (low == significand.as_ref()).then(|| [low.clone(), top.clone()])
        }
        _ => None,
    }
}

/// The `long double` parameter whose ten bytes `args` load, in order.
pub(super) fn extended_parameter(args: &[Expr], ctx: &Ctx<'_>) -> Option<String> {
    let mut start = None;
    let mut loaded = 0;
    for arg in args {
        let (addr, width) = whole_load(arg)?;
        let (base, offset) = vlk_ir::ir::memory::split_offset(addr);
        let (_, first, from, _) = *start.get_or_insert((addr, base, offset, width));
        if (base, offset) != (first, from + loaded) {
            return None;
        }
        loaded += i64::from(width);
    }
    let (addr, _, _, width) = start.filter(|_| loaded == 10)?;
    let read = ctx.named_at(addr)?;
    ctx.ir
        .stack_params
        .iter()
        .find(|param| param.ty.is_long_double() && *read == part_of(&param.name, width, 0))
        .map(|param| param.name.clone())
}

/// The address and width of an unsigned load, under a mask that keeps all of it.
pub(super) fn whole_load(expr: &Expr) -> Option<(&Expr, u8)> {
    match expr {
        Expr::Load {
            addr,
            width,
            signed: false,
        } => Some((addr, *width)),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let (addr, width) = whole_load(lhs)?;
            let kept = vlk_ir::ir::semantics::mask(u32::from(width) * 8);
            matches!(rhs.as_ref(), Expr::Const(mask) if mask & kept == kept)
                .then_some((addr, width))
        }
        _ => None,
    }
}

/// `expr` where C converts it to a float of `precision`, as an assignment does: a
/// conversion of its own is left out.
pub(in crate::render) fn float_assignment(
    expr: &Expr,
    precision: Precision,
    ctx: &Ctx<'_>,
) -> Printed {
    implicit_conversion(expr, precision, ctx).unwrap_or_else(|| float(expr, precision, ctx))
}

/// `value` as the integer of `bits` bits a conversion to a float reads.
fn converted_integer(value: &Expr, bits: u8, signed: bool, ctx: &Ctx<'_>) -> Printed {
    let bits = u32::from(bits);
    let operand = integral(value, ctx, bits);
    if operand.ty == (Int { bits, signed }) && operand.exact >= bits {
        operand
    } else {
        operand.cast(bits, signed, bits)
    }
}

/// What the conversion `expr` makes to a float of `precision` converts.
fn implicit_conversion(expr: &Expr, precision: Precision, ctx: &Ctx<'_>) -> Option<Printed> {
    let Expr::Apply { op, args } = expr else {
        return None;
    };
    match op {
        Operation::FloatConvert { from, to } if *to == precision => {
            Some(float(&args[0], *from, ctx))
        }
        Operation::RoundExtended(to) if *to == precision => match widened(args) {
            Some((from, value)) => Some(float(value, from, ctx)),
            None => extended_parameter(args, ctx).map(|name| Printed::opaque(name, 13)),
        },
        Operation::FloatQuiet(of) if *of == precision => {
            implicit_conversion(&args[0], precision, ctx)
        }
        Operation::IntToFloat { signed, bits, to } if *to == precision => {
            Some(converted_integer(&args[0], *bits, *signed, ctx))
        }
        _ => None,
    }
}

pub(in crate::render) fn float_bits(value: String, precision: Precision) -> Printed {
    let (float, integer) = (precision.name(), type_of(precision.bits() / 8, false));
    Printed::new(
        format!("((union {{ {float} value; {integer} bits; }}){{ .value = {value} }}).bits"),
        Int::promoted(u32::from(precision.bits()), false),
        ALL,
        13,
    )
    .ranging(Range::Unsigned(u32::from(precision.bits())))
}

pub(super) fn is_comparison(op: Operation) -> bool {
    matches!(
        op,
        Operation::FloatEqual(_)
            | Operation::FloatLess(_)
            | Operation::FloatLessEqual(_)
            | Operation::FloatUnordered(_)
            | Operation::Extended(
                vlk_ir::ir::ExtendedOp::Equal
                    | vlk_ir::ir::ExtendedOp::Less
                    | vlk_ir::ir::ExtendedOp::LessEqual
                    | vlk_ir::ir::ExtendedOp::Unordered,
            )
    )
}
