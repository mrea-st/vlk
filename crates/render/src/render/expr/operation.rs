use super::memory::copied_load;
use super::{
    Ctx, binary, integral, operand, precedence, print, render_expr, signed_constant, type_of,
};
use crate::render::globals::View;
use crate::render::int::{ALL, Int, Printed, Range};
use crate::render::locals::part_of;
use crate::render::naming::{global_pointer, member_access};
use vlk_ir::ir::{BinOp, Expr, Operation, Rounding};
use vlk_types::types::Precision;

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

/// An argument of a floating-point operation: a constant reads as the
/// number its bits hold.
pub(crate) fn float_operand(
    expr: &Expr,
    precision: Precision,
    ctx: &Ctx<'_>,
    parent: u8,
    right: bool,
) -> String {
    if let Some(value) = unmasked_float(expr, precision) {
        return float_operand(value, precision, ctx, parent, right);
    }
    match expr {
        Expr::Const(bits) => {
            let value = match precision {
                Precision::Double => f64::from_bits(*bits),
                Precision::Single => f64::from(f32::from_bits(*bits as u32)),
            };
            if !value.is_finite() {
                return bits_to_float(print(expr, ctx, 64), precision);
            }
            let text = if value == value.trunc() && value.abs() < 1e15 {
                format!("{value:.1}")
            } else {
                format!("{value:e}")
            };
            if precision == Precision::Single {
                format!("{text}f")
            } else {
                text
            }
        }
        Expr::Reg { index, width }
            if ctx
                .readonly_floats
                .get(index)
                .is_some_and(|(_, known)| *known == precision)
                && *width >= precision.bits() =>
        {
            ctx.readonly_floats[index].0.clone()
        }
        // A register, or its low half, holds the float itself; so does a
        // variable of an integer type, which C would otherwise convert.
        Expr::Reg { index, width }
            if (ctx.bit_values()
                || ctx
                    .declared
                    .get(index)
                    .is_some_and(|declared| declared.integer))
                && (ctx.floats.get(index) != Some(&precision)
                    || u32::from(*width) < u32::from(precision.bits())) =>
        {
            let bits = print(&Expr::reg(*index, *width), ctx, 64);
            bits_to_float(bits, precision)
        }
        Expr::Reg { index, .. } => ctx.register(*index, 64),
        Expr::Apply { op, args }
            if ctx.bit_values() && op.result_precision() == Some(precision) =>
        {
            Printed::opaque(render_operation(*op, args, ctx), precedence(expr))
                .within(parent, right)
                .text
        }
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(lhs.as_ref(), Expr::Reg { .. })
            && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
            && (precision == Precision::Single || !ctx.bit_values()) =>
        {
            float_operand(lhs, precision, ctx, parent, right)
        }
        // A single in a wider register with the bits above it set, as
        // RISC-V keeps one: those bits are no part of the single.
        Expr::Bin {
            op: BinOp::Or,
            lhs,
            rhs,
        } if precision == Precision::Single
            && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff_0000_0000)) =>
        {
            float_operand(lhs, precision, ctx, parent, right)
        }
        // Memory read as a float names the float type.
        Expr::Load { addr, width, .. } if u32::from(*width) * 8 == u32::from(precision.bits()) => {
            let float_type = match precision {
                Precision::Single => "float",
                Precision::Double => "double",
            };
            let unmasked = super::memory::unmasked_object_address(addr, ctx);
            let addr = unmasked.as_ref();
            if let Some(member) = member_access(addr, *width, ctx)
                && member.precision() == Some(precision)
            {
                return member.text;
            }
            if let Some(bits) = copied_load(addr, *width, ctx) {
                return bits_to_float(Printed::opaque(bits, 12), precision);
            }
            let view = View::Float(precision);
            if let Some(indexed) = crate::render::naming::array_access_as(addr, *width, view, ctx)
                .or_else(|| crate::render::naming::flat_array_access_as(addr, *width, view, ctx))
            {
                return indexed;
            }
            let address = render_expr(addr, ctx);
            match ctx.slots.get(&address) {
                Some(name) if ctx.local_floats.get(name) == Some(&precision) => name.clone(),
                Some(name) => format!("*({float_type} *)&({name})"),
                None => match global_pointer(addr, view, ctx) {
                    Some(name) => format!("*{name}"),
                    None => super::dereferenced(float_type, addr, ctx),
                },
            }
        }
        _ if ctx.bit_values() => bits_to_float(print(expr, ctx, 64), precision),
        Expr::Select {
            cond,
            lhs,
            rhs,
            then,
            els,
        } => format!(
            "({} ? {} : {})",
            super::condition(*cond, lhs, rhs, ctx),
            float_operand(then, precision, ctx, 1, false),
            float_operand(els, precision, ctx, 1, true)
        ),
        // Only a floating-point operation gives C a float; the bits of any
        // other value, as of a vector operation, are read as one.
        Expr::Apply { op, .. }
            if op.result_precision().is_some() || *op == Operation::Undefined =>
        {
            operand(expr, ctx, parent, right)
        }
        _ => bits_to_float(print(expr, ctx, 64), precision),
    }
}

pub(in crate::render) fn bits_to_float(bits: Printed, precision: Precision) -> String {
    let (float, integer) = match precision {
        Precision::Single => ("float", "uint32_t"),
        Precision::Double => ("double", "uint64_t"),
    };
    let bits = bits.address_integer().text;
    format!("((union {{ {integer} bits; {float} value; }}){{ .bits = {bits} }}).value")
}

fn rounding_function(rounding: Rounding) -> &'static str {
    match rounding {
        Rounding::TowardZero => "trunc",
        Rounding::NearestEven => "rint",
        Rounding::NearestAway => "round",
        Rounding::Down => "floor",
        Rounding::Up => "ceil",
    }
}

/// A cast where the input is known to round into the integer type, and
/// otherwise a call of the helper defining every other input's result.
fn float_to_int(op: Operation, value: &Expr, ctx: &Ctx<'_>) -> (String, u8) {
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
    if !super::conversion::representable(value, op, ctx) {
        let name = crate::render::float_conversions::name(op).expect("a conversion helper");
        return (
            format!("{name}({})", float_operand(value, from, ctx, 1, false)),
            13,
        );
    }
    let ty = type_of(bits / 8, signed);
    let text = if rounding == Rounding::TowardZero {
        format!("({ty}){}", float_operand(value, from, ctx, 12, false))
    } else {
        format!(
            "({ty}){}{}({})",
            rounding_function(rounding),
            if from == Precision::Single { "f" } else { "" },
            float_operand(value, from, ctx, 1, false)
        )
    };
    (text, 12)
}

fn zero_count(name: &str, bits: u8, value: &Expr, ctx: &Ctx<'_>) -> String {
    let width = u32::from(bits);
    let value = integral(value, ctx, width);
    let value = if bits < 32 {
        format!("(uint{bits}_t){}", value.within(12, false).text)
    } else {
        value.cast(width, /* signed */ false, width).text
    };
    format!("__builtin_{name}g({value}, {bits})")
}

pub(super) fn render_operation(op: Operation, args: &[Expr], ctx: &Ctx<'_>) -> String {
    let infix = |precision, symbol: &str, strength| {
        let mut operands = [
            float_operand(&args[0], precision, ctx, strength, false),
            float_operand(&args[1], precision, ctx, strength, true),
        ];
        if precision == Precision::Double {
            // Keep one double operand so C performs the operation in double.
            for index in 0..2 {
                if double_operand(&args[1 - index], ctx)
                    && let Some(value) = implicit_double(&args[index], ctx, strength, index == 1)
                {
                    operands[index] = value;
                    break;
                }
            }
        }
        format!("{} {symbol} {}", operands[0], operands[1])
    };
    let call = |name: &str, precision: Option<Precision>| {
        let parts: Vec<String> = args
            .iter()
            .map(|arg| match precision {
                Some(precision) => float_operand(arg, precision, ctx, 1, false),
                None => integral(arg, ctx, 64).text,
            })
            .collect();
        format!("{name}({})", parts.join(", "))
    };
    let suffix = |precision| {
        if precision == Precision::Single {
            "f"
        } else {
            ""
        }
    };
    let float_type = |precision| match precision {
        Precision::Single => "float",
        Precision::Double => "double",
    };
    let builtin = |name: &str, bits: u8| {
        let width = if bits == 64 { "ll" } else { "" };
        format!(
            "__builtin_{name}{width}({})",
            integral(&args[0], ctx, u32::from(bits)).text
        )
    };
    match op {
        Operation::FloatAdd(p) => infix(p, "+", 10),
        Operation::FloatSub(p) => infix(p, "-", 10),
        Operation::FloatMul(p) => infix(p, "*", 11),
        Operation::FloatDiv(p) => infix(p, "/", 11),
        Operation::FloatEqual(p) => infix(p, "==", 7),
        Operation::FloatLess(p) => infix(p, "<", 8),
        Operation::FloatLessEqual(p) => infix(p, "<=", 8),
        Operation::FloatUnordered(p) => call("isunordered", Some(p)),
        Operation::FloatSqrt(p) => call(&format!("sqrt{}", suffix(p)), Some(p)),
        Operation::FloatAbs(p) => call(&format!("fabs{}", suffix(p)), Some(p)),
        Operation::FloatNegate(p) => format!("-({})", float_operand(&args[0], p, ctx, 12, false)),
        Operation::FloatMulAdd(p) => call(&format!("fma{}", suffix(p)), Some(p)),
        Operation::IntToFloat { signed, bits, to } => {
            let operand = integral(&args[0], ctx, u32::from(bits));
            // An operand already of the integer type converts as it is.
            let typed = matches_integer_type(&operand, bits, signed);
            if typed {
                format!("({}){}", float_type(to), operand.within(12, false).text)
            } else {
                format!(
                    "({})({}){}",
                    float_type(to),
                    type_of(bits / 8, signed),
                    operand.within(12, false).text
                )
            }
        }
        Operation::FloatToInt { .. } => float_to_int(op, &args[0], ctx).0,
        Operation::FloatRound(p, rounding) => call(
            &format!("{}{}", rounding_function(rounding), suffix(p)),
            Some(p),
        ),
        Operation::FloatConvert { from, to } => format!(
            "({}){}",
            float_type(to),
            float_operand(&args[0], from, ctx, 12, false)
        ),
        // A float widened to the x87 format and rounded to another precision.
        Operation::RoundExtended(to) if let Some((from, value)) = widened(args) => format!(
            "({}){}",
            float_type(to),
            float_operand(value, from, ctx, 12, false)
        ),
        Operation::RoundExtended(to) if let Some(name) = extended_parameter(args, ctx) => {
            format!("({}){name}", float_type(to))
        }
        Operation::RoundExtended(to)
            if let Some(text) = super::extended::rounded(to, args, ctx) =>
        {
            text
        }
        Operation::Extended(op) => super::extended::operation(op, args, ctx),
        // C does not say whether a copy of a signalling NaN is quiet.
        Operation::FloatQuiet(p) => float_operand(&args[0], p, ctx, 0, false),
        Operation::ExtendSignificand(p) | Operation::ExtendTop(p) => {
            call(&super::super::vector_helpers::name(op), Some(p))
        }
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
        | Operation::Permute { .. }
        | Operation::Gf2Affine(_)
        | Operation::Compress { .. }
        | Operation::LaneMask(_)
        | Operation::HalfToFloat(_)
        | Operation::FloatToHalf(_)
        | Operation::RoundExtended(_)
        | Operation::ReciprocalEstimate { .. } => {
            call(&super::super::vector_helpers::name(op), None)
        }
        Operation::Results => call(&vlk_ir::ir::operation_name(op), None),
        Operation::LongDouble(_)
            if let Some((from, value)) = extended_words(args).as_ref().and_then(|x| widened(x)) =>
        {
            format!(
                "(long double){}",
                float_operand(value, from, ctx, 12, false)
            )
        }
        Operation::LongDouble(_)
            if let Some(name) = extended_parameter(args, ctx).or_else(|| {
                extended_words(args).and_then(|words| extended_parameter(&words, ctx))
            }) =>
        {
            name
        }
        Operation::LongDouble(_)
            if !vlk_arch::arch::x87_registers(ctx.isa).is_empty()
                && let Some(text) = extended_words(args)
                    .and_then(|words| super::extended::long_double(&words, ctx)) =>
        {
            text
        }
        Operation::LongDouble(words) => {
            let bits = u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8;
            let parts: Vec<String> = args
                .iter()
                .map(|arg| integral(arg, ctx, bits).text)
                .collect();
            format!(
                "(union {{ uint{bits}_t words[{words}]; long double value; }}){{ {{ {} }} }}.value",
                parts.join(", ")
            )
        }
        Operation::VaList => super::super::variadic::address(ctx),
        // Any value would do; the comment says none was meant.
        Operation::Undefined => "0 /* undefined */".to_owned(),
        Operation::CountLeadingZeros(bits) => zero_count("clz", bits, &args[0], ctx),
        Operation::CountTrailingZeros(bits) => zero_count("ctz", bits, &args[0], ctx),
        Operation::PopCount(bits) => builtin("popcount", bits),
        Operation::ReverseBits(bits) => {
            format!(
                "__builtin_bitreverse{bits}({})",
                integral(&args[0], ctx, u32::from(bits)).text
            )
        }
        Operation::WideDivide { .. } => wide_division(op, args, ctx).text,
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
    let read = ctx.slots.get(&render_expr(addr, ctx))?;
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

fn double_operand(expr: &Expr, ctx: &Ctx<'_>) -> bool {
    match expr {
        Expr::Const(_) => true,
        Expr::Reg { index, .. } => ctx.floats.get(index) == Some(&Precision::Double),
        Expr::Load { width: 8, .. } => true,
        Expr::Apply { op, .. } => op.result_precision() == Some(Precision::Double),
        _ => false,
    }
}

pub(in crate::render) fn float_assignment(
    expr: &Expr,
    precision: Precision,
    ctx: &Ctx<'_>,
) -> String {
    implicit_conversion(expr, precision, ctx, 0, false)
        .unwrap_or_else(|| float_operand(expr, precision, ctx, 0, false))
}

fn implicit_double(expr: &Expr, ctx: &Ctx<'_>, parent: u8, right: bool) -> Option<String> {
    implicit_conversion(expr, Precision::Double, ctx, parent, right)
}

fn matches_integer_type(operand: &Printed, bits: u8, signed: bool) -> bool {
    operand.ty
        == Int {
            bits: u32::from(bits),
            signed,
        }
        && operand.exact >= u32::from(bits)
}

fn implicit_conversion(
    expr: &Expr,
    precision: Precision,
    ctx: &Ctx<'_>,
    parent: u8,
    right: bool,
) -> Option<String> {
    let Expr::Apply { op, args } = expr else {
        return None;
    };
    match op {
        Operation::FloatConvert { from, to } if *to == precision => {
            Some(float_operand(&args[0], *from, ctx, parent, right))
        }
        Operation::RoundExtended(to) if *to == precision => match widened(args) {
            Some((from, value)) => Some(float_operand(value, from, ctx, parent, right)),
            None => extended_parameter(args, ctx),
        },
        Operation::FloatQuiet(of) if *of == precision => {
            implicit_conversion(&args[0], precision, ctx, parent, right)
        }
        Operation::IntToFloat { signed, bits, to } if *to == precision => {
            let operand = integral(&args[0], ctx, u32::from(*bits));
            let typed = matches_integer_type(&operand, *bits, *signed);
            let operand = if typed {
                operand
            } else {
                operand.cast(u32::from(*bits), *signed, u32::from(*bits))
            };
            Some(operand.within(parent, right).text)
        }
        _ => None,
    }
}

/// `op` applied to `args`: the bit counts C has builtins for take their
/// argument at the builtin's width.
pub(super) fn operation(op: Operation, args: &[Expr], expr: &Expr, ctx: &Ctx<'_>) -> Printed {
    if op == Operation::Lanes(vlk_ir::ir::LaneOp::Add, 64) && args.len() == 2 {
        return binary(
            BinOp::Add,
            (integral(&args[0], ctx, 64), &args[0]),
            (integral(&args[1], ctx, 64), &args[1]),
            64,
            ctx,
        );
    }
    if ctx.bit_values()
        && let Some(precision) = op.result_precision()
    {
        return float_bits(render_operation(op, args, ctx), precision);
    }
    let builtin = |name: &str, bits: u8| {
        let (suffix, width) = if bits == 64 { ("ll", 64) } else { ("", 32) };
        Printed::new(
            format!(
                "__builtin_{name}{suffix}({})",
                integral(&args[0], ctx, width).text
            ),
            Int::INT,
            ALL,
            13,
        )
        .ranging(Range::Unsigned(7))
    };
    match op {
        Operation::CountLeadingZeros(_) | Operation::CountTrailingZeros(_) => {
            Printed::new(render_operation(op, args, ctx), Int::INT, ALL, 13)
                .ranging(Range::Unsigned(7))
        }
        Operation::PopCount(bits) => builtin("popcount", bits),
        Operation::ReverseBits(bits) => Printed::new(
            format!(
                "__builtin_bitreverse{bits}({})",
                integral(&args[0], ctx, u32::from(bits)).text
            ),
            Int::promoted(u32::from(bits), false),
            ALL,
            13,
        ),
        // The IR holds a narrower result with zeros above it, where C
        // extends a signed one with its sign.
        Operation::FloatToInt { signed, bits, .. } => {
            let (text, precedence) = float_to_int(op, &args[0], ctx);
            Printed::new(
                text,
                Int::promoted(u32::from(bits), signed),
                if signed && bits < 64 {
                    u32::from(bits)
                } else {
                    ALL
                },
                precedence,
            )
        }
        Operation::WideDivide { .. } => wide_division(op, args, ctx),
        _ if is_comparison(op) => Printed::new(
            render_operation(op, args, ctx),
            Int::INT,
            ALL,
            precedence(expr),
        ),
        _ => Printed::opaque(render_operation(op, args, ctx), precedence(expr)),
    }
}

pub(in crate::render) fn float_bits(value: String, precision: Precision) -> Printed {
    let (float, integer) = match precision {
        Precision::Single => ("float", "uint32_t"),
        Precision::Double => ("double", "uint64_t"),
    };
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
