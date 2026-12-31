//! Values in the x87 80-bit format, each two expressions in the IR, as the
//! `long double` expressions they are in C.

use super::operation::{float, float_operand, negated, whole_load, widened};
use super::{Ctx, integral, print};
use crate::render::float_conversions::rounding_function;
use crate::render::int::{ALL, Int, Printed};
use crate::render::locals::part_of;
use crate::render::stmt::Assignment;
use crate::render::support::guarded;
use std::borrow::Cow;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::semantics::apply;
use vlk_ir::ir::{Approximated, BinOp, Expr, ExtendedArithmetic, ExtendedOp, Operation};
use vlk_types::types::Precision;

/// A function of the output that takes a `long double` apart or puts one together, by
/// its name and its text.
type Helper = (&'static str, &'static str);

/// Makes a `long double` of its significand and its sign and exponent.
const JOINED: Helper = (
    "vlk_extended",
    "static inline long double vlk_extended(uint64_t significand, uint64_t top) {
    union { struct { uint64_t significand; uint16_t top; } parts; long double value; } out = {{ significand, (uint16_t)top }};
    return out.value;
}
",
);

/// The significand of a `long double`.
const SIGNIFICAND: Helper = (
    "vlk_extended_significand",
    "static inline uint64_t vlk_extended_significand(long double value) {
    union { long double value; struct { uint64_t significand; uint16_t top; } parts; } in = { value };
    return in.parts.significand;
}
",
);

/// The sign and exponent of a `long double`.
const TOP: Helper = (
    "vlk_extended_top",
    "static inline uint64_t vlk_extended_top(long double value) {
    union { long double value; struct { uint64_t significand; uint16_t top; } parts; } in = { value };
    return in.parts.top;
}
",
);

/// The values the instructions `fscale`, `fprem` and `fprem1` leave: no function of C
/// takes a fractional power of two, or stops where the remainder instructions do.
const SCALE: Helper = (
    "vlk_extended_scale",
    "static inline long double vlk_extended_scale(long double value, long double power) {
    __asm__ (\"fscale\" : \"+t\"(value) : \"u\"(power));
    return value;
}
",
);

const PARTIAL_REMAINDER: Helper = (
    "vlk_partial_remainder",
    "static inline long double vlk_partial_remainder(long double value, long double by) {
    __asm__ (\"fprem\" : \"+t\"(value) : \"u\"(by) : \"cc\");
    return value;
}
",
);

const PARTIAL_REMAINDER_NEAREST: Helper = (
    "vlk_partial_remainder_nearest",
    "static inline long double vlk_partial_remainder_nearest(long double value, long double by) {
    __asm__ (\"fprem1\" : \"+t\"(value) : \"u\"(by) : \"cc\");
    return value;
}
",
);

/// The power of two in a value, and what it has besides.
const EXPONENT: Helper = (
    "vlk_extended_exponent",
    "static inline long double vlk_extended_exponent(long double value) {
    long double exponent;
    __asm__ (\"fxtract\" : \"=t\"(value), \"=u\"(exponent) : \"0\"(value));
    return exponent;
}
",
);

const FRACTION: Helper = (
    "vlk_extended_fraction",
    "static inline long double vlk_extended_fraction(long double value) {
    long double exponent;
    __asm__ (\"fxtract\" : \"=t\"(value), \"=u\"(exponent) : \"0\"(value));
    return value;
}
",
);

/// The function that runs the instruction for `of`: those of C differ from it in their last
/// digits.
fn approximate(of: Approximated) -> Helper {
    match of {
        Approximated::Sine => (
            "vlk_fsin",
            "static inline long double vlk_fsin(long double value) {
    __asm__ (\"fsin\" : \"+t\"(value) : : \"cc\");
    return value;
}
",
        ),
        Approximated::Cosine => (
            "vlk_fcos",
            "static inline long double vlk_fcos(long double value) {
    __asm__ (\"fcos\" : \"+t\"(value) : : \"cc\");
    return value;
}
",
        ),
        // It pushes a one but where it leaves the value as it is.
        Approximated::Tangent => (
            "vlk_fptan",
            "static inline long double vlk_fptan(long double value) {
    long double one, tangent;
    if (__builtin_fabsl(value) >= 0x1p63L && __builtin_fabsl(value) < __builtin_infl()) return value;
    __asm__ (\"fptan\" : \"=t\"(one), \"=u\"(tangent) : \"0\"(value) : \"cc\");
    return tangent;
}
",
        ),
        Approximated::ArcTangent => (
            "vlk_fpatan",
            "static inline long double vlk_fpatan(long double height, long double width) {
    __asm__ (\"fpatan\" : \"+t\"(width) : \"u\"(height) : \"st(1)\");
    return width;
}
",
        ),
        Approximated::TimesLogarithm => (
            "vlk_fyl2x",
            "static inline long double vlk_fyl2x(long double factor, long double value) {
    __asm__ (\"fyl2x\" : \"+t\"(value) : \"u\"(factor) : \"st(1)\");
    return value;
}
",
        ),
        Approximated::TimesLogarithmOfNext => (
            "vlk_fyl2xp1",
            "static inline long double vlk_fyl2xp1(long double factor, long double value) {
    __asm__ (\"fyl2xp1\" : \"+t\"(value) : \"u\"(factor) : \"st(1)\");
    return value;
}
",
        ),
        Approximated::PowerLessOne => (
            "vlk_f2xm1",
            "static inline long double vlk_f2xm1(long double value) {
    __asm__ (\"f2xm1\" : \"+t\"(value));
    return value;
}
",
        ),
    }
}

/// The condition bits that tell what a value is.
const CLASS: Helper = (
    "vlk_extended_class",
    "static inline uint64_t vlk_extended_class(long double value) {
    uint16_t status;
    __asm__ (\"fxam\\n\\tfnstsw %1\" : \"+t\"(value), \"=a\"(status) : : \"cc\");
    return status & 0x4700;
}
",
);

/// The condition bits the two remainder instructions leave.
const REMAINDER_STATUS: Helper = (
    "vlk_partial_remainder_status",
    "static inline uint64_t vlk_partial_remainder_status(long double value, long double by) {
    uint16_t status;
    __asm__ (\"fprem\\n\\tfnstsw %1\" : \"+t\"(value), \"=a\"(status) : \"u\"(by) : \"cc\");
    return status & 0x4700;
}
",
);

const REMAINDER_NEAREST_STATUS: Helper = (
    "vlk_partial_remainder_nearest_status",
    "static inline uint64_t vlk_partial_remainder_nearest_status(long double value, long double by) {
    uint16_t status;
    __asm__ (\"fprem1\\n\\tfnstsw %1\" : \"+t\"(value), \"=a\"(status) : \"u\"(by) : \"cc\");
    return status & 0x4700;
}
",
);

fn call((name, body): Helper, arguments: &str, ctx: &Ctx<'_>) -> String {
    ctx.helpers.called(name, || guarded(name, body));
    format!("{name}({arguments})")
}

/// The sign and exponent of the `long double` that `value` prints where `high` is set, or
/// else its significand.
pub(in crate::render) fn word(value: &str, high: bool, ctx: &Ctx<'_>) -> Printed {
    Printed::word(call(if high { TOP } else { SIGNIFICAND }, value, ctx))
}

/// The value of `significand` and `top` where they are one: nothing tells what
/// other pairs mean, and [`any`] puts them together.
pub(super) fn known(significand: &Expr, top: &Expr, ctx: &Ctx<'_>) -> Option<Printed> {
    let pair = [significand.clone(), top.clone()];
    if let Some((precision, value)) = widened(&pair) {
        return Some(Printed::opaque(
            format!(
                "(long double){}",
                float_operand(value, precision, ctx, 12, false)
            ),
            12,
        ));
    }
    if let Some(name) = extended_parameter(significand, top, ctx) {
        return Some(Printed::opaque(name, 13));
    }
    match (significand, top) {
        (Expr::Reg { index: low, .. }, Expr::Reg { index: high, .. })
            if ctx.extended_values.get(low) == Some(high) =>
        {
            Some(Printed::opaque(ctx.register(*high, 64), 13))
        }
        (Expr::Select(low), Expr::Select(high)) if low.chooses_as(high) => Some(Printed::opaque(
            format!(
                "{} ? {} : {}",
                super::condition(low.cond, low.width, &low.lhs, &low.rhs, ctx),
                any(&low.then, &high.then, ctx).text,
                any(&low.els, &high.els, ctx).within(1, false).text
            ),
            1,
        )),
        (Expr::Const(significand, _), Expr::Const(top, _)) => literal(*significand, *top),
        (
            Expr::Apply {
                op: Operation::Extended(low),
                args,
            },
            Expr::Apply {
                op: Operation::Extended(high),
                args: same,
            },
        ) if args == same => match (low, high) {
            (ExtendedOp::IntegerSignificand, ExtendedOp::IntegerTop) => {
                Some(from_integer(&args[0], ctx))
            }
            (ExtendedOp::Significand(op), ExtendedOp::Top(other)) if op == other => {
                Some(arithmetic(*op, args, ctx))
            }
            _ => None,
        },
        (_, Expr::Bin { op, lhs, rhs, .. }) => {
            let value = || any(significand, lhs, ctx);
            match (op, rhs.as_ref()) {
                (BinOp::Xor, Expr::Const(0x8000, _)) => Some(Printed::opaque(
                    negated(&value().within(12, false).text),
                    12,
                )),
                (BinOp::And, Expr::Const(0x7fff, _)) => Some(Printed::opaque(
                    format!("__builtin_fabsl({})", value().text),
                    13,
                )),
                _ => loaded(significand, top, ctx),
            }
        }
        _ => loaded(significand, top, ctx),
    }
}

/// The address of the ten bytes `significand` and `top` load.
fn whole_address<'a>(significand: &'a Expr, top: &'a Expr) -> Option<&'a Expr> {
    let ((low, 8), (high, 2)) = (whole_load(significand)?, whole_load(top)?) else {
        return None;
    };
    let (base, from) = vlk_ir::ir::memory::split_offset(low);
    (vlk_ir::ir::memory::split_offset(high) == (base, from + 8)).then_some(low)
}

/// The `long double` parameter whose ten bytes `significand` and `top` load.
pub(super) fn extended_parameter(significand: &Expr, top: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let read = ctx.named_at(whole_address(significand, top)?)?;
    ctx.ir
        .declaration
        .stack_params
        .iter()
        .find(|param| param.ty.is_long_double() && *read == part_of(&param.name, 8, 0))
        .map(|param| param.name.clone())
}

fn loaded(significand: &Expr, top: &Expr, ctx: &Ctx<'_>) -> Option<Printed> {
    let low = whole_address(significand, top)?;
    let bits = u32::from(vlk_arch::arch::pointer_bits(ctx.isa));
    Some(Printed::opaque(
        format!("*(long double *)({})", print(low, ctx, bits).text),
        12,
    ))
}

/// The float that converts to the value of `pair`: the one it was widened from, or
/// a constant that a float holds.
fn narrowed(pair: &[Expr]) -> Option<(Precision, Cow<'_, Expr>)> {
    if let Some((precision, value)) = widened(pair) {
        return Some((precision, Cow::Borrowed(value)));
    }
    let [Expr::Const(significand, _), Expr::Const(top, _)] = pair else {
        return None;
    };
    [Precision::Single, Precision::Double]
        .into_iter()
        .find_map(|precision| {
            let bits = apply(Operation::RoundExtended(precision), &[*significand, *top]);
            (apply(
                Operation::ExtendSignificand {
                    from: precision,
                    quiet: true,
                },
                &[bits],
            ) == *significand
                && apply(Operation::ExtendTop(precision), &[bits]) == *top)
                .then_some((precision, Cow::Owned(Expr::number(bits))))
        })
}

/// A number as a literal of its exact value, a finite one: in decimal where that is short.
fn literal(significand: u64, top: u64) -> Option<Printed> {
    let exponent = (top & 0x7fff) as i32 - 16383 - 63;
    let sign = if top >> 15 & 1 == 1 { "-" } else { "" };
    let text = if significand == 0 && top & 0x7fff == 0 {
        format!("{sign}0.0L")
    } else if significand == 1 << 63 && top & 0x7fff == 0x7fff {
        format!("{sign}__builtin_infl()")
    } else if top & 0x7fff == 0 || top & 0x7fff == 0x7fff || significand >> 63 == 0 {
        return None;
    } else {
        let zeros = significand.trailing_zeros() as i32;
        let (odd, power) = (significand >> zeros, exponent + zeros);
        // Below 2^40 with ten bits after the point, a double prints exactly.
        if (-10..40).contains(&power) && u64::BITS as i32 - odd.leading_zeros() as i32 + power <= 20
        {
            let number = odd as f64 * f64::from(power).exp2();
            format!("{sign}{number:?}L")
        } else {
            format!("{sign}0x{odd:x}p{power:+}L")
        }
    };
    let precedence = if sign.is_empty() { 13 } else { 12 };
    Some(Printed::opaque(text, precedence))
}

fn any(significand: &Expr, top: &Expr, ctx: &Ctx<'_>) -> Printed {
    known(significand, top, ctx).unwrap_or_else(|| {
        Printed::opaque(
            call(
                JOINED,
                &format!(
                    "{}, {}",
                    integral(significand, ctx, 64).text,
                    integral(top, ctx, 64).text
                ),
                ctx,
            ),
            13,
        )
    })
}

/// The operands of an operator, one of them a `long double` and the other
/// converted to it by the operator.
fn operands(args: &[Expr], ctx: &Ctx<'_>, precedence: u8) -> [String; 2] {
    let (first, second) = args.split_at(2);
    let plain = |pair: &[Expr], right| {
        narrowed(pair)
            .map(|(precision, value)| float_operand(&value, precision, ctx, precedence, right))
    };
    let whole = |pair: &[Expr], right| any(&pair[0], &pair[1], ctx).within(precedence, right).text;
    let constant = |pair: &[Expr]| matches!(pair[0], Expr::Const(..));
    match (plain(first, false), plain(second, true)) {
        (Some(first), None) => [first, whole(second, true)],
        // The literal is one.
        (Some(first), Some(_)) if constant(second) => [first, whole(second, true)],
        (_, Some(second)) => [whole(first, false), second],
        (None, None) => [whole(first, false), whole(second, true)],
    }
}

fn arithmetic(op: ExtendedArithmetic, args: &[Expr], ctx: &Ctx<'_>) -> Printed {
    let Some((sign, precedence)) = operator(op) else {
        let values: Vec<String> = args
            .chunks(2)
            .map(|pair| any(&pair[0], &pair[1], ctx).text)
            .collect();
        let values = values.join(", ");
        let text = match (function(op), op) {
            (Some(name), _) => format!("__builtin_{name}l({values})"),
            (None, ExtendedArithmetic::PartialRemainder { nearest: false }) => {
                call(PARTIAL_REMAINDER, &values, ctx)
            }
            (None, ExtendedArithmetic::PartialRemainder { nearest: true }) => {
                call(PARTIAL_REMAINDER_NEAREST, &values, ctx)
            }
            (None, ExtendedArithmetic::Exponent) => call(EXPONENT, &values, ctx),
            (None, ExtendedArithmetic::Fraction) => call(FRACTION, &values, ctx),
            (None, ExtendedArithmetic::Approximate(of)) => call(approximate(of), &values, ctx),
            (None, _) => call(SCALE, &values, ctx),
        };
        return Printed::opaque(text, 13);
    };
    let [first, second] = operands(args, ctx, precedence);
    Printed::opaque(format!("{first} {sign} {second}"), precedence)
}

/// The assignment of `value`, a `long double`, to the variable `low` names.
pub(in crate::render) fn assignment(low: RegisterIndex, value: &Expr, ctx: &Ctx<'_>) -> Assignment {
    let target = ctx.register(ctx.extended_values[&low], 64);
    let Expr::Apply { args, .. } = value else {
        unreachable!("a pair joined into one value");
    };
    if let [
        Expr::Apply {
            op: Operation::Extended(ExtendedOp::Significand(op)),
            args: from,
        },
        Expr::Apply {
            op: Operation::Extended(ExtendedOp::Top(other)),
            args: same,
        },
    ] = &args[..]
        && op == other
        && from == same
        && let [
            Expr::Reg { index: first, .. },
            Expr::Reg { index: second, .. },
            ..,
        ] = &from[..]
        && ctx.extended_values.get(first) == Some(second)
        && ctx.extended_values.get(&low) == Some(second)
        && let Some((sign, _)) = operator(*op)
    {
        let by = match narrowed(&from[2..]) {
            Some((precision, value)) => float_operand(&value, precision, ctx, 1, false),
            None => any(&from[2], &from[3], ctx).text,
        };
        return Assignment {
            target,
            operator: Some(sign),
            value: Printed::opaque(by, 0),
        };
    }
    // The conversion to the variable's type is the assignment's.
    let text = match narrowed(args) {
        Some((precision, value)) => float_operand(&value, precision, ctx, 1, false),
        None => any(&args[0], &args[1], ctx).text,
    };
    Assignment::plain(target, Printed::opaque(text, 0))
}

/// One operation on singles, rounded to a single: rounding to 64 bits before,
/// more than twice a single's and two, changes nothing.
fn single(to: Precision, args: &[Expr]) -> Option<(ExtendedArithmetic, Vec<Cow<'_, Expr>>)> {
    let [
        Expr::Apply {
            op: Operation::Extended(ExtendedOp::Significand(op)),
            args,
        },
        Expr::Apply {
            op: Operation::Extended(ExtendedOp::Top(other)),
            args: same,
        },
    ] = args
    else {
        return None;
    };
    let in_c = operator(*op).is_some() || function(*op).is_some();
    if to != Precision::Single || !in_c || op != other || args != same {
        return None;
    }
    let values = args
        .chunks(2)
        .map(|pair| {
            narrowed(pair)
                .filter(|(precision, _)| *precision == Precision::Single)
                .map(|(_, value)| value)
        })
        .collect::<Option<Vec<_>>>()?;
    Some((*op, values))
}

/// The value `args` rounded to `to`, or nothing where only its halves are known.
pub(super) fn rounded(to: Precision, args: &[Expr], ctx: &Ctx<'_>) -> Option<Printed> {
    let cast = |operand: String| Some(Printed::float(format!("({}){operand}", to.name()), to, 12));
    if let Some((from, value)) = widened(args) {
        // C does not say whether a copy of a signalling NaN is quiet.
        if from == to {
            return Some(float(value, to, ctx));
        }
        return cast(float_operand(value, from, ctx, 12, false));
    }
    if let Some((op, values)) = single(to, args) {
        let operand = |at: usize, parent, right| {
            float_operand(&values[at], Precision::Single, ctx, parent, right)
        };
        let Some((sign, precedence)) = operator(op) else {
            let text = format!("__builtin_{}f({})", function(op)?, operand(0, 0, false));
            return Some(Printed::float(text, to, 13));
        };
        let text = format!(
            "{} {sign} {}",
            operand(0, precedence, false),
            operand(1, precedence, true)
        );
        return Some(Printed::float(text, to, precedence));
    }
    cast(known(&args[0], &args[1], ctx)?.within(12, false).text)
}

pub(super) fn operation(op: ExtendedOp, args: &[Expr], ctx: &Ctx<'_>) -> Printed {
    let compare = |sign: &str, precedence: u8| {
        let [first, second] = operands(args, ctx, precedence);
        Printed::new(
            format!("{first} {sign} {second}"),
            Int::INT,
            ALL,
            precedence,
        )
    };
    let helper = |arguments: &str| {
        crate::render::vector_helpers::call(Operation::Extended(op), arguments, &ctx.helpers)
    };
    let value = |at: usize| any(&args[at], &args[at + 1], ctx).text;
    match op {
        ExtendedOp::Equal => compare("==", 7),
        ExtendedOp::Less => compare("<", 8),
        ExtendedOp::LessEqual => compare("<=", 8),
        ExtendedOp::Unordered => Printed::new(
            format!("__builtin_isunordered({}, {})", value(0), value(2)),
            Int::INT,
            ALL,
            13,
        ),
        ExtendedOp::Relation => helper(&format!("{}, {}", value(0), value(2))),
        ExtendedOp::RemainderStatus { nearest } => {
            let status = if nearest {
                REMAINDER_NEAREST_STATUS
            } else {
                REMAINDER_STATUS
            };
            Printed::word(call(status, &format!("{}, {}", value(0), value(2)), ctx))
        }
        ExtendedOp::Class => Printed::word(call(CLASS, &value(0), ctx)),
        ExtendedOp::ToInteger { .. } => helper(&value(0)),
        ExtendedOp::Significand(of) => word(&arithmetic(of, args, ctx).text, false, ctx),
        ExtendedOp::Top(of) => word(&arithmetic(of, args, ctx).text, true, ctx),
        ExtendedOp::IntegerSignificand => word(&from_integer(&args[0], ctx).text, false, ctx),
        ExtendedOp::IntegerTop => word(&from_integer(&args[0], ctx).text, true, ctx),
    }
}

/// The signed 64-bit integer `value` as a `long double`.
fn from_integer(value: &Expr, ctx: &Ctx<'_>) -> Printed {
    let integer = integral(value, ctx, 64).cast(64, true, 64);
    Printed::opaque(
        format!("(long double){}", integer.within(12, false).text),
        12,
    )
}

/// The operator of an operation that has one, and how tightly it binds.
fn operator(op: ExtendedArithmetic) -> Option<(&'static str, u8)> {
    match op {
        ExtendedArithmetic::Add => Some(("+", 10)),
        ExtendedArithmetic::Sub => Some(("-", 10)),
        ExtendedArithmetic::Mul => Some(("*", 11)),
        ExtendedArithmetic::Div => Some(("/", 11)),
        ExtendedArithmetic::Sqrt
        | ExtendedArithmetic::Round(_)
        | ExtendedArithmetic::Scale
        | ExtendedArithmetic::PartialRemainder { .. }
        | ExtendedArithmetic::Exponent
        | ExtendedArithmetic::Fraction
        | ExtendedArithmetic::Approximate(_) => None,
    }
}

/// The C function of an operation without an operator, but for the letter of its type.
fn function(op: ExtendedArithmetic) -> Option<&'static str> {
    match op {
        ExtendedArithmetic::Round(rounding) => Some(rounding_function(rounding).unwrap_or("trunc")),
        ExtendedArithmetic::Sqrt => Some("sqrt"),
        _ => None,
    }
}
