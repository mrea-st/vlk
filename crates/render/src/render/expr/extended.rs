//! Values in the x87 80-bit format, each two expressions in the IR, as the
//! `long double` expressions they are in C.

use super::operation::{extended_parameter, float_operand, whole_load, widened};
use super::{Ctx, integral, print};
use std::borrow::Cow;
use vlk_ir::ir::semantics::apply;
use vlk_ir::ir::{BinOp, Expr, ExtendedArithmetic, ExtendedOp, Operation};
use vlk_types::types::Precision;

/// Makes a `long double` of its significand and its sign and exponent, and the
/// other way round.
pub(in crate::render) const HELPERS: [(&str, &str); 3] = [
    (
        "vlk_extended",
        "static inline long double vlk_extended(uint64_t significand, uint64_t top) {
    union { struct { uint64_t significand; uint16_t top; } parts; long double value; } out = {{ significand, (uint16_t)top }};
    return out.value;
}
",
    ),
    (
        "vlk_extended_significand",
        "static inline uint64_t vlk_extended_significand(long double value) {
    union { long double value; struct { uint64_t significand; uint16_t top; } parts; } in = { value };
    return in.parts.significand;
}
",
    ),
    (
        "vlk_extended_top",
        "static inline uint64_t vlk_extended_top(long double value) {
    union { long double value; struct { uint64_t significand; uint16_t top; } parts; } in = { value };
    return in.parts.top;
}
",
    ),
];

struct Text {
    text: String,
    precedence: u8,
}

impl Text {
    fn within(self, parent: u8, right: bool) -> String {
        if self.precedence < parent || right && self.precedence == parent {
            format!("({})", self.text)
        } else {
            self.text
        }
    }
}

/// The value of `significand` and `top` where they are one: nothing tells what
/// other pairs mean, and [`any`] puts them together.
fn known(significand: &Expr, top: &Expr, ctx: &Ctx<'_>) -> Option<Text> {
    let pair = [significand.clone(), top.clone()];
    if let Some((precision, value)) = widened(&pair) {
        return Some(Text {
            text: format!(
                "(long double){}",
                float_operand(value, precision, ctx, 12, false)
            ),
            precedence: 12,
        });
    }
    if let Some(name) = extended_parameter(&pair, ctx) {
        return Some(Text {
            text: name,
            precedence: 13,
        });
    }
    match (significand, top) {
        (Expr::Reg { index: low, .. }, Expr::Reg { index: high, .. })
            if ctx.extended_values.get(low) == Some(high) =>
        {
            Some(Text {
                text: ctx.register(*high, 64),
                precedence: 13,
            })
        }
        (
            Expr::Select {
                cond,
                lhs,
                rhs,
                then,
                els,
            },
            Expr::Select {
                cond: other,
                lhs: same_lhs,
                rhs: same_rhs,
                then: top_then,
                els: top_els,
            },
        ) if cond == other && lhs == same_lhs && rhs == same_rhs => Some(Text {
            text: format!(
                "{} ? {} : {}",
                super::condition(*cond, lhs, rhs, ctx),
                any(then, top_then, ctx).text,
                any(els, top_els, ctx).within(1, false)
            ),
            precedence: 1,
        }),
        (Expr::Const(significand), Expr::Const(top)) => literal(*significand, *top),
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
            (ExtendedOp::IntegerSignificand, ExtendedOp::IntegerTop) => Some(Text {
                text: format!(
                    "(long double){}",
                    integral(&args[0], ctx, 64)
                        .cast(64, true, 64)
                        .within(12, false)
                        .text
                ),
                precedence: 12,
            }),
            (ExtendedOp::Significand(op), ExtendedOp::Top(other)) if op == other => {
                Some(arithmetic(*op, args, ctx))
            }
            _ => None,
        },
        (_, Expr::Bin { op, lhs, rhs }) => {
            let value = || any(significand, lhs, ctx);
            match (op, rhs.as_ref()) {
                (BinOp::Xor, Expr::Const(0x8000)) => Some(Text {
                    text: format!("-{}", value().within(12, true)),
                    precedence: 12,
                }),
                (BinOp::And, Expr::Const(0x7fff)) => Some(Text {
                    text: format!("__builtin_fabsl({})", value().text),
                    precedence: 13,
                }),
                _ => None,
            }
        }
        _ => loaded(significand, top, ctx),
    }
}

fn loaded(significand: &Expr, top: &Expr, ctx: &Ctx<'_>) -> Option<Text> {
    let ((low, 8), (high, 2)) = (whole_load(significand)?, whole_load(top)?) else {
        return None;
    };
    let (base, from) = vlk_ir::ir::memory::split_offset(low);
    if vlk_ir::ir::memory::split_offset(high) != (base, from + 8) {
        return None;
    }
    let bits = u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8;
    Some(Text {
        text: format!("*(long double *)({})", print(low, ctx, bits).text),
        precedence: 12,
    })
}

/// The float that converts to the value of `pair`: the one it was widened from, or
/// a constant that a float holds.
fn narrowed(pair: &[Expr]) -> Option<(Precision, Cow<'_, Expr>)> {
    if let Some((precision, value)) = widened(pair) {
        return Some((precision, Cow::Borrowed(value)));
    }
    let [Expr::Const(significand), Expr::Const(top)] = pair else {
        return None;
    };
    [Precision::Single, Precision::Double]
        .into_iter()
        .find_map(|precision| {
            let bits = apply(Operation::RoundExtended(precision), &[*significand, *top]);
            (apply(Operation::ExtendSignificand(precision), &[bits]) == *significand
                && apply(Operation::ExtendTop(precision), &[bits]) == *top)
                .then_some((precision, Cow::Owned(Expr::Const(bits))))
        })
}

/// A finite number as a literal of its exact value: in decimal where that is short.
fn literal(significand: u64, top: u64) -> Option<Text> {
    let exponent = (top & 0x7fff) as i32 - 16383 - 63;
    let sign = if top >> 15 & 1 == 1 { "-" } else { "" };
    let text = if significand == 0 && top & 0x7fff == 0 {
        format!("{sign}0.0L")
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
    Some(Text { text, precedence })
}

fn any(significand: &Expr, top: &Expr, ctx: &Ctx<'_>) -> Text {
    known(significand, top, ctx).unwrap_or_else(|| Text {
        text: format!(
            "vlk_extended({}, {})",
            integral(significand, ctx, 64).text,
            integral(top, ctx, 64).text
        ),
        precedence: 13,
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
    let whole = |pair: &[Expr], right| any(&pair[0], &pair[1], ctx).within(precedence, right);
    let constant = |pair: &[Expr]| matches!(pair[0], Expr::Const(_));
    match (plain(first, false), plain(second, true)) {
        (Some(first), None) => [first, whole(second, true)],
        // The literal is one.
        (Some(first), Some(_)) if constant(second) => [first, whole(second, true)],
        (_, Some(second)) => [whole(first, false), second],
        (None, None) => [whole(first, false), whole(second, true)],
    }
}

fn arithmetic(op: ExtendedArithmetic, args: &[Expr], ctx: &Ctx<'_>) -> Text {
    let (sign, precedence) = match op {
        ExtendedArithmetic::Add => ("+", 10),
        ExtendedArithmetic::Sub => ("-", 10),
        ExtendedArithmetic::Mul => ("*", 11),
        ExtendedArithmetic::Div => ("/", 11),
        ExtendedArithmetic::Sqrt => {
            return Text {
                text: format!("__builtin_sqrtl({})", any(&args[0], &args[1], ctx).text),
                precedence: 13,
            };
        }
    };
    let [first, second] = operands(args, ctx, precedence);
    Text {
        text: format!("{first} {sign} {second}"),
        precedence,
    }
}

/// The assignment of `value`, a `long double`, to the variable `low` names.
pub(in crate::render) fn assignment(low: u16, value: &Expr, ctx: &Ctx<'_>) -> String {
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
    ] = args.as_slice()
        && op == other
        && from == same
        && let [
            Expr::Reg { index: first, .. },
            Expr::Reg { index: second, .. },
            ..,
        ] = from.as_slice()
        && ctx.extended_values.get(first) == Some(second)
        && ctx.extended_values.get(&low) == Some(second)
        && let Some(sign) = match op {
            ExtendedArithmetic::Add => Some('+'),
            ExtendedArithmetic::Sub => Some('-'),
            ExtendedArithmetic::Mul => Some('*'),
            ExtendedArithmetic::Div => Some('/'),
            ExtendedArithmetic::Sqrt => None,
        }
    {
        let by = match narrowed(&from[2..]) {
            Some((precision, value)) => float_operand(&value, precision, ctx, 1, false),
            None => any(&from[2], &from[3], ctx).text,
        };
        return format!("{target} {sign}= {by};");
    }
    // The conversion to the variable's type is the assignment's.
    let text = match narrowed(args) {
        Some((precision, value)) => float_operand(&value, precision, ctx, 1, false),
        None => any(&args[0], &args[1], ctx).text,
    };
    format!("{target} = {text};")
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
    if to != Precision::Single || op != other || args != same {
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
pub(super) fn rounded(to: Precision, args: &[Expr], ctx: &Ctx<'_>) -> Option<String> {
    if let Some((op, values)) = single(to, args) {
        let operand = |at: usize, parent, right| {
            float_operand(&values[at], Precision::Single, ctx, parent, right)
        };
        let (sign, precedence) = match op {
            ExtendedArithmetic::Add => ("+", 10),
            ExtendedArithmetic::Sub => ("-", 10),
            ExtendedArithmetic::Mul => ("*", 11),
            ExtendedArithmetic::Div => ("/", 11),
            ExtendedArithmetic::Sqrt => {
                return Some(format!("__builtin_sqrtf({})", operand(0, 0, false)));
            }
        };
        return Some(format!(
            "{} {sign} {}",
            operand(0, precedence, false),
            operand(1, precedence, true)
        ));
    }
    let value = known(&args[0], &args[1], ctx)?;
    Some(format!("({}){}", type_name(to), value.within(12, false)))
}

fn type_name(precision: Precision) -> &'static str {
    match precision {
        Precision::Single => "float",
        Precision::Double => "double",
    }
}

/// How tightly what [`rounded`] or the helper for it gives binds.
pub(super) fn rounded_precedence(to: Precision, args: &[Expr]) -> u8 {
    match single(to, args) {
        Some((ExtendedArithmetic::Add | ExtendedArithmetic::Sub, _)) => 10,
        Some((ExtendedArithmetic::Mul | ExtendedArithmetic::Div, _)) => 11,
        Some((ExtendedArithmetic::Sqrt, _)) => 13,
        None => 12,
    }
}

/// The `long double` whose significand and top `args` are.
pub(super) fn long_double(args: &[Expr], ctx: &Ctx<'_>) -> Option<String> {
    let [significand, top] = args else {
        return None;
    };
    known(significand, top, ctx).map(|value| value.text)
}

pub(super) fn operation(op: ExtendedOp, args: &[Expr], ctx: &Ctx<'_>) -> String {
    let compare = |sign: &str, precedence: u8| {
        let [first, second] = operands(args, ctx, precedence);
        format!("{first} {sign} {second}")
    };
    match op {
        ExtendedOp::Equal => compare("==", 7),
        ExtendedOp::Less => compare("<", 8),
        ExtendedOp::LessEqual => compare("<=", 8),
        ExtendedOp::Unordered => format!(
            "__builtin_isunordered({}, {})",
            any(&args[0], &args[1], ctx).text,
            any(&args[2], &args[3], ctx).text
        ),
        ExtendedOp::Relation => format!(
            "{}({}, {})",
            super::super::vector_helpers::name(Operation::Extended(op)),
            any(&args[0], &args[1], ctx).text,
            any(&args[2], &args[3], ctx).text
        ),
        ExtendedOp::ToInteger { .. } => format!(
            "{}({})",
            super::super::vector_helpers::name(Operation::Extended(op)),
            any(&args[0], &args[1], ctx).text
        ),
        ExtendedOp::Significand(arithmetic_op) => format!(
            "vlk_extended_significand({})",
            arithmetic(arithmetic_op, args, ctx).text
        ),
        ExtendedOp::Top(arithmetic_op) => format!(
            "vlk_extended_top({})",
            arithmetic(arithmetic_op, args, ctx).text
        ),
        ExtendedOp::IntegerSignificand | ExtendedOp::IntegerTop => format!(
            "{}((long double){})",
            if op == ExtendedOp::IntegerTop {
                "vlk_extended_top"
            } else {
                "vlk_extended_significand"
            },
            integral(&args[0], ctx, 64)
                .cast(64, true, 64)
                .within(12, false)
                .text
        ),
    }
}

pub(super) fn precedence(op: ExtendedOp) -> u8 {
    match op {
        ExtendedOp::Equal => 7,
        ExtendedOp::Less | ExtendedOp::LessEqual => 8,
        _ => 13,
    }
}
