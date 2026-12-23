//! Functions for the float operations C rounds by the mode of the environment.

use vlk_ir::ir::{Operation, RoundedOperation, Rounding};
use vlk_types::types::Precision;

use super::super::support::guarded;

pub(super) fn definition(op: Operation, operation: RoundedOperation, rounding: Rounding) -> String {
    let (name, to) = (super::name(op), super::result(op));
    if let RoundedOperation::Scale(precision) = operation {
        return scale(&name, precision, rounding);
    }
    let nearest = operation.nearest();
    let result = operation.result().expect("a single or a double");
    let from = match nearest {
        Operation::IntToFloat { signed, bits, .. } => {
            format!("{}int{bits}_t", if signed { "" } else { "u" })
        }
        _ => nearest
            .argument_precision()
            .expect("an operation on floats")
            .name()
            .to_owned(),
    };
    let names = &["a", "b", "c"][..nearest.arity().expect("a fixed count")];
    let parameters: Vec<String> = names.iter().map(|name| format!("{from} {name}")).collect();
    let Some(mode) = mode(rounding) else {
        let body = format!(
            "static inline {to} {name}({}) {{\n    {to} result;\n    {}\n    return result;\n}}\n",
            parameters.join(", "),
            away(operation, result, names)
        );
        return guarded(&name, &body);
    };
    let suffix = result.suffix();
    let value = match operation {
        RoundedOperation::Add(_) => "x + y".to_owned(),
        RoundedOperation::Subtract(_) => "x - y".to_owned(),
        RoundedOperation::Multiply(_) => "x * y".to_owned(),
        RoundedOperation::Divide(_) => "x / y".to_owned(),
        RoundedOperation::SquareRoot(_) => format!("sqrt{suffix}(x)"),
        RoundedOperation::MultiplyAdd(_) => format!("fma{suffix}(x, y, z)"),
        RoundedOperation::Narrow | RoundedOperation::FromInteger { .. } => format!("({to})x"),
        RoundedOperation::Scale(_) | RoundedOperation::ToHalf(_) => {
            unreachable!("a function of its own")
        }
    };
    let copies: Vec<String> = names
        .iter()
        .zip(["x", "y", "z"])
        .map(|(name, copy)| format!("{copy} = {name}"))
        .collect();
    // The operands are read and the result written, as volatile objects, between the two
    // changes of the mode, so the operation stays there.
    let body = format!(
        "static inline {to} {name}({}) {{\n    volatile {from} {};\n    volatile {to} result;\n    int mode = fegetround();\n    fesetround({mode});\n    result = {value};\n    fesetround(mode);\n    return result;\n}}\n",
        parameters.join(", "),
        copies.join(", ")
    );
    guarded(&name, &body)
}

/// The name C has for a rounding.
fn mode(rounding: Rounding) -> Option<&'static str> {
    Some(match rounding {
        Rounding::TowardZero => "FE_TOWARDZERO",
        Rounding::NearestEven => "FE_TONEAREST",
        Rounding::Down => "FE_DOWNWARD",
        Rounding::Up => "FE_UPWARD",
        Rounding::NearestAway => return None,
    })
}

/// The product with a power of two, whose infinities decide over a quiet NaN.
pub(super) fn scale(name: &str, precision: Precision, rounding: Rounding) -> String {
    let (float, suffix) = (precision.name(), precision.suffix());
    let (bits, quiet) = match precision {
        Precision::Single => ("uint32_t", 22),
        Precision::Double => ("uint64_t", 51),
    };
    let scaled = |x: &str| format!("ldexp{suffix}({x}, power)");
    let value = if rounding == Rounding::NearestEven {
        format!("    return {};\n", scaled("a"))
    } else {
        let mode = mode(rounding).expect("a rounding x86 has");
        format!(
            "    volatile {float} x = a;
    volatile {float} result;
    int mode = fegetround();
    fesetround({mode});
    result = {};
    fesetround(mode);
    return result;
",
            scaled("x")
        )
    };
    let body = format!(
        "static inline {float} {name}({float} a, {float} b) {{
    union {{ {float} value; {bits} bits; }} pattern = {{ a }};
    if (fabs{suffix}(b) == INFINITY) {{
        {float} factor = b > 0 ? b : 0;
        /* It decides over a quiet NaN. */
        return a != a && (pattern.bits >> {quiet} & 1) ? factor : a * factor;
    }}
    if (a != a || b != b) return a + b;
    int power = b < -5000 ? -5000 : b > 5000 ? 5000 : (int)floor{suffix}(b);
{value}}}
"
    );
    guarded(name, &body)
}

/// The RISC-V instruction that rounds to nearest, ties away from zero, which C has no name
/// for.
fn away(operation: RoundedOperation, result: Precision, names: &[&str]) -> String {
    let format = |precision| match precision {
        Precision::Single => "s",
        Precision::Double => "d",
    };
    let mnemonic = match operation {
        RoundedOperation::Add(_) => "fadd",
        RoundedOperation::Subtract(_) => "fsub",
        RoundedOperation::Multiply(_) => "fmul",
        RoundedOperation::Divide(_) => "fdiv",
        RoundedOperation::SquareRoot(_) => "fsqrt",
        RoundedOperation::MultiplyAdd(_) => "fmadd",
        RoundedOperation::Scale(_) => unreachable!("no instruction of RISC-V"),
        RoundedOperation::Narrow
        | RoundedOperation::ToHalf(_)
        | RoundedOperation::FromInteger { .. } => "fcvt",
    };
    let (source, constraint) = match operation {
        RoundedOperation::Narrow => (".d", "f"),
        RoundedOperation::FromInteger { signed, bits, .. } => {
            let source = match (bits, signed) {
                (64, true) => ".l",
                (64, false) => ".lu",
                (_, true) => ".w",
                (_, false) => ".wu",
            };
            (source, "r")
        }
        _ => ("", "f"),
    };
    let places: String = (1..=names.len())
        .map(|place| format!("%{place}, "))
        .collect();
    let inputs: Vec<String> = names
        .iter()
        .map(|name| format!("\"{constraint}\"({name})"))
        .collect();
    format!(
        "__asm__ (\"{mnemonic}.{}{source} %0, {places}rmm\" : \"=f\"(result) : {});",
        format(result),
        inputs.join(", ")
    )
}
