//! Functions for the choices x86 makes by the class of a float, and for its significand.

use vlk_ir::ir::{ChosenSign, Operation, SignificandInterval, semantics};
use vlk_types::types::Precision;

use super::super::support::guarded;

pub(super) fn definition(op: Operation) -> Option<String> {
    let name = super::name(op);
    let body = match op {
        Operation::FloatChoice {
            precision,
            larger,
            absolute,
            sign,
        } => chosen(&name, precision, (larger, absolute, sign)),
        Operation::FloatSignificand {
            precision,
            interval,
            positive,
            refused,
        } => significand(&name, precision, interval, (positive, refused)),
        Operation::FloatFixup(precision) => fixed(&name, precision),
        _ => return None,
    };
    Some(guarded(&name, &body))
}

fn chosen(
    name: &str,
    precision: Precision,
    (larger, absolute, sign): (bool, bool, ChosenSign),
) -> String {
    let (float, suffix) = (precision.name(), precision.suffix());
    let (bits, quiet) = match precision {
        Precision::Single => ("uint32_t", 22),
        Precision::Double => ("uint64_t", 51),
    };
    let (x, y) = if absolute {
        (format!("fabs{suffix}(a)"), format!("fabs{suffix}(b)"))
    } else {
        ("a".to_owned(), "b".to_owned())
    };
    let (smaller, other) = if larger { ("b", "a") } else { ("a", "b") };
    let signed = match sign {
        ChosenSign::First => format!("copysign{suffix}(chosen, a)"),
        ChosenSign::Chosen => "chosen".to_owned(),
        ChosenSign::Positive => format!("fabs{suffix}(chosen)"),
        ChosenSign::Negative => format!("-fabs{suffix}(chosen)"),
    };
    format!(
        "static inline {float} {name}({float} a, {float} b) {{
    union {{ {float} value; {bits} bits; }} x = {{ a }}, y = {{ b }};
    if (a != a && !(x.bits >> {quiet} & 1)) return a + a;
    if (b != b && !(y.bits >> {quiet} & 1)) return b + b;
    /* A quiet NaN loses, and of equal ones the negative is the smaller. */
    int smaller = {x} == {y} ? __builtin_signbit(a) != 0 : {x} < {y};
    {float} chosen = b != b ? a : a != a ? b : smaller ? {smaller} : {other};
    return {signed};
}}
"
    )
}

fn significand(
    name: &str,
    precision: Precision,
    interval: SignificandInterval,
    (positive, refused): (bool, bool),
) -> String {
    let (float, suffix) = (precision.name(), precision.suffix());
    let refusal = if refused {
        "    if (a < 0) return NAN;\n"
    } else {
        ""
    };
    // The function of C gives a half to one, and one more for the exponent.
    let doubled = match interval {
        SignificandInterval::OneToTwo => "    part *= 2;\n",
        SignificandInterval::HalfToTwo => "    if (exponent & 1) part *= 2;\n",
        SignificandInterval::HalfToOne => "",
        SignificandInterval::ThreeQuartersToThreeHalves => "    if (part < 0.75f) part *= 2;\n",
    };
    let magnitude = format!("fabs{suffix}(a)");
    let signed = |part: &str| {
        if positive {
            part.to_owned()
        } else {
            format!("copysign{suffix}({part}, a)")
        }
    };
    format!(
        "static inline {float} {name}({float} a) {{
{refusal}    if (a != a) return a + a;
    if (a == 0 || {magnitude} == INFINITY) return {};
    int exponent;
    {float} part = frexp{suffix}({magnitude}, &exponent);
{doubled}    return {};
}}
",
        signed("1"),
        signed("part")
    )
}

fn fixed(name: &str, precision: Precision) -> String {
    let (bits, quiet) = match precision {
        Precision::Single => ("uint32_t", 22),
        Precision::Double => ("uint64_t", 51),
    };
    let encoded = |value: f64| match precision {
        Precision::Single => u64::from((value as f32).to_bits()),
        Precision::Double => value.to_bits(),
    };
    let numbers: Vec<String> = semantics::FIXED
        .iter()
        .map(|value| format!("{:#x}", encoded(*value)))
        .collect();
    let (one, infinity) = (encoded(1.0), encoded(f64::INFINITY));
    format!(
        "static inline {bits} {name}({bits} old, {bits} x, uint32_t table) {{
    {bits} sign = x & ({bits})1 << {}, magnitude = x ^ sign, infinity = {infinity:#x};
    {bits} nan = infinity | ({bits})1 << {quiet}, negative = ({bits})1 << {};
    unsigned kind = magnitude > infinity ? !(x >> {quiet} & 1) : magnitude == 0 ? 2 : x == {one:#x} ? 3 : (magnitude == infinity ? 5 : 7) - (sign != 0);
    {bits} results[16] = {{
        old, x, x | nan, negative | nan, negative | infinity, infinity, sign | infinity, negative, 0,
        {}, infinity - 1, negative | (infinity - 1)
    }};
    return results[table >> (4 * kind) & 15];
}}
",
        precision.bits() - 1,
        precision.bits() - 1,
        numbers.join(", ")
    )
}
