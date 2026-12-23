use vlk_ir::ir::{Estimated, ExtendedOp, Operation, RoundedOperation, Rounding};
use vlk_types::types::Precision;

use super::super::support::guarded;

/// The conversions between half precision and singles or doubles.
pub(super) fn half(op: Operation) -> Option<String> {
    let (name, result) = (super::name(op), super::result(op));
    let (op, rounding) = match op {
        Operation::Rounded {
            operation: operation @ RoundedOperation::ToHalf(_),
            rounding,
        } => (operation.nearest(), rounding),
        op => (op, Rounding::NearestEven),
    };
    let body = match op {
        Operation::HalfToFloat {
            to: precision,
            quiet: quieted,
        } => {
            let (wide, bias, shift, quiet) = match precision {
                Precision::Single => ("uint32_t", 112, 13, "0x7fc00000u"),
                Precision::Double => ("uint64_t", 1008, 42, "0x7ff8000000000000u"),
            };
            let infinity = match precision {
                Precision::Single => "0x7f800000u",
                Precision::Double => "0x7ff0000000000000u",
            };
            let nonfinite = if quieted {
                format!("(fraction ? {quiet} | fraction << {shift} : {infinity})")
            } else {
                format!("{infinity} | fraction << {shift}")
            };
            let (sign_shift, exponent_shift) = match precision {
                Precision::Single => (16, 23),
                Precision::Double => (48, 52),
            };
            format!(
                "static inline {result} {name}(uint64_t a) {{
    {wide} sign = ({wide})(a & 0x8000) << {sign_shift}, fraction = ({wide})(a & 0x3ff);
    int exponent = (int)((a >> 10) & 31);
    if (exponent == 31) return sign | {nonfinite};
    if (exponent == 0) {{
        if (!fraction) return sign;
        for (exponent = 1; !(fraction & 0x400); --exponent) fraction <<= 1;
        fraction &= 0x3ff;
    }}
    return sign | ({wide})(exponent + {bias}) << {exponent_shift} | fraction << {shift};
}}
"
            )
        }
        Operation::FloatToHalf(precision) => {
            // A single widens to a double exactly; a NaN keeps the top of its payload.
            let widen = match precision {
                Precision::Double => "",
                Precision::Single => {
                    "    if ((a & 0x7f800000) == 0x7f800000 && (a & 0x7fffff))
        return (a >> 16 & 0x8000) | 0x7e00 | (a >> 13 & 0x1ff);
    union { float single; uint32_t bits; } in = { .bits = (uint32_t)a };
    union { double value; uint64_t bits; } out = { .value = in.single };
    a = out.bits;
"
                }
            };
            let rest = "(significand & (((uint64_t)1 << dropped) - 1))";
            let nearest = |up: &str| {
                format!(
                    "    uint64_t rest = {rest}, half = (uint64_t)1 << (dropped - 1);\n    kept += {up};\n"
                )
            };
            // How the magnitude goes to the next one, and what is given past the largest.
            let (next, past) = match rounding {
                Rounding::NearestEven => (
                    nearest("rest > half || (rest == half && (kept & 1))"),
                    "0x7c00",
                ),
                Rounding::NearestAway => (nearest("rest >= half"), "0x7c00"),
                Rounding::TowardZero => (String::new(), "0x7bff"),
                Rounding::Down => (
                    format!("    kept += sign && {rest};\n"),
                    "(sign ? 0x7c00 : 0x7bff)",
                ),
                Rounding::Up => (
                    format!("    kept += !sign && {rest};\n"),
                    "(sign ? 0x7bff : 0x7c00)",
                ),
            };
            format!(
                "static inline {result} {name}(uint64_t a) {{
{widen}    uint64_t sign = (a >> 48) & 0x8000, fraction = a & 0xfffffffffffffu;
    int exponent = (int)((a >> 52) & 0x7ff);
    if (exponent == 0x7ff) return sign | (fraction ? 0x7e00 | ((fraction >> 42) & 0x1ff) : 0x7c00);
    if (!(a << 1)) return sign;
    int power = exponent - 1023;
    /* Halves below 2^-14 are multiples of 2^-24. */
    int dropped = 42 + (power < -14 ? -14 - power : 0);
    if (dropped > 54) dropped = 54;
    uint64_t significand = fraction | (uint64_t)1 << 52;
    uint64_t kept = significand >> dropped;
{next}    if (power < -14) return sign | kept;
    if (kept == 0x800) {{
        kept = 0x400;
        ++power;
    }}
    if (power > 15) return sign | {past};
    return sign | (uint64_t)(power + 15) << 10 | (kept & 0x3ff);
}}
"
            )
        }
        _ => return None,
    };
    Some(guarded(&name, &body))
}

/// Half of the sum of two quadruple floats, each taken as its low and high halves.
pub(super) fn quad_sum(name: &str, high: bool) -> String {
    let shift = if high { " >> 64" } else { "" };
    let body = format!(
        "static inline uint64_t {name}(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {{
    union {{ unsigned __int128 bits; _Float128 value; }} x = {{ (unsigned __int128)b << 64 | a }}, y = {{ (unsigned __int128)d << 64 | c }};
    x.value += y.value;
    return (uint64_t)(x.bits{shift});
}}
"
    );
    guarded(name, &body)
}

/// The smaller or larger of two floats, taken and given as themselves.
pub(super) fn extreme(op: Operation) -> Option<String> {
    let Operation::FloatExtreme {
        precision,
        larger,
        numbers,
    } = op
    else {
        return None;
    };
    let (name, result) = (super::name(op), super::result(op));
    let (float, bits, quiet) = match precision {
        Precision::Single => ("float", "uint32_t", 22),
        Precision::Double => ("double", "uint64_t", 51),
    };
    // What is given where `a` is the smaller, and where it is not.
    let (smaller, other) = if larger { ("b", "a") } else { ("a", "b") };
    // A quiet NaN loses to a number.
    let lost = if numbers {
        format!(
            "    union {{ {float} value; {bits} bits; }} x = {{ a }}, y = {{ b }};
    if (a != a && b == b && (x.bits >> {quiet} & 1)) return b;
    if (b != b && a == a && (y.bits >> {quiet} & 1)) return a;
"
        )
    } else {
        String::new()
    };
    let body = format!(
        "static inline {result} {name}({float} a, {float} b) {{
{lost}    if (a != a || b != b) return a + b;
    if (a == b) return __builtin_signbit(a) ? {smaller} : {other};
    return a < b ? {smaller} : {other};
}}
"
    );
    Some(guarded(&name, &body))
}

/// The conversion of a `long double` to an integer, the lowest one where it has
/// none, and the comparison of two as the x87 condition bits.
pub(super) fn extended_operation(op: ExtendedOp) -> Option<String> {
    let whole = Operation::Extended(op);
    let (name, result) = (super::name(whole), super::result(whole));
    let body = match op {
        ExtendedOp::Relation => {
            let [greater, less, equal, unordered] = vlk_ir::ir::RELATIONS;
            format!(
                "static inline {result} {name}(long double a, long double b) {{
    return a > b ? {greater} : a < b ? {less:#x} : a == b ? {equal:#x} : {unordered:#x};
}}
"
            )
        }
        ExtendedOp::ToInteger { bits, rounding } => {
            let up = match rounding {
                Rounding::TowardZero => "0",
                Rounding::NearestEven => "rest > half || (rest == half && (whole & 1))",
                Rounding::NearestAway => "rest >= half",
                Rounding::Down => "negative && rest",
                Rounding::Up => "!negative && rest",
            };
            format!(
                "static inline {result} {name}(long double value) {{
    union {{ long double value; struct {{ uint64_t significand; uint16_t top; }} parts; }} in = {{ value }};
    uint64_t bits = in.parts.significand, whole = 0, rest = bits != 0;
    const uint64_t half = (uint64_t)1 << 63, lowest = (uint64_t)1 << {};
    int negative = in.parts.top >> 15, exponent = in.parts.top & 0x7fff, power = exponent - 16383;
    if (exponent && !(bits >> 63)) return (int{bits}_t)lowest;
    if (power > 63) return (int{bits}_t)lowest;
    if (power == -1) rest = bits;
    if (power >= 0) {{
        whole = bits >> (63 - power);
        rest = power == 63 ? 0 : bits << (power + 1);
    }}
    int up = {up};
    if (whole > lowest || (up && whole == lowest)) return (int{bits}_t)lowest;
    whole += up;
    if (whole == lowest && !negative) return (int{bits}_t)lowest;
    return (int{bits}_t)(negative ? 0 - whole : whole);
}}
",
                bits - 1
            )
        }
        _ => return None,
    };
    Some(guarded(&name, &body))
}

/// The widening to the x87 80-bit format and the rounding from it, with a
/// float of the precision as itself and the format as its two integers.
pub(super) fn extended(op: Operation) -> Option<String> {
    let (Operation::ExtendSignificand {
        from: precision, ..
    }
    | Operation::ExtendTop(precision)
    | Operation::RoundExtended(precision)) = op
    else {
        return None;
    };
    let (name, result) = (super::name(op), super::result(op));
    let (float, bits, fraction_bits, special, sign_shift, rebias) = match precision {
        Precision::Single => ("float", "uint32_t", 23, "0xff", 31, 16383 - 127),
        Precision::Double => ("double", "uint64_t", 52, "0x7ff", 63, 16383 - 1023),
    };
    let unused = 63 - fraction_bits;
    let taken = format!(
        "    union {{ {float} value; {bits} bits; }} in = {{ .value = value }};
    uint64_t exponent = in.bits >> {fraction_bits} & {special}, fraction = (uint64_t)in.bits << {} >> 1;
",
        64 - fraction_bits
    );
    let body = match op {
        Operation::ExtendSignificand { quiet, .. } => format!(
            "static inline {result} {name}({float} value) {{
{taken}{}    if (exponent) return fraction | 0x8000000000000000u;
    while (fraction && !(fraction >> 63)) fraction <<= 1;
    return fraction;
}}
",
            if quiet {
                format!(
                    "    if (exponent == {special} && fraction) return fraction | 0xc000000000000000u;\n"
                )
            } else {
                String::new()
            }
        ),
        Operation::ExtendTop(_) => format!(
            "static inline {result} {name}({float} value) {{
{taken}    uint64_t sign = (uint64_t)(in.bits >> {sign_shift}) << 15;
    if (exponent == {special}) return sign | 0x7fff;
    if (exponent) return sign | (exponent + {rebias});
    if (!fraction) return sign;
    for (exponent = {}; !(fraction >> 63); --exponent) fraction <<= 1;
    return sign | exponent;
}}
",
            1 + rebias
        ),
        _ => format!(
            "static inline {result} {name}(uint64_t significand, uint64_t top) {{
    const uint64_t infinity = (uint64_t){special} << {fraction_bits}, quiet = (uint64_t)1 << {};
    uint64_t sign = (top >> 15 & 1) << {sign_shift}, result = sign;
    int exponent = (int)(top & 0x7fff);
    if (exponent && !(significand >> 63)) {{
        /* No value has this encoding. */
        result = (uint64_t)1 << {sign_shift} | infinity | quiet;
    }} else if (exponent == 0x7fff) {{
        uint64_t fraction = significand << 1;
        result |= infinity | (fraction ? quiet | fraction >> {} : 0);
    }} else if (significand) {{
        if (!exponent) exponent = 1;
        for (; !(significand >> 63); --exponent) significand <<= 1;
        exponent -= {rebias};
        int dropped = {unused} + (exponent < 1 ? 1 - exponent : 0);
        if (exponent >= {special}) {{
            result |= infinity;
        }} else if (dropped <= 64) {{
            uint64_t half = (uint64_t)1 << (dropped - 1), rest = significand & (half | (half - 1));
            uint64_t kept = dropped < 64 ? significand >> dropped : 0;
            kept += rest > half || (rest == half && (kept & 1));
            result |= ((uint64_t)(exponent < 1 ? 0 : exponent - 1) << {fraction_bits}) + kept;
        }}
    }}
    union {{ {bits} bits; {float} value; }} out = {{ .bits = ({bits})result }};
    return out.value;
}}
",
            fraction_bits - 1,
            unused + 1
        ),
    };
    Some(guarded(&name, &body))
}

/// The 8-bit reciprocal and reciprocal square root estimates.
pub(super) fn estimate(op: Operation) -> Option<String> {
    let Operation::ReciprocalEstimate { square_root, of } = op else {
        return None;
    };
    let name = super::name(op);
    let shared = guarded(
        "vlk_estimate",
        "/* The estimate, from 256 to 511, of the reciprocal of a / 512 for a from 256 to 511, or of
 * the reciprocal square root of a / 512 for a from 128 to 511. */
static inline uint32_t vlk_estimate(uint32_t a, int square_root) {
    if (!square_root) return ((1u << 19) / (2 * a + 1) + 1) / 2;
    a = a < 256 ? 2 * a + 1 : 2 * ((a & ~1u) + 1);
    uint64_t b = 512;
    while (a * (b + 1) * (b + 1) < (uint64_t)1 << 28) ++b;
    return (uint32_t)((b + 1) / 2);
}
",
    );
    let flag = u8::from(square_root);
    let flushed = Estimated::Single { flushed: true };
    // The format of a float that is not flushed.
    let (word, widened, bits, exponents) = if of == Estimated::Double {
        ("uint64_t", "(uint64_t)", 52, 2047u64)
    } else {
        ("uint32_t", "", 23, 255)
    };
    let mask = (1u64 << bits) - 1;
    let (infinity, quiet, least) = (exponents << bits, 1u64 << (bits - 1), 1u64 << (bits - 2));
    let (sign, unused, most) = (infinity + (1 << bits), bits - 8, exponents - 2);
    let body = match (square_root, of) {
        (_, Estimated::Fraction) => format!(
            "static inline uint64_t {name}(uint64_t a) {{
    uint32_t top = (uint32_t)a >> 23;
    if (top < {}) return UINT32_MAX;
    return (uint64_t)(vlk_estimate(top, {flag}) << 23);
}}
",
            if square_root { 128 } else { 256 }
        ),
        (false, of) if of == flushed => format!(
            "static inline uint64_t {name}(uint64_t a) {{
    uint32_t x = (uint32_t)a, sign = x & 0x80000000u, exponent = (x >> 23) & 255, fraction = x & 0x7fffff;
    if (exponent == 255 && fraction) return 0x7fc00000u;
    if (exponent == 0) return sign | 0x7f800000u;
    if (exponent >= 253) return sign;
    return sign | (253 - exponent) << 23 | (vlk_estimate(256 | fraction >> 15, 0) & 255) << 15;
}}
"
        ),
        (true, of) if of == flushed => format!(
            "static inline uint64_t {name}(uint64_t a) {{
    uint32_t x = (uint32_t)a, exponent = (x >> 23) & 255, fraction = x & 0x7fffff;
    if (exponent == 255 && fraction) return 0x7fc00000u;
    if (exponent == 0) return (x & 0x80000000u) | 0x7f800000u;
    if (x & 0x80000000u) return 0x7fc00000u;
    if (exponent == 255) return 0;
    uint32_t scaled = exponent & 1 ? 128 | fraction >> 16 : 256 | fraction >> 15;
    return (380 - exponent) / 2 << 23 | (vlk_estimate(scaled, 1) & 255) << 15;
}}
"
        ),
        (false, _) => format!(
            "static inline uint64_t {name}(uint64_t a) {{
    {word} x = ({word})a, sign = x & {sign:#x}u, fraction = x & {mask:#x};
    int exponent = (int)((x >> {bits}) & {exponents});
    if (exponent == {exponents}) return fraction ? x | {quiet:#x}u : sign;
    if (exponent == 0 && fraction < {least:#x}) return sign | {infinity:#x}u;
    if (exponent == 0) for (exponent = 1; !(fraction >> {bits}); --exponent) fraction <<= 1;
    fraction &= {mask:#x};
    {word} significand = {widened}vlk_estimate(256 | fraction >> {unused}, 0) << {unused};
    if (exponent >= {most}) return sign | significand >> (exponent - {});
    return sign | ({word})({most} - exponent) << {bits} | (significand & {mask:#x});
}}
",
            most - 1
        ),
        (true, _) => format!(
            "static inline uint64_t {name}(uint64_t a) {{
    {word} x = ({word})a, sign = x & {sign:#x}u, fraction = x & {mask:#x};
    int exponent = (int)((x >> {bits}) & {exponents});
    if (exponent == {exponents} && fraction) return x | {quiet:#x}u;
    if (exponent == 0 && fraction == 0) return sign | {infinity:#x}u;
    if (sign) return {:#x}u;
    if (exponent == {exponents}) return 0;
    if (exponent == 0) for (exponent = 1; !(fraction >> {bits}); --exponent) fraction <<= 1;
    fraction &= {mask:#x};
    uint32_t scaled = exponent & 1 ? 128 | fraction >> {} : 256 | fraction >> {unused};
    return ({word})(({} - exponent) / 2) << {bits} | {widened}(vlk_estimate(scaled, 1) & 255) << {unused};
}}
",
            infinity | quiet,
            unused + 1,
            3 * (exponents >> 1) - 1
        ),
    };
    Some(format!("{shared}{}", guarded(&name, &body)))
}

/// The factors of the Newton steps for a reciprocal and a reciprocal square root.
pub(super) fn step(op: Operation) -> Option<String> {
    let Operation::ReciprocalStep {
        precision,
        square_root,
    } = op
    else {
        return None;
    };
    let (name, result) = (super::name(op), super::result(op));
    let (float, suffix) = (precision.name(), precision.suffix());
    let (none, value) = if square_root {
        // Half of the difference is in range where the difference is not.
        let value = format!(
            "    {float} twice = fma{suffix}(-a, b, 3);
    return fabs{suffix}(twice) == INFINITY ? fma{suffix}(-a / 2, b, 1.5{suffix}) : twice / 2;
"
        );
        ("1.5", value)
    } else {
        ("2", format!("    return fma{suffix}(-a, b, 2);\n"))
    };
    let body = format!(
        "static inline {result} {name}({float} a, {float} b) {{
    {float} product = a * b;
    /* An infinity times zero counts as zero. */
    if (product != product && a == a && b == b) return {none};
{value}}}
"
    );
    Some(guarded(&name, &body))
}
