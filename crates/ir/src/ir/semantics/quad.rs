//! The quadruple format of IEEE 754 in integer arithmetic.

const FRACTION: u32 = 112;
const INTEGER: u128 = 1 << FRACTION;
const SIGN: u128 = 1 << 127;
const INFINITY: u128 = 0x7fff << FRACTION;
const QUIET: u128 = INTEGER >> 1;
/// The bits kept below the significand while two are added: two digits, and one for whether
/// anything lies below them.
const GUARD: u32 = 3;

/// The sum rounded to nearest, ties to even; a NaN is the first operand that is one, made
/// quiet, and of infinities that cancel the positive quiet one.
pub(super) fn add(a: u128, b: u128) -> u128 {
    if let Some(nan) = [a, b].into_iter().find(|value| value & !SIGN > INFINITY) {
        return nan | QUIET;
    }
    let (larger, smaller) = if a & !SIGN >= b & !SIGN {
        (a, b)
    } else {
        (b, a)
    };
    let sign = larger & SIGN;
    let alike = sign == smaller & SIGN;
    if larger & !SIGN == INFINITY {
        return if smaller & !SIGN == INFINITY && !alike {
            INFINITY | QUIET
        } else {
            larger
        };
    }
    let (x, mut exponent) = parts(larger);
    let (y, lower) = parts(smaller);
    let y = match exponent - lower {
        apart @ 0..=127 => y >> apart | u128::from(y & ((1 << apart) - 1) != 0),
        _ => u128::from(y != 0),
    };
    let mut sum = if alike { x + y } else { x - y };
    if sum == 0 {
        return if alike { sign } else { 0 };
    }
    let top = INTEGER << GUARD;
    if sum >= top << 1 {
        sum = sum >> 1 | sum & 1;
        exponent += 1;
    }
    while sum < top && exponent > 1 {
        sum <<= 1;
        exponent -= 1;
    }
    let (kept, rest) = (sum >> GUARD, sum & ((1 << GUARD) - 1));
    let half = 1 << (GUARD - 1);
    let kept = kept + u128::from(rest > half || rest == half && kept & 1 == 1);
    // The integer bit adds one to the exponent field.
    sign | (u128::from(exponent - 1) * INTEGER + kept).min(INFINITY)
}

/// The significand above the guard bits, and the exponent field, that of a subnormal number
/// as the least normal one's.
fn parts(value: u128) -> (u128, u32) {
    let field = ((value & !SIGN) >> FRACTION) as u32;
    let integer = if field == 0 { 0 } else { INTEGER };
    let significand = value & (INTEGER - 1) | integer;
    (significand << GUARD, field.max(1))
}
