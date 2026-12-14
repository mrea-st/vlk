use super::{Value, constant, low};
use vlk_ir::ir::{Operation, Rounding};
use vlk_types::types::Precision;

fn format_widths(precision: Precision) -> (u32, u32) {
    match precision {
        Precision::Single => (8, 24),
        Precision::Double => (11, 53),
    }
}

fn float(value: &str, precision: Precision) -> String {
    let (exponent, significand) = format_widths(precision);
    let bits = precision.bits();
    format!(
        "((_ to_fp {exponent} {significand}) ((_ extract {} 0) {value}))",
        bits - 1
    )
}

fn bits(value: &str, precision: Precision) -> String {
    let result = format!("(fp.to_ieee_bv {value})");
    if precision == Precision::Single {
        format!("((_ zero_extend 32) {result})")
    } else {
        result
    }
}

fn rounding(rounding: Rounding) -> &'static str {
    match rounding {
        Rounding::TowardZero => "RTZ",
        Rounding::NearestEven => "RNE",
        Rounding::NearestAway => "RNA",
        Rounding::Down => "RTN",
        Rounding::Up => "RTP",
    }
}

/// The conversions to and from half precision; a NaN keeps the top of its
/// payload, made quiet.
fn half(op: Operation, raw: &str) -> Option<String> {
    let bit = |value: &str, index: u32| format!("((_ extract {index} {index}) {value})");
    let shifted =
        |value: String, shift: u32| format!("(bvshl {value} {})", constant(u64::from(shift)));
    let payload = |shift: u32| {
        format!(
            "(bvand (bvlshr {raw} {}) {})",
            constant(u64::from(shift)),
            constant(0x1ff)
        )
    };
    Some(match op {
        Operation::HalfToFloat(to) => {
            let (exponent, significand) = format_widths(to);
            let (quiet, shift) = match to {
                Precision::Single => (0x7fc0_0000, 13),
                Precision::Double => (0x7ff8_0000_0000_0000, 42),
            };
            let sign = shifted(
                format!("((_ zero_extend 63) {})", bit(raw, 15)),
                u32::from(to.bits()) - 1,
            );
            let nan = format!(
                "(bvor {sign} {} {})",
                constant(quiet),
                shifted(format!("(bvand {raw} {})", constant(0x1ff)), shift)
            );
            let value = bits(
                &format!(
                    "((_ to_fp {exponent} {significand}) RNE ((_ to_fp 5 11) ((_ extract 15 0) {raw})))"
                ),
                to,
            );
            format!(
                "(ite (and (= ((_ extract 14 10) {raw}) #b11111) (not (= ((_ extract 9 0) {raw}) #b0000000000))) {nan} {value})"
            )
        }
        Operation::FloatToHalf(from) => {
            let sign = shifted(
                format!(
                    "((_ zero_extend 63) {})",
                    bit(raw, u32::from(from.bits()) - 1)
                ),
                15,
            );
            let nan = format!(
                "(bvor {sign} {} {})",
                constant(0x7e00),
                payload(match from {
                    Precision::Single => 13,
                    Precision::Double => 42,
                })
            );
            let value = float(raw, from);
            format!(
                "(ite (fp.isNaN {value}) {nan} ((_ zero_extend 48) (fp.to_ieee_bv ((_ to_fp 5 11) RNE {value}))))"
            )
        }
        _ => return None,
    })
}

pub(super) fn operation(op: Operation, args: &[Value]) -> Option<String> {
    if let Some(converted) = half(op, &args[0].term) {
        return Some(converted);
    }
    let precision = match op {
        Operation::FloatAdd(p)
        | Operation::FloatSub(p)
        | Operation::FloatMul(p)
        | Operation::FloatDiv(p)
        | Operation::FloatSqrt(p)
        | Operation::FloatNegate(p)
        | Operation::FloatAbs(p)
        | Operation::FloatRound(p, _)
        | Operation::FloatMulAdd(p)
        | Operation::FloatEqual(p)
        | Operation::FloatLess(p)
        | Operation::FloatLessEqual(p)
        | Operation::FloatUnordered(p) => p,
        Operation::IntToFloat { to, .. } => to,
        Operation::FloatConvert { from, .. } | Operation::FloatToInt { from, .. } => from,
        _ => return None,
    };
    let raw = &args[0].term;
    let a = float(raw, precision);
    let b = args.get(1).map(|value| float(&value.term, precision));
    let truth = |test: String| format!("(ite {test} {} {})", constant(1), constant(0));
    let result = match op {
        Operation::FloatNegate(_) => {
            return Some(format!(
                "(bvxor {} {})",
                low(raw, u32::from(precision.bits())),
                constant(1u64 << (precision.bits() - 1))
            ));
        }
        Operation::FloatAbs(_) => {
            return Some(format!(
                "(bvand {raw} {})",
                constant(vlk_ir::ir::semantics::mask(u32::from(precision.bits()) - 1))
            ));
        }
        Operation::FloatEqual(_) | Operation::FloatLess(_) | Operation::FloatLessEqual(_) => {
            let operator = match op {
                Operation::FloatEqual(_) => "fp.eq",
                Operation::FloatLess(_) => "fp.lt",
                _ => "fp.leq",
            };
            return Some(truth(format!(
                "({operator} {a} {})",
                b.expect("binary float operation")
            )));
        }
        Operation::FloatUnordered(_) => {
            return Some(truth(format!(
                "(or (fp.isNaN {a}) (fp.isNaN {}))",
                b.expect("binary float operation")
            )));
        }
        Operation::FloatAdd(_)
        | Operation::FloatSub(_)
        | Operation::FloatMul(_)
        | Operation::FloatDiv(_) => {
            let operator = match op {
                Operation::FloatAdd(_) => "fp.add",
                Operation::FloatSub(_) => "fp.sub",
                Operation::FloatMul(_) => "fp.mul",
                _ => "fp.div",
            };
            format!(
                "({operator} RNE {a} {})",
                b.expect("binary float operation")
            )
        }
        Operation::FloatSqrt(_) => format!("(fp.sqrt RNE {a})"),
        Operation::FloatMulAdd(_) => format!(
            "(fp.fma RNE {a} {} {})",
            b.expect("ternary float operation"),
            float(&args[2].term, precision)
        ),
        Operation::FloatRound(_, mode) => format!("(fp.roundToIntegral {} {a})", rounding(mode)),
        Operation::FloatConvert { to, .. } => {
            let (exponent, significand) = format_widths(to);
            return Some(bits(
                &format!("((_ to_fp {exponent} {significand}) RNE {a})"),
                to,
            ));
        }
        Operation::IntToFloat {
            signed,
            bits: width,
            to,
        } => {
            let (exponent, significand) = format_widths(to);
            let operator = if signed { "to_fp" } else { "to_fp_unsigned" };
            format!(
                "((_ {operator} {exponent} {significand}) RNE ((_ extract {} 0) {raw}))",
                width - 1
            )
        }
        Operation::FloatToInt {
            signed,
            bits: width,
            invalid,
            rounding: mode,
            ..
        } => {
            let rounded = format!("(fp.roundToIntegral {} {a})", rounding(mode));
            let (exponent, significand) = format_widths(precision);
            let boundary = 1u128 << (u32::from(width) - u32::from(signed));
            let upper = format!("((_ to_fp {exponent} {significand}) RNE {boundary}.0)");
            let lower = if signed {
                format!("(fp.neg {upper})")
            } else {
                format!("((_ to_fp {exponent} {significand}) RNE 0.0)")
            };
            let limit = |limit: vlk_ir::ir::Limit| constant(limit.value(signed, u32::from(width)));
            let operator = if signed { "fp.to_sbv" } else { "fp.to_ubv" };
            let converted = format!("((_ {operator} {width}) RTZ {rounded})");
            let converted = if width < 64 {
                format!("((_ zero_extend {}) {converted})", 64 - width)
            } else {
                converted
            };
            return Some(format!(
                "(ite (fp.isNaN {a}) {} (ite (fp.lt {rounded} {lower}) {} (ite (fp.geq {rounded} {upper}) {} {converted})))",
                limit(invalid.nan),
                limit(invalid.below),
                limit(invalid.above)
            ));
        }
        _ => unreachable!("precision was selected for a modeled operation"),
    };
    Some(bits(&result, precision))
}
