use super::{Value, constant, low};
use vlk_ir::ir::semantics::{FIXED, mask};
use vlk_ir::ir::{ChosenSign, ExtendedOp, Operation, Rounding, SignificandInterval};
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

/// The field of the exponent and the fraction of a number other than zero were it not
/// subnormal, and by how much the field is then too large.
fn normal(value: &str, precision: Precision) -> (String, String, String) {
    let (exponent, significand) = format_widths(precision);
    let fraction = significand - 1;
    let factor = format!("((_ to_fp {exponent} {significand}) RNE 18446744073709551616.0)");
    let subnormal = format!("(fp.isSubnormal {value})");
    let scaled = bits(
        &format!("(ite {subnormal} (fp.mul RNE {value} {factor}) {value})"),
        precision,
    );
    let field = format!(
        "(bvand (bvlshr {scaled} {}) {})",
        constant(fraction.into()),
        constant(mask(exponent))
    );
    let moved = format!("(ite {subnormal} {} {})", constant(64), constant(0));
    (field, low(&scaled, fraction), moved)
}

fn encoded(value: f64, precision: Precision) -> u64 {
    match precision {
        Precision::Single => (value as f32).to_bits().into(),
        Precision::Double => value.to_bits(),
    }
}

fn scaled_significand(
    value: &str,
    raw: &str,
    precision: Precision,
    (interval, positive, refused): (SignificandInterval, bool, bool),
) -> String {
    let (exponent, significand) = format_widths(precision);
    let (field, fraction, _) = normal(value, precision);
    let [one, half] = [1.0, 0.5].map(|value| constant(encoded(value, precision)));
    let first = |value: &str| format!("((_ extract 0 0) {value})");
    let start = match interval {
        SignificandInterval::OneToTwo => one.clone(),
        // The bias is odd.
        SignificandInterval::HalfToTwo => {
            format!("(ite (= {} #b1) {one} {half})", first(&field))
        }
        SignificandInterval::HalfToOne => half,
        SignificandInterval::ThreeQuartersToThreeHalves => {
            let top = significand - 2;
            format!("(ite (= ((_ extract {top} {top}) {fraction}) #b1) {half} {one})")
        }
    };
    let magnitude = format!(
        "(ite (or (fp.isZero {value}) (fp.isInfinite {value})) {one} (bvor {start} {fraction}))"
    );
    let signed = if positive {
        magnitude
    } else {
        let sign = constant(1 << (precision.bits() - 1));
        format!("(bvor {magnitude} (bvand {raw} {sign}))")
    };
    let mut none = format!("(fp.isNaN {value})");
    if refused {
        none = format!("(or {none} (and (fp.isNegative {value}) (not (fp.isZero {value}))))");
    }
    let nan = bits(&format!("(_ NaN {exponent} {significand})"), precision);
    format!("(ite {none} {nan} {signed})")
}

/// The one of two floats, each given as itself and as its bits, that the operation takes.
fn chosen(
    precision: Precision,
    (larger, absolute, sign): (bool, bool, ChosenSign),
    [(a, first), (b, second)]: [(&str, &str); 2],
) -> String {
    let width = u32::from(precision.bits());
    let quiet = format_widths(precision).1 - 2;
    let (first, second) = (low(first, width), low(second, width));
    let magnitude = |value: &str| low(value, width - 1);
    let top = constant(1 << (width - 1));
    let negative = format!("(fp.isNegative {a})");
    let (equal, less) = if absolute {
        let (a, b) = (magnitude(&first), magnitude(&second));
        (format!("(= {a} {b})"), format!("(bvult {a} {b})"))
    } else {
        (format!("(fp.eq {a} {b})"), format!("(fp.lt {a} {b})"))
    };
    let smaller = format!("(ite {equal} {negative} {less})");
    let (then, otherwise) = if larger {
        (&second, &first)
    } else {
        (&first, &second)
    };
    let number = format!(
        "(ite (fp.isNaN {b}) {first} (ite (fp.isNaN {a}) {second} (ite {smaller} {then} {otherwise})))"
    );
    let signed = match sign {
        ChosenSign::First => format!("(bvor (bvand {first} {top}) {})", magnitude(&number)),
        ChosenSign::Chosen => number,
        ChosenSign::Positive => magnitude(&number),
        ChosenSign::Negative => format!("(bvor {top} {})", magnitude(&number)),
    };
    let signaling = |value: &str, raw: &str| {
        format!("(and (fp.isNaN {value}) (= ((_ extract {quiet} {quiet}) {raw}) #b0))")
    };
    let quieted = |raw: &str| format!("(bvor {raw} {})", constant(1 << quiet));
    format!(
        "(ite {} {} (ite {} {} {signed}))",
        signaling(a, &first),
        quieted(&first),
        signaling(b, &second),
        quieted(&second)
    )
}

fn fixed(precision: Precision, args: &[Value]) -> String {
    let width = u32::from(precision.bits());
    let quiet = format_widths(precision).1 - 2;
    let (old, value) = (low(&args[0].term, width), low(&args[1].term, width));
    let sign = 1u64 << (width - 1);
    let infinity = encoded(f64::INFINITY, precision);
    let nan = infinity | 1 << quiet;
    let magnitude = low(&value, width - 1);
    let is = |term: &str, bits: u64| format!("(= {term} {})", constant(bits));
    let place = |class: u64| constant(4 * class);
    let of_sign = |class: u64| {
        format!(
            "(ite {} {} {})",
            is(&format!("(bvand {value} {})", constant(sign)), 0),
            place(class),
            place(class - 1)
        )
    };
    let shift = format!(
        "(ite (bvugt {magnitude} {}) (ite (= ((_ extract {quiet} {quiet}) {value}) #b1) {} {}) (ite {} {} (ite {} {} (ite {} {} {}))))",
        constant(infinity),
        place(0),
        place(1),
        is(&magnitude, 0),
        place(2),
        is(&value, encoded(1.0, precision)),
        place(3),
        is(&magnitude, infinity),
        of_sign(5),
        of_sign(7)
    );
    let response = format!("(bvand (bvlshr {} {shift}) {})", args[2].term, constant(15));
    let mut responses = vec![
        old,
        value.clone(),
        format!("(bvor {value} {})", constant(nan)),
        constant(sign | nan),
        constant(sign | infinity),
        constant(infinity),
        format!(
            "(bvor (bvand {value} {}) {})",
            constant(sign),
            constant(infinity)
        ),
        constant(sign),
        constant(0),
    ];
    responses.extend(
        FIXED
            .iter()
            .map(|value| constant(encoded(*value, precision))),
    );
    responses.extend([constant(infinity - 1), constant(sign | (infinity - 1))]);
    let last = responses.pop().expect("sixteen responses");
    responses
        .into_iter()
        .enumerate()
        .rev()
        .fold(last, |others, (index, result)| {
            format!("(ite {} {result} {others})", is(&response, index as u64))
        })
}

/// The conversions to and from half precision; a NaN keeps the top of its
/// payload, made quiet.
fn half(op: Operation, toward: &str, raw: &str) -> Option<String> {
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
        Operation::HalfToFloat { to, quiet: quieted } => {
            let (exponent, significand) = format_widths(to);
            let (quiet, shift) = match to {
                Precision::Single => (0x7fc0_0000, 13),
                Precision::Double => (0x7ff8_0000_0000_0000, 42),
            };
            let sign = shifted(
                format!("((_ zero_extend 63) {})", bit(raw, 15)),
                u32::from(to.bits()) - 1,
            );
            // The lowest bit of the pattern of a quiet NaN tells it from an infinity.
            let pattern = if quieted { quiet } else { quiet & (quiet << 1) };
            let nan = format!(
                "(bvor {sign} {} {})",
                constant(pattern),
                shifted(format!("(bvand {raw} {})", constant(0x3ff)), shift)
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
                "(ite (fp.isNaN {value}) {nan} ((_ zero_extend 48) (fp.to_ieee_bv ((_ to_fp 5 11) {toward} {value}))))"
            )
        }
        _ => return None,
    })
}

/// The conversions to and from the x87 80-bit format, and quieting, in
/// bit-vectors: through the floating-point theory the solver gives no answer for
/// a double widened and rounded back.
fn extended(op: Operation, args: &[Value]) -> Option<String> {
    if let Operation::Extended(op) = op {
        return extended_operation(op, args);
    }
    let (Operation::ExtendSignificand {
        from: precision, ..
    }
    | Operation::ExtendTop(precision)
    | Operation::RoundExtended(precision)
    | Operation::FloatQuiet(precision)) = op
    else {
        return None;
    };
    let mut terms = Terms::default();
    if let Operation::RoundExtended(_) = op {
        terms.bind("significand", args[0].term.clone());
        terms.bind("top", format!("((_ extract 15 0) {})", args[1].term));
        return Some(rounded(terms, precision));
    }
    let (exponent, significand) = format_widths(precision);
    let (width, fraction) = (exponent + significand, significand - 1);
    terms.bind(
        "x",
        format!("((_ extract {} 0) {})", width - 1, args[0].term),
    );
    terms.bind("sign", bits_of("x", width - 1, width - 1));
    terms.bind("exponent", bits_of("x", width - 2, fraction));
    terms.bind("fraction", bits_of("x", fraction - 1, 0));
    let special = format!("(= exponent {})", ones(exponent));
    terms.bind(
        "quiet",
        format!(
            "(ite (and {special} (not (= fraction {}))) (bvor fraction {}) fraction)",
            zeros(fraction),
            number(1 << (fraction - 1), fraction)
        ),
    );
    if let Operation::FloatQuiet(_) = op {
        return Some(terms.word("(concat sign exponent quiet)", width));
    }
    // A subnormal's leading bit becomes the integer bit.
    normalize(
        &mut terms,
        format!("(concat fraction {})", zeros(64 - fraction)),
    );
    let subnormal = format!("(= exponent {})", zeros(exponent));
    if let Operation::ExtendSignificand { quiet, .. } = op {
        let fraction_bits = if quiet { "quiet" } else { "fraction" };
        return Some(terms.word(
            &format!(
                "(ite {subnormal} n0 (concat #b1 {fraction_bits} {}))",
                zeros(63 - fraction)
            ),
            64,
        ));
    }
    let moved = moved();
    let rebias = number(rebias(precision), 15);
    Some(terms.word(
        &format!(
            "(concat sign (ite {subnormal} (ite (= fraction {}) {} (bvsub {rebias} ((_ zero_extend 9) {moved}))) (ite {special} {} (bvadd ((_ zero_extend {}) exponent) {rebias}))))",
            zeros(fraction),
            zeros(15),
            ones(15),
            15 - exponent
        ),
        16,
    ))
}

/// Binds `n0` to the 64 bits of `value` moved up by the powers of two there are
/// leading zeros for, which `z5` to `z0` tell.
fn normalize(terms: &mut Terms, value: String) {
    terms.bind("n6", value);
    for power in (0..6).rev() {
        let (from, to, shift) = (
            format!("n{}", power + 1),
            format!("n{power}"),
            1u32 << power,
        );
        terms.bind(
            &format!("z{power}"),
            format!("(= {} {})", bits_of(&from, 63, 64 - shift), zeros(shift)),
        );
        terms.bind(
            &to,
            format!(
                "(ite z{power} (concat {} {}) {from})",
                bits_of(&from, 63 - shift, 0),
                zeros(shift)
            ),
        );
    }
}

/// The zeros [`normalize`] found, in six bits.
fn moved() -> String {
    let bits: String = (0..6)
        .rev()
        .map(|power| format!(" (ite z{power} #b1 #b0)"))
        .collect();
    format!("(concat{bits})")
}

/// The operations on the x87 80-bit format whose results need no arithmetic.
fn extended_operation(op: ExtendedOp, args: &[Value]) -> Option<String> {
    let mut terms = Terms::default();
    match op {
        ExtendedOp::Significand(_) | ExtendedOp::Top(_) | ExtendedOp::RemainderStatus { .. } => {
            None
        }
        ExtendedOp::IntegerSignificand | ExtendedOp::IntegerTop => {
            terms.bind("x", args[0].term.clone());
            terms.bind("sign", bits_of("x", 63, 63));
            normalize(&mut terms, "(ite (= sign #b1) (bvneg x) x)".to_owned());
            Some(if op == ExtendedOp::IntegerSignificand {
                terms.word("n0", 64)
            } else {
                let exponent = format!(
                    "(bvsub {} ((_ zero_extend 9) {}))",
                    number(16383 + 63, 15),
                    moved()
                );
                terms.word(
                    &format!(
                        "(ite (= x {}) {} (concat sign {exponent}))",
                        zeros(64),
                        zeros(16)
                    ),
                    16,
                )
            })
        }
        ExtendedOp::ToInteger { bits, rounding } => {
            split(&mut terms, "a", args);
            Some(to_integer(terms, u32::from(bits), rounding))
        }
        ExtendedOp::Equal
        | ExtendedOp::Less
        | ExtendedOp::LessEqual
        | ExtendedOp::Unordered
        | ExtendedOp::Relation => {
            split(&mut terms, "a", args);
            split(&mut terms, "b", &args[2..]);
            terms.bind("unordered", "(or a_none b_none)".to_owned());
            for side in ["a", "b"] {
                terms.bind(
                    &format!("{side}_size"),
                    format!(
                        "(ite (= {side} {}) {} (concat #b0 {side}_power {side}))",
                        zeros(64),
                        zeros(80)
                    ),
                );
                terms.bind(
                    &format!("{side}_key"),
                    format!("(ite {side}_negative (bvneg {side}_size) {side}_size)"),
                );
            }
            if op == ExtendedOp::Relation {
                let [greater, less, equal, unordered] =
                    vlk_ir::ir::RELATIONS.map(|bits| number(bits, 16));
                return Some(terms.word(
                    &format!(
                        "(ite unordered {unordered} (ite (= a_key b_key) {equal} (ite (bvslt a_key b_key) {less} {greater})))"
                    ),
                    16,
                ));
            }
            let test = match op {
                ExtendedOp::LessEqual => "(and (not unordered) (bvsle a_key b_key))",
                ExtendedOp::Equal => "(and (not unordered) (= a_key b_key))",
                ExtendedOp::Less => "(and (not unordered) (bvslt a_key b_key))",
                ExtendedOp::Unordered => "unordered",
                _ => return None,
            };
            Some(terms.word(&format!("(ite {test} #b1 #b0)"), 1))
        }
    }
}

/// Names the parts of the value whose significand and top are the first two of
/// `args`: whether it is no number, its sign and the exponent it counts with.
fn split(terms: &mut Terms, name: &str, args: &[Value]) {
    let field = format!("{name}_field");
    terms.bind(name, args[0].term.clone());
    terms.bind(&field, bits_of(&args[1].term, 14, 0));
    terms.bind(
        &format!("{name}_negative"),
        format!("(= {} #b1)", bits_of(&args[1].term, 15, 15)),
    );
    terms.bind(
        &format!("{name}_power"),
        format!("(ite (= {field} {}) {} {field})", zeros(15), number(1, 15)),
    );
    terms.bind(
        &format!("{name}_none"),
        format!(
            "(or (and (not (= {field} {})) (= {} #b0)) (and (= {field} {}) (not (= {} {}))))",
            zeros(15),
            bits_of(name, 63, 63),
            ones(15),
            bits_of(name, 62, 0),
            zeros(63)
        ),
    );
}

/// The value `a` rounded to an integer of `bits` bits.
fn to_integer(mut terms: Terms, bits: u32, mode: Rounding) -> String {
    let largest = number(16383 + 63, 15);
    terms.bind("dropped", format!("(bvsub {largest} a_power)"));
    // Past 66 places nothing is left that rounding could see.
    terms.bind(
        "placed",
        format!(
            "(bvlshr (concat a {}) ((_ zero_extend 115) (ite (bvugt dropped {1}) {1} dropped)))",
            zeros(66),
            number(66, 15)
        ),
    );
    terms.bind("whole", bits_of("placed", 129, 66));
    terms.bind("rest", bits_of("placed", 65, 0));
    let half = format!("(bvshl {} {})", number(1, 66), number(65, 66));
    let some = format!("(not (= rest {}))", zeros(66));
    terms.bind(
        "up",
        match mode {
            Rounding::NearestEven => format!(
                "(or (bvugt rest {half}) (and (= rest {half}) (= {} #b1)))",
                bits_of("whole", 0, 0)
            ),
            Rounding::NearestAway => format!("(bvuge rest {half})"),
            Rounding::Down => format!("(and a_negative {some})"),
            Rounding::Up => format!("(and (not a_negative) {some})"),
            Rounding::TowardZero => "false".to_owned(),
        },
    );
    terms.bind(
        "rounded",
        format!(
            "(bvadd (concat #b0 whole) (ite up {} {}))",
            number(1, 65),
            zeros(65)
        ),
    );
    let lowest = 1u64 << (bits - 1);
    let limit = number(lowest, 65);
    let fits = format!(
        "(and (not a_none) (bvule a_power {largest}) (ite a_negative (bvule rounded {limit}) (bvult rounded {limit})))"
    );
    terms.bind("size", bits_of("rounded", bits - 1, 0));
    terms.word(
        &format!(
            "(ite {fits} (ite a_negative (bvneg size) size) {})",
            number(lowest, bits)
        ),
        bits,
    )
}

/// `significand` and `top` rounded to nearest, ties to even.
fn rounded(mut terms: Terms, precision: Precision) -> String {
    let (exponent, significand) = format_widths(precision);
    let (width, fraction) = (exponent + significand, significand - 1);
    let lowest = rebias(precision) + 1;
    let special = (1 << exponent) - 1;
    terms.bind("sign", bits_of("top", 15, 15));
    terms.bind("field", bits_of("top", 14, 0));
    terms.bind("integer", bits_of("significand", 63, 63));
    terms.bind("rest", bits_of("significand", 62, 0));
    terms.bind(
        "power",
        format!("(ite (= field {}) {} field)", zeros(15), number(1, 15)),
    );
    terms.bind("small", format!("(bvult power {})", number(lowest, 15)));
    // Past 66 places nothing is left that rounding could see.
    terms.bind("below", format!("(bvsub {} power)", number(lowest, 15)));
    terms.bind("wide", format!("(concat significand {})", zeros(64)));
    terms.bind(
        "placed",
        format!(
            "(ite small (bvlshr wide ((_ zero_extend 113) (ite (bvugt below {0}) {0} below))) wide)",
            number(66, 15)
        ),
    );
    let last = 128 - significand;
    terms.bind(
        "up",
        format!(
            "(and (= {} #b1) (or (= {} #b1) (not (= {} {}))))",
            bits_of("placed", last - 1, last - 1),
            bits_of("placed", last, last),
            bits_of("placed", last - 2, 0),
            zeros(last - 1)
        ),
    );
    // The integer bit adds one to the exponent field, as does a carry out of
    // the fraction.
    terms.bind(
        "magnitude",
        format!(
            "(bvadd (ite small {} (concat #b0 {} {})) ((_ zero_extend {exponent}) {}) (ite up {} {}))",
            zeros(width),
            bits_of(
                &format!("(bvsub power {})", number(lowest, 15)),
                exponent - 1,
                0
            ),
            zeros(fraction),
            bits_of("placed", 127, last),
            number(1, width),
            zeros(width)
        ),
    );
    let infinity = number(special << fraction, width);
    let value = format!(
        "(bvor (concat sign {}) (ite (or (bvuge power {}) (bvuge magnitude {infinity})) {infinity} magnitude))",
        zeros(width - 1),
        number(lowest - 1 + special, 15)
    );
    // No value has a clear integer bit under an exponent: it gives the default
    // NaN.
    terms.word(
        &format!(
            "(ite (and (= integer #b0) (not (= field {}))) (concat {} {}) (ite (and (= field {}) (not (= rest {}))) (concat sign {} {}) {value}))",
            zeros(15),
            ones(exponent + 2),
            zeros(fraction - 1),
            ones(15),
            zeros(63),
            ones(exponent + 1),
            bits_of("rest", 61, 63 - fraction)
        ),
        width,
    )
}

/// How much larger an exponent field is in the extended format.
fn rebias(precision: Precision) -> u64 {
    match precision {
        Precision::Single => 16383 - 127,
        Precision::Double => 16383 - 1023,
    }
}

fn number(value: u64, bits: u32) -> String {
    format!("(_ bv{value} {bits})")
}

fn zeros(bits: u32) -> String {
    number(0, bits)
}

fn ones(bits: u32) -> String {
    format!("#b{}", "1".repeat(bits as usize))
}

fn bits_of(value: &str, high: u32, low: u32) -> String {
    format!("((_ extract {high} {low}) {value})")
}

/// Names for the parts of a term, each of which may read those before it.
#[derive(Default)]
struct Terms(Vec<(String, String)>);

impl Terms {
    fn bind(&mut self, name: &str, term: String) {
        self.0.push((name.to_owned(), term));
    }

    /// `value` of `bits` bits under the names, extended to a word.
    fn word(self, value: &str, bits: u32) -> String {
        let value = if bits == 64 {
            value.to_owned()
        } else {
            format!("((_ zero_extend {}) {value})", 64 - bits)
        };
        self.0.into_iter().rev().fold(value, |inner, (name, term)| {
            format!("(let (({name} {term})) {inner})")
        })
    }
}

pub(super) fn operation(op: Operation, args: &[Value]) -> Option<String> {
    let (op, toward) = match op {
        Operation::Rounded {
            operation,
            rounding: toward,
        } => (operation.nearest(), rounding(toward)),
        other => (other, "RNE"),
    };
    if let Some(converted) = half(op, toward, &args[0].term).or_else(|| extended(op, args)) {
        return Some(converted);
    }
    let precision = match op {
        Operation::FloatAdd(p)
        | Operation::FloatSub(p)
        | Operation::FloatMul(p)
        | Operation::FloatDiv(p)
        | Operation::FloatSqrt(p)
        | Operation::FloatNegate(p)
        | Operation::FloatNegateNumber(p)
        | Operation::FloatAbs(p)
        | Operation::FloatRound(p, _)
        | Operation::FloatMulAdd(p)
        | Operation::FloatScale(p)
        | Operation::FloatEqual(p)
        | Operation::FloatLess(p)
        | Operation::FloatLessEqual(p)
        | Operation::FloatUnordered(p)
        | Operation::FloatExtreme { precision: p, .. }
        | Operation::FloatChoice { precision: p, .. }
        | Operation::FloatExponent(p)
        | Operation::FloatSignificand { precision: p, .. }
        | Operation::FloatFixup(p)
        | Operation::ReciprocalStep { precision: p, .. } => p,
        Operation::IntToFloat { to, .. } => to,
        Operation::FloatConvert { from, .. } | Operation::FloatToInt { from, .. } => from,
        _ => return None,
    };
    let raw = &args[0].term;
    let a = float(raw, precision);
    let b = args.get(1).map(|value| float(&value.term, precision));
    let truth = |test: String| format!("(ite {test} {} {})", constant(1), constant(0));
    let two = |operator: &str| {
        let b = b.as_ref().expect("binary float operation");
        format!("({operator} {a} {b})")
    };
    let result = match op {
        Operation::FloatNegate(_) | Operation::FloatNegateNumber(_) => {
            let value = low(raw, u32::from(precision.bits()));
            let sign = constant(1u64 << (precision.bits() - 1));
            let negated = format!("(bvxor {value} {sign})");
            return Some(if let Operation::FloatNegate(_) = op {
                negated
            } else {
                format!("(ite (fp.isNaN {a}) {value} {negated})")
            });
        }
        Operation::FloatAbs(_) => {
            return Some(format!(
                "(bvand {raw} {})",
                constant(vlk_ir::ir::semantics::mask(u32::from(precision.bits()) - 1))
            ));
        }
        Operation::FloatEqual(_) => return Some(truth(two("fp.eq"))),
        Operation::FloatLess(_) => return Some(truth(two("fp.lt"))),
        Operation::FloatLessEqual(_) => return Some(truth(two("fp.leq"))),
        Operation::FloatExtreme {
            larger, numbers, ..
        } => {
            let b = b.expect("binary float operation");
            let width = u32::from(precision.bits());
            let (first, second) = (low(raw, width), low(&args[1].term, width));
            let nan = bits(&format!("(fp.add RNE {a} {b})"), precision);
            let unordered = if numbers {
                let quiet = match precision {
                    Precision::Double => 51,
                    Precision::Single => 22,
                };
                let lost = |value: &str, raw: &str| {
                    format!("(and (fp.isNaN {value}) (= ((_ extract {quiet} {quiet}) {raw}) #b1))")
                };
                format!(
                    "(ite (and {} (not (fp.isNaN {b}))) {second} (ite (and {} (not (fp.isNaN {a}))) {first} {nan}))",
                    lost(&a, &first),
                    lost(&b, &second)
                )
            } else {
                nan
            };
            let zeros = if larger { "bvand" } else { "bvor" };
            let chosen = if larger { "fp.gt" } else { "fp.lt" };
            return Some(format!(
                "(ite (or (fp.isNaN {a}) (fp.isNaN {b})) {unordered} (ite (fp.eq {a} {b}) ({zeros} {first} {second}) (ite ({chosen} {a} {b}) {first} {second})))"
            ));
        }
        Operation::FloatUnordered(_) => {
            return Some(truth(format!(
                "(or (fp.isNaN {a}) (fp.isNaN {}))",
                b.expect("binary float operation")
            )));
        }
        Operation::FloatChoice {
            larger,
            absolute,
            sign,
            ..
        } => {
            let b = b.expect("binary float operation");
            return Some(chosen(
                precision,
                (larger, absolute, sign),
                [(&a, raw), (&b, &args[1].term)],
            ));
        }
        Operation::FloatExponent(_) => {
            let (exponent, significand) = format_widths(precision);
            let (field, _, moved) = normal(&a, precision);
            let bias = (1u64 << (exponent - 1)) - 1;
            let number = format!(
                "((_ to_fp {exponent} {significand}) RNE (bvsub {field} (bvadd {} {moved})))",
                constant(bias)
            );
            format!(
                "(ite (fp.isNaN {a}) {a} (ite (fp.isZero {a}) (_ -oo {exponent} {significand}) (ite (fp.isInfinite {a}) (_ +oo {exponent} {significand}) {number})))"
            )
        }
        Operation::FloatSignificand {
            interval,
            positive,
            refused,
            ..
        } => {
            return Some(scaled_significand(
                &a,
                &low(raw, u32::from(precision.bits())),
                precision,
                (interval, positive, refused),
            ));
        }
        Operation::FloatFixup(_) => return Some(fixed(precision, args)),
        Operation::FloatAdd(_) => two(&format!("fp.add {toward}")),
        Operation::FloatSub(_) => two(&format!("fp.sub {toward}")),
        Operation::FloatMul(_) => two(&format!("fp.mul {toward}")),
        Operation::FloatDiv(_) => two(&format!("fp.div {toward}")),
        Operation::FloatSqrt(_) => format!("(fp.sqrt {toward} {a})"),
        Operation::FloatMulAdd(_) => format!(
            "(fp.fma {toward} {a} {} {})",
            b.expect("ternary float operation"),
            float(&args[2].term, precision)
        ),
        Operation::FloatScale(_) => {
            let b = b.expect("binary float operation");
            let (exponent, significand) = format_widths(precision);
            let fraction = significand - 1;
            let quiet = fraction - 1;
            let number = |value: &str| format!("((_ to_fp {exponent} {significand}) RNE {value})");
            // The product is exact with the exponents of the sort it is made in.
            let (least, most) = (number("(- 5000.0)"), number("5000.0"));
            let power = format!(
                "((_ fp.to_sbv 15) RTN (ite (fp.lt {b} {least}) {least} (ite (fp.gt {b} {most}) {most} {b})))"
            );
            let factor = format!("(fp #b0 (bvadd {power} (_ bv16383 15)) (_ bv0 {fraction}))");
            let scaled = format!(
                "((_ to_fp {exponent} {significand}) {toward} (fp.mul RNE ((_ to_fp 15 {significand}) RNE {a}) {factor}))"
            );
            let factor =
                format!("(ite (fp.isPositive {b}) {b} (_ +zero {exponent} {significand}))");
            format!(
                "(ite (fp.isInfinite {b}) (ite (and (fp.isNaN {a}) (= ((_ extract {quiet} {quiet}) {raw}) #b1)) {factor} (fp.mul RNE {a} {factor})) (ite (or (fp.isNaN {a}) (fp.isNaN {b})) (fp.add RNE {a} {b}) {scaled}))"
            )
        }
        Operation::ReciprocalStep { square_root, .. } => {
            let b = b.expect("binary float operation");
            let (exponent, significand) = format_widths(precision);
            let number = |value: &str| format!("((_ to_fp {exponent} {significand}) RNE {value})");
            let step =
                |a: &str, from: &str| format!("(fp.fma RNE (fp.neg {a}) {b} {})", number(from));
            let (none, step) = if square_root {
                // Half of the difference is in range where the difference is not.
                let (twice, two) = (step(&a, "3.0"), number("2.0"));
                let halved = step(&format!("(fp.div RNE {a} {two})"), "1.5");
                let step =
                    format!("(ite (fp.isInfinite {twice}) {halved} (fp.div RNE {twice} {two}))");
                (number("1.5"), step)
            } else {
                (number("2.0"), step(&a, "2.0"))
            };
            format!(
                "(ite (or (and (fp.isInfinite {a}) (fp.isZero {b})) (and (fp.isZero {a}) (fp.isInfinite {b}))) {none} {step})"
            )
        }
        Operation::FloatRound(_, mode) => format!("(fp.roundToIntegral {} {a})", rounding(mode)),
        Operation::FloatConvert { to, .. } => {
            let (exponent, significand) = format_widths(to);
            return Some(bits(
                &format!("((_ to_fp {exponent} {significand}) {toward} {a})"),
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
                "((_ {operator} {exponent} {significand}) {toward} ((_ extract {} 0) {raw}))",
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
