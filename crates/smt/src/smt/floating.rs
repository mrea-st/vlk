use super::term::{Format, Sort, Term, Terms};
use vlk_ir::ir::semantics::{FIXED, mask};
use vlk_ir::ir::{ChosenSign, ExtendedOp, Limit, Operation, Rounding, SignificandInterval};
use vlk_types::types::Precision;

/// Half precision.
const HALF: Format = Format {
    exponent: 5,
    significand: 11,
};

fn format(precision: Precision) -> Format {
    let (exponent, significand) = match precision {
        Precision::Single => (8, 24),
        Precision::Double => (11, 53),
    };
    Format {
        exponent,
        significand,
    }
}

fn float(t: &Terms, value: Term, precision: Precision) -> Term {
    let bits = u32::from(precision.bits());
    t.float(t.extract(value, bits - 1, 0), format(precision))
}

fn bits(t: &Terms, value: Term, precision: Precision) -> Term {
    let result = t.encoding(value);
    if precision == Precision::Single {
        t.zero_extend(result, 32)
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

fn decimal(t: &Terms, value: &str, format: Format) -> Term {
    t.converted("to_fp", "RNE", t.symbol(value, Sort::Real), format)
}

/// The field of the exponent and the fraction of a number other than zero were it not
/// subnormal, and by how much the field is then too large.
fn normal(t: &Terms, value: Term, precision: Precision) -> (Term, Term, Term) {
    let format = format(precision);
    let fraction = format.significand - 1;
    let factor = decimal(t, "18446744073709551616.0", format);
    let subnormal = t.test("fp.isSubnormal", &[value]);
    let scaled = t.rounded("fp.mul", "RNE", &[value, factor]);
    let scaled = bits(t, t.choose(subnormal, scaled, value), precision);
    let field = t.apply(
        "bvand",
        &[
            t.apply("bvlshr", &[scaled, t.constant(fraction.into())]),
            t.constant(mask(format.exponent)),
        ],
    );
    let moved = t.choose(subnormal, t.constant(64), t.constant(0));
    (field, t.low(scaled, fraction), moved)
}

fn encoded(value: f64, precision: Precision) -> u64 {
    match precision {
        Precision::Single => (value as f32).to_bits().into(),
        Precision::Double => value.to_bits(),
    }
}

fn scaled_significand(
    t: &Terms,
    (value, raw): (Term, Term),
    precision: Precision,
    (interval, positive, refused): (SignificandInterval, bool, bool),
) -> Term {
    let format = format(precision);
    let (field, fraction, _) = normal(t, value, precision);
    let [one, half] = [1.0, 0.5].map(|value| t.constant(encoded(value, precision)));
    let start = match interval {
        SignificandInterval::OneToTwo => one,
        // The bias is odd.
        SignificandInterval::HalfToTwo => t.choose(t.set(field, 0), one, half),
        SignificandInterval::HalfToOne => half,
        SignificandInterval::ThreeQuartersToThreeHalves => {
            t.choose(t.set(fraction, format.significand - 2), half, one)
        }
    };
    let is = |test: &'static str| t.test(test, &[value]);
    let magnitude = t.choose(
        t.test("or", &[is("fp.isZero"), is("fp.isInfinite")]),
        one,
        t.apply("bvor", &[start, fraction]),
    );
    let signed = if positive {
        magnitude
    } else {
        let sign = t.constant(1 << (precision.bits() - 1));
        t.apply("bvor", &[magnitude, t.apply("bvand", &[raw, sign])])
    };
    let mut none = is("fp.isNaN");
    if refused {
        let below = t.test("and", &[is("fp.isNegative"), t.not(is("fp.isZero"))]);
        none = t.test("or", &[none, below]);
    }
    let nan = bits(t, t.special("NaN", format), precision);
    t.choose(none, nan, signed)
}

/// The one of two floats, each given as itself and as its bits, that the operation takes.
fn chosen(
    t: &Terms,
    precision: Precision,
    (larger, absolute, sign): (bool, bool, ChosenSign),
    [(a, first), (b, second)]: [(Term, Term); 2],
) -> Term {
    let width = u32::from(precision.bits());
    let quiet = format(precision).significand - 2;
    let (first, second) = (t.low(first, width), t.low(second, width));
    let magnitude = |value: Term| t.low(value, width - 1);
    let top = t.constant(1 << (width - 1));
    let nan = |value: Term| t.test("fp.isNaN", &[value]);
    let negative = t.test("fp.isNegative", &[a]);
    let (equal, less) = if absolute {
        let sizes = [magnitude(first), magnitude(second)];
        (t.test("=", &sizes), t.test("bvult", &sizes))
    } else {
        (t.test("fp.eq", &[a, b]), t.test("fp.lt", &[a, b]))
    };
    let smaller = t.choose(equal, negative, less);
    let (then, otherwise) = if larger {
        (second, first)
    } else {
        (first, second)
    };
    let number = t.choose(smaller, then, otherwise);
    let number = t.choose(nan(b), first, t.choose(nan(a), second, number));
    let signed = match sign {
        ChosenSign::First => {
            let sign = t.apply("bvand", &[first, top]);
            t.apply("bvor", &[sign, magnitude(number)])
        }
        ChosenSign::Chosen => number,
        ChosenSign::Positive => magnitude(number),
        ChosenSign::Negative => t.apply("bvor", &[top, magnitude(number)]),
    };
    let signaling = |value: Term, raw: Term| {
        let loud = t.equal(t.extract(raw, quiet, quiet), t.zeros(1));
        t.test("and", &[nan(value), loud])
    };
    let quieted = |raw: Term| t.apply("bvor", &[raw, t.constant(1 << quiet)]);
    t.choose(
        signaling(a, first),
        quieted(first),
        t.choose(signaling(b, second), quieted(second), signed),
    )
}

fn fixed(t: &Terms, precision: Precision, args: &[Term]) -> Term {
    let width = u32::from(precision.bits());
    let quiet = format(precision).significand - 2;
    let (old, value) = (t.low(args[0], width), t.low(args[1], width));
    let sign = 1u64 << (width - 1);
    let infinity = encoded(f64::INFINITY, precision);
    let nan = infinity | 1 << quiet;
    let magnitude = t.low(value, width - 1);
    let is = |term: Term, bits: u64| t.equal(term, t.constant(bits));
    let place = |class: u64| t.constant(4 * class);
    let signed = t.apply("bvand", &[value, t.constant(sign)]);
    let of_sign = |class: u64| t.choose(is(signed, 0), place(class), place(class - 1));
    let number = t.choose(is(magnitude, infinity), of_sign(5), of_sign(7));
    let one = is(value, encoded(1.0, precision));
    let number = t.choose(is(magnitude, 0), place(2), t.choose(one, place(3), number));
    let shift = t.choose(
        t.test("bvugt", &[magnitude, t.constant(infinity)]),
        t.choose(t.set(value, quiet), place(0), place(1)),
        number,
    );
    let response = t.apply(
        "bvand",
        &[t.apply("bvlshr", &[args[2], shift]), t.constant(15)],
    );
    let mut responses = vec![
        old,
        value,
        t.apply("bvor", &[value, t.constant(nan)]),
        t.constant(sign | nan),
        t.constant(sign | infinity),
        t.constant(infinity),
        t.apply("bvor", &[signed, t.constant(infinity)]),
        t.constant(sign),
        t.constant(0),
    ];
    responses.extend(
        FIXED
            .iter()
            .map(|value| t.constant(encoded(*value, precision))),
    );
    responses.extend([infinity - 1, sign | (infinity - 1)].map(|value| t.constant(value)));
    let last = responses.pop().expect("sixteen responses");
    responses
        .into_iter()
        .enumerate()
        .rev()
        .fold(last, |others, (index, result)| {
            t.choose(is(response, index as u64), result, others)
        })
}

/// The conversions to and from half precision; a NaN keeps the top of its
/// payload, made quiet.
fn half(t: &Terms, op: Operation, toward: &'static str, raw: Term) -> Option<Term> {
    let shifted =
        |value: Term, shift: u32| t.apply("bvshl", &[value, t.constant(u64::from(shift))]);
    let sign = |from: u32, to: u32| shifted(t.zero_extend(t.extract(raw, from, from), 63), to);
    Some(match op {
        Operation::HalfToFloat { to, quiet: quieted } => {
            let (quiet, shift) = match to {
                Precision::Single => (0x7fc0_0000, 13),
                Precision::Double => (0x7ff8_0000_0000_0000, 42),
            };
            // The lowest bit of the pattern of a quiet NaN tells it from an infinity.
            let pattern = if quieted { quiet } else { quiet & (quiet << 1) };
            let payload = t.apply("bvand", &[raw, t.constant(0x3ff)]);
            let nan = t.apply(
                "bvor",
                &[
                    sign(15, u32::from(to.bits()) - 1),
                    t.constant(pattern),
                    shifted(payload, shift),
                ],
            );
            let value = t.float(t.extract(raw, 15, 0), HALF);
            let value = bits(t, t.converted("to_fp", "RNE", value, format(to)), to);
            let special = t.equal(t.extract(raw, 14, 10), t.ones(5));
            let infinite = t.equal(t.extract(raw, 9, 0), t.zeros(10));
            t.choose(t.test("and", &[special, t.not(infinite)]), nan, value)
        }
        Operation::FloatToHalf(from) => {
            let shift = match from {
                Precision::Single => 13,
                Precision::Double => 42,
            };
            let payload = t.apply("bvlshr", &[raw, t.constant(shift)]);
            let nan = t.apply(
                "bvor",
                &[
                    sign(u32::from(from.bits()) - 1, 15),
                    t.constant(0x7e00),
                    t.apply("bvand", &[payload, t.constant(0x1ff)]),
                ],
            );
            let value = float(t, raw, from);
            let converted = t.encoding(t.converted("to_fp", toward, value, HALF));
            t.choose(
                t.test("fp.isNaN", &[value]),
                nan,
                t.zero_extend(converted, 48),
            )
        }
        _ => return None,
    })
}

/// The conversions to and from the x87 80-bit format, and quieting, in
/// bit-vectors: through the floating-point theory the solver gives no answer for
/// a double widened and rounded back.
fn extended(t: &Terms, op: Operation, args: &[Term]) -> Option<Term> {
    if let Operation::Extended(op) = op {
        return extended_operation(t, op, args);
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
    let mut parts = Parts::new(t);
    if let Operation::RoundExtended(_) = op {
        return Some(rounded(parts, args, precision));
    }
    let Format {
        exponent: exponent_bits,
        significand,
    } = format(precision);
    let (width, fraction_bits) = (exponent_bits + significand, significand - 1);
    let x = parts.bind("x", t.extract(args[0], width - 1, 0));
    let sign = parts.bind("sign", t.extract(x, width - 1, width - 1));
    let exponent = parts.bind("exponent", t.extract(x, width - 2, fraction_bits));
    let fraction = parts.bind("fraction", t.extract(x, fraction_bits - 1, 0));
    let special = t.equal(exponent, t.ones(exponent_bits));
    let infinite = t.equal(fraction, t.zeros(fraction_bits));
    let quiet_bit = t.number(1 << (fraction_bits - 1), fraction_bits);
    let quieted = parts.bind(
        "quiet",
        t.choose(
            t.test("and", &[special, t.not(infinite)]),
            t.apply("bvor", &[fraction, quiet_bit]),
            fraction,
        ),
    );
    if let Operation::FloatQuiet(_) = op {
        return Some(parts.word(t.concat(&[sign, exponent, quieted])));
    }
    // A subnormal's leading bit becomes the integer bit.
    let (normal, moved) = normalized(
        &mut parts,
        t.concat(&[fraction, t.zeros(64 - fraction_bits)]),
    );
    let subnormal = t.equal(exponent, t.zeros(exponent_bits));
    if let Operation::ExtendSignificand { quiet, .. } = op {
        let fraction = if quiet { quieted } else { fraction };
        let whole = t.concat(&[t.ones(1), fraction, t.zeros(63 - fraction_bits)]);
        return Some(parts.word(t.choose(subnormal, normal, whole)));
    }
    let rebias = t.number(rebias(precision).into(), 15);
    let raised = t.apply("bvsub", &[rebias, t.zero_extend(moved, 9)]);
    let of_subnormal = t.choose(infinite, t.zeros(15), raised);
    let raised = t.apply(
        "bvadd",
        &[t.zero_extend(exponent, 15 - exponent_bits), rebias],
    );
    let of_normal = t.choose(special, t.ones(15), raised);
    Some(parts.word(t.concat(&[sign, t.choose(subnormal, of_subnormal, of_normal)])))
}

/// The 64 bits of `value` moved up by the powers of two there are leading zeros for, and how
/// many those are, in six bits.
fn normalized(parts: &mut Parts, value: Term) -> (Term, Term) {
    let t = parts.terms;
    let mut moved = parts.bind("n6", value);
    let mut zeros = Vec::new();
    for power in (0..6).rev() {
        let shift = 1u32 << power;
        let high = t.extract(moved, 63, 64 - shift);
        let zero = parts.bind(&format!("z{power}"), t.equal(high, t.zeros(shift)));
        let raised = t.concat(&[t.extract(moved, 63 - shift, 0), t.zeros(shift)]);
        moved = parts.bind(&format!("n{power}"), t.choose(zero, raised, moved));
        zeros.push(t.choose(zero, t.ones(1), t.zeros(1)));
    }
    (moved, t.concat(&zeros))
}

/// The operations on the x87 80-bit format whose results need no arithmetic.
fn extended_operation(t: &Terms, op: ExtendedOp, args: &[Term]) -> Option<Term> {
    let mut parts = Parts::new(t);
    match op {
        ExtendedOp::Significand(_) | ExtendedOp::Top(_) | ExtendedOp::RemainderStatus { .. } => {
            None
        }
        ExtendedOp::Class => {
            let significand = parts.bind("a", args[0]);
            let field = parts.bind("field", t.extract(args[1], 14, 0));
            let kind = |bits: u64| t.number(bits.into(), 16);
            let unnormal = t.equal(t.extract(significand, 63, 63), t.zeros(1));
            let whole = t.equal(t.extract(significand, 62, 0), t.zeros(63));
            let special = t.choose(whole, kind(0x500), kind(0x100));
            let number = t.choose(t.equal(field, t.ones(15)), special, kind(0x400));
            let small = t.choose(
                t.equal(significand, t.zeros(64)),
                kind(0x4000),
                kind(0x4400),
            );
            let class = t.choose(
                t.equal(field, t.zeros(15)),
                small,
                t.choose(unnormal, kind(0), number),
            );
            let sign = t.choose(t.set(args[1], 15), kind(0x200), kind(0));
            Some(parts.word(t.apply("bvor", &[class, sign])))
        }
        ExtendedOp::IntegerSignificand | ExtendedOp::IntegerTop => {
            let x = parts.bind("x", args[0]);
            let sign = parts.bind("sign", t.extract(x, 63, 63));
            let size = t.choose(t.equal(sign, t.ones(1)), t.apply("bvneg", &[x]), x);
            let (normal, moved) = normalized(&mut parts, size);
            Some(if op == ExtendedOp::IntegerSignificand {
                parts.word(normal)
            } else {
                let exponent = t.apply(
                    "bvsub",
                    &[t.number(16383 + 63, 15), t.zero_extend(moved, 9)],
                );
                parts.word(t.choose(
                    t.equal(x, t.zeros(64)),
                    t.zeros(16),
                    t.concat(&[sign, exponent]),
                ))
            })
        }
        ExtendedOp::ToInteger { bits, rounding } => {
            let value = split(&mut parts, "a", args);
            Some(to_integer(parts, &value, u32::from(bits), rounding))
        }
        ExtendedOp::Equal
        | ExtendedOp::Less
        | ExtendedOp::LessEqual
        | ExtendedOp::Unordered
        | ExtendedOp::Relation => {
            let a = split(&mut parts, "a", args);
            let b = split(&mut parts, "b", &args[2..]);
            let unordered = parts.bind("unordered", t.test("or", &[a.none, b.none]));
            let keys = [("a", a), ("b", b)].map(|(side, value)| {
                let size = t.concat(&[t.zeros(1), value.power, value.significand]);
                let zero = t.equal(value.significand, t.zeros(64));
                let size = parts.bind(&format!("{side}_size"), t.choose(zero, t.zeros(80), size));
                parts.bind(
                    &format!("{side}_key"),
                    t.choose(value.negative, t.apply("bvneg", &[size]), size),
                )
            });
            if op == ExtendedOp::Relation {
                let [greater, less, equal, none] =
                    vlk_ir::ir::RELATIONS.map(|bits| t.number(bits.into(), 16));
                let ordered = t.choose(t.test("bvslt", &keys), less, greater);
                let ordered = t.choose(t.test("=", &keys), equal, ordered);
                return Some(parts.word(t.choose(unordered, none, ordered)));
            }
            let ordered =
                |test: &'static str| t.test("and", &[t.not(unordered), t.test(test, &keys)]);
            let test = match op {
                ExtendedOp::LessEqual => ordered("bvsle"),
                ExtendedOp::Equal => ordered("="),
                ExtendedOp::Less => ordered("bvslt"),
                ExtendedOp::Unordered => unordered,
                _ => return None,
            };
            Some(parts.word(t.choose(test, t.ones(1), t.zeros(1))))
        }
    }
}

/// A value of the x87 80-bit format.
struct Extended {
    significand: Term,
    negative: Term,
    /// The exponent it counts with.
    power: Term,
    /// Whether it is no number.
    none: Term,
}

/// The value whose significand and top are the first two of `args`.
fn split(parts: &mut Parts, name: &str, args: &[Term]) -> Extended {
    let t = parts.terms;
    let significand = parts.bind(name, args[0]);
    let field = parts.bind(&format!("{name}_field"), t.extract(args[1], 14, 0));
    let negative = parts.bind(&format!("{name}_negative"), t.set(args[1], 15));
    let zero = t.equal(field, t.zeros(15));
    let power = parts.bind(
        &format!("{name}_power"),
        t.choose(zero, t.number(1, 15), field),
    );
    let unnormal = t.equal(t.extract(significand, 63, 63), t.zeros(1));
    let infinite = t.equal(t.extract(significand, 62, 0), t.zeros(63));
    let none = t.test(
        "or",
        &[
            t.test("and", &[t.not(zero), unnormal]),
            t.test("and", &[t.equal(field, t.ones(15)), t.not(infinite)]),
        ],
    );
    let none = parts.bind(&format!("{name}_none"), none);
    Extended {
        significand,
        negative,
        power,
        none,
    }
}

/// `value` rounded to an integer of `bits` bits.
fn to_integer(mut parts: Parts, value: &Extended, bits: u32, mode: Rounding) -> Term {
    let t = parts.terms;
    let largest = t.number(16383 + 63, 15);
    let dropped = parts.bind("dropped", t.apply("bvsub", &[largest, value.power]));
    // Past 66 places nothing is left that rounding could see.
    let most = t.number(66, 15);
    let places = t.choose(t.test("bvugt", &[dropped, most]), most, dropped);
    let wide = t.concat(&[value.significand, t.zeros(66)]);
    let placed = parts.bind(
        "placed",
        t.apply("bvlshr", &[wide, t.zero_extend(places, 115)]),
    );
    let whole = parts.bind("whole", t.extract(placed, 129, 66));
    let rest = parts.bind("rest", t.extract(placed, 65, 0));
    let half = t.apply("bvshl", &[t.number(1, 66), t.number(65, 66)]);
    let some = t.not(t.equal(rest, t.zeros(66)));
    let up = match mode {
        Rounding::NearestEven => {
            let tie = t.test("and", &[t.equal(rest, half), t.set(whole, 0)]);
            t.test("or", &[t.test("bvugt", &[rest, half]), tie])
        }
        Rounding::NearestAway => t.test("bvuge", &[rest, half]),
        Rounding::Down => t.test("and", &[value.negative, some]),
        Rounding::Up => t.test("and", &[t.not(value.negative), some]),
        Rounding::TowardZero => t.symbol("false", Sort::Bool),
    };
    let up = parts.bind("up", up);
    let whole = t.concat(&[t.zeros(1), whole]);
    let carry = t.choose(up, t.number(1, 65), t.zeros(65));
    let rounded = parts.bind("rounded", t.apply("bvadd", &[whole, carry]));
    let lowest = 1u128 << (bits - 1);
    let limit = t.number(lowest, 65);
    let fits = t.test(
        "and",
        &[
            t.not(value.none),
            t.test("bvule", &[value.power, largest]),
            t.choose(
                value.negative,
                t.test("bvule", &[rounded, limit]),
                t.test("bvult", &[rounded, limit]),
            ),
        ],
    );
    let size = parts.bind("size", t.extract(rounded, bits - 1, 0));
    let signed = t.choose(value.negative, t.apply("bvneg", &[size]), size);
    parts.word(t.choose(fits, signed, t.number(lowest, bits)))
}

/// The value whose significand and top are `args` rounded to nearest, ties to even.
fn rounded(mut parts: Parts, args: &[Term], precision: Precision) -> Term {
    let t = parts.terms;
    let Format {
        exponent,
        significand: significand_bits,
    } = format(precision);
    let (width, fraction) = (exponent + significand_bits, significand_bits - 1);
    let lowest = rebias(precision) + 1;
    let special = (1u32 << exponent) - 1;
    let significand = parts.bind("significand", args[0]);
    let top = parts.bind("top", t.extract(args[1], 15, 0));
    let sign = parts.bind("sign", t.extract(top, 15, 15));
    let field = parts.bind("field", t.extract(top, 14, 0));
    let integer = parts.bind("integer", t.extract(significand, 63, 63));
    let rest = parts.bind("rest", t.extract(significand, 62, 0));
    let zero = t.equal(field, t.zeros(15));
    let power = parts.bind("power", t.choose(zero, t.number(1, 15), field));
    let least = t.number(lowest.into(), 15);
    let small = parts.bind("small", t.test("bvult", &[power, least]));
    // Past 66 places nothing is left that rounding could see.
    let below = parts.bind("below", t.apply("bvsub", &[least, power]));
    let wide = parts.bind("wide", t.concat(&[significand, t.zeros(64)]));
    let most = t.number(66, 15);
    let places = t.choose(t.test("bvugt", &[below, most]), most, below);
    let moved = t.apply("bvlshr", &[wide, t.zero_extend(places, 113)]);
    let placed = parts.bind("placed", t.choose(small, moved, wide));
    let last = 128 - significand_bits;
    let exact = t.equal(t.extract(placed, last - 2, 0), t.zeros(last - 1));
    let up = parts.bind(
        "up",
        t.test(
            "and",
            &[
                t.set(placed, last - 1),
                t.test("or", &[t.set(placed, last), t.not(exact)]),
            ],
        ),
    );
    // The integer bit adds one to the exponent field, as does a carry out of
    // the fraction.
    let power_field = t.extract(t.apply("bvsub", &[power, least]), exponent - 1, 0);
    let power_field = t.concat(&[t.zeros(1), power_field, t.zeros(fraction)]);
    let magnitude = parts.bind(
        "magnitude",
        t.apply(
            "bvadd",
            &[
                t.choose(small, t.zeros(width), power_field),
                t.zero_extend(t.extract(placed, 127, last), exponent),
                t.choose(up, t.number(1, width), t.zeros(width)),
            ],
        ),
    );
    let infinity = t.number(u128::from(special) << fraction, width);
    let past = t.number((lowest - 1 + special).into(), 15);
    let over = t.test(
        "or",
        &[
            t.test("bvuge", &[power, past]),
            t.test("bvuge", &[magnitude, infinity]),
        ],
    );
    let value = t.apply(
        "bvor",
        &[
            t.concat(&[sign, t.zeros(width - 1)]),
            t.choose(over, infinity, magnitude),
        ],
    );
    // No value has a clear integer bit under an exponent: it gives the default
    // NaN.
    let unnormal = t.test("and", &[t.equal(integer, t.zeros(1)), t.not(zero)]);
    let default_nan = t.concat(&[t.ones(exponent + 2), t.zeros(fraction - 1)]);
    let infinite = t.equal(rest, t.zeros(63));
    let nan = t.test("and", &[t.equal(field, t.ones(15)), t.not(infinite)]);
    let quieted = t.concat(&[
        sign,
        t.ones(exponent + 1),
        t.extract(rest, 61, 63 - fraction),
    ]);
    parts.word(t.choose(unnormal, default_nan, t.choose(nan, quieted, value)))
}

/// How much larger an exponent field is in the extended format.
fn rebias(precision: Precision) -> u32 {
    match precision {
        Precision::Single => 16383 - 127,
        Precision::Double => 16383 - 1023,
    }
}

/// Names for the parts of a term, each of which may read those before it.
struct Parts<'a> {
    terms: &'a Terms,
    bound: Vec<(Term, Term)>,
}

impl<'a> Parts<'a> {
    fn new(terms: &'a Terms) -> Self {
        Self {
            terms,
            bound: Vec::new(),
        }
    }

    fn bind(&mut self, name: &str, term: Term) -> Term {
        let name = self.terms.symbol(name, self.terms.sort(term));
        self.bound.push((name, term));
        name
    }

    /// `value` under the names, extended to a word.
    fn word(self, value: Term) -> Term {
        let t = self.terms;
        let value = match t.width(value) {
            64 => value,
            bits => t.zero_extend(value, 64 - bits),
        };
        self.bound
            .into_iter()
            .rev()
            .fold(value, |inner, binding| t.bound(&[binding], inner))
    }
}

pub(super) fn operation(t: &Terms, op: Operation, args: &[Term]) -> Option<Term> {
    let (op, toward) = match op {
        Operation::Rounded {
            operation,
            rounding: toward,
        } => (operation.nearest(), rounding(toward)),
        other => (other, "RNE"),
    };
    if let Some(converted) = half(t, op, toward, args[0]).or_else(|| extended(t, op, args)) {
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
    let format_of = format(precision);
    let width = u32::from(precision.bits());
    let raw = args[0];
    let a = float(t, raw, precision);
    let b = || float(t, args[1], precision);
    let is = |test: &'static str, value: Term| t.test(test, &[value]);
    let truth = |test: Term| t.choose(test, t.constant(1), t.constant(0));
    let two = |operator: &'static str| t.rounded(operator, toward, &[a, b()]);
    let result = match op {
        Operation::FloatNegate(_) | Operation::FloatNegateNumber(_) => {
            let value = t.low(raw, width);
            let negated = t.apply("bvxor", &[value, t.constant(1u64 << (width - 1))]);
            return Some(match op {
                Operation::FloatNegate(_) => negated,
                _ => t.choose(is("fp.isNaN", a), value, negated),
            });
        }
        Operation::FloatAbs(_) => {
            return Some(t.apply("bvand", &[raw, t.constant(mask(width - 1))]));
        }
        Operation::FloatEqual(_) => return Some(truth(t.test("fp.eq", &[a, b()]))),
        Operation::FloatLess(_) => return Some(truth(t.test("fp.lt", &[a, b()]))),
        Operation::FloatLessEqual(_) => return Some(truth(t.test("fp.leq", &[a, b()]))),
        Operation::FloatExtreme {
            larger, numbers, ..
        } => {
            let b = b();
            let (first, second) = (t.low(raw, width), t.low(args[1], width));
            let nan = bits(t, t.rounded("fp.add", "RNE", &[a, b]), precision);
            let nans = [a, b].map(|value| is("fp.isNaN", value));
            let unordered = if numbers {
                let quiet = format_of.significand - 2;
                let lost = |nan: Term, raw: Term, other: Term| {
                    let quieted = t.test("and", &[nan, t.set(raw, quiet)]);
                    t.test("and", &[quieted, t.not(other)])
                };
                t.choose(
                    lost(nans[0], first, nans[1]),
                    second,
                    t.choose(lost(nans[1], second, nans[0]), first, nan),
                )
            } else {
                nan
            };
            let zeros = if larger { "bvand" } else { "bvor" };
            let chosen = if larger { "fp.gt" } else { "fp.lt" };
            let ordered = t.choose(
                t.test("fp.eq", &[a, b]),
                t.apply(zeros, &[first, second]),
                t.choose(t.test(chosen, &[a, b]), first, second),
            );
            return Some(t.choose(t.test("or", &nans), unordered, ordered));
        }
        Operation::FloatUnordered(_) => {
            return Some(truth(
                t.test("or", &[a, b()].map(|value| is("fp.isNaN", value))),
            ));
        }
        Operation::FloatChoice {
            larger,
            absolute,
            sign,
            ..
        } => {
            return Some(chosen(
                t,
                precision,
                (larger, absolute, sign),
                [(a, raw), (b(), args[1])],
            ));
        }
        Operation::FloatExponent(_) => {
            let (field, _, moved) = normal(t, a, precision);
            let bias = t.constant((1u64 << (format_of.exponent - 1)) - 1);
            let bias = t.apply("bvadd", &[bias, moved]);
            let power = t.apply("bvsub", &[field, bias]);
            let number = t.converted("to_fp", "RNE", power, format_of);
            let infinite = is("fp.isInfinite", a);
            let number = t.choose(infinite, t.special("+oo", format_of), number);
            let number = t.choose(is("fp.isZero", a), t.special("-oo", format_of), number);
            t.choose(is("fp.isNaN", a), a, number)
        }
        Operation::FloatSignificand {
            interval,
            positive,
            refused,
            ..
        } => {
            return Some(scaled_significand(
                t,
                (a, t.low(raw, width)),
                precision,
                (interval, positive, refused),
            ));
        }
        Operation::FloatFixup(_) => return Some(fixed(t, precision, args)),
        Operation::FloatAdd(_) => two("fp.add"),
        Operation::FloatSub(_) => two("fp.sub"),
        Operation::FloatMul(_) => two("fp.mul"),
        Operation::FloatDiv(_) => two("fp.div"),
        Operation::FloatSqrt(_) => t.rounded("fp.sqrt", toward, &[a]),
        Operation::FloatMulAdd(_) => {
            t.rounded("fp.fma", toward, &[a, b(), float(t, args[2], precision)])
        }
        Operation::FloatScale(_) => {
            let b = b();
            let fraction = format_of.significand - 1;
            // The product is exact with the exponents of the sort it is made in.
            let wide = Format {
                exponent: 15,
                ..format_of
            };
            let least = decimal(t, "(- 5000.0)", format_of);
            let most = decimal(t, "5000.0", format_of);
            let held = t.choose(t.test("fp.gt", &[b, most]), most, b);
            let held = t.choose(t.test("fp.lt", &[b, least]), least, held);
            let power = t.integer("fp.to_sbv", "RTN", held, 15);
            let factor = t.composed(
                t.zeros(1),
                t.apply("bvadd", &[power, t.number(16383, 15)]),
                t.zeros(fraction),
            );
            let value = t.converted("to_fp", "RNE", a, wide);
            let scaled = t.rounded("fp.mul", "RNE", &[value, factor]);
            let scaled = t.converted("to_fp", toward, scaled, format_of);
            let factor = t.choose(is("fp.isPositive", b), b, t.special("+zero", format_of));
            let nan = is("fp.isNaN", a);
            let by_infinity = t.choose(
                t.test("and", &[nan, t.set(raw, fraction - 1)]),
                factor,
                t.rounded("fp.mul", "RNE", &[a, factor]),
            );
            let by_number = t.choose(
                t.test("or", &[nan, is("fp.isNaN", b)]),
                t.rounded("fp.add", "RNE", &[a, b]),
                scaled,
            );
            t.choose(is("fp.isInfinite", b), by_infinity, by_number)
        }
        Operation::ReciprocalStep { square_root, .. } => {
            let b = b();
            let number = |value: &str| decimal(t, value, format_of);
            let step = |a: Term, from: &str| {
                let negated = t.apply("fp.neg", &[a]);
                t.rounded("fp.fma", "RNE", &[negated, b, number(from)])
            };
            let halved = |value: Term| t.rounded("fp.div", "RNE", &[value, number("2.0")]);
            let (none, step) = if square_root {
                // Half of the difference is in range where the difference is not.
                let twice = step(a, "3.0");
                let step = t.choose(
                    is("fp.isInfinite", twice),
                    step(halved(a), "1.5"),
                    halved(twice),
                );
                (number("1.5"), step)
            } else {
                (number("2.0"), step(a, "2.0"))
            };
            let product = |infinite: Term, zero: Term| {
                t.test(
                    "and",
                    &[is("fp.isInfinite", infinite), is("fp.isZero", zero)],
                )
            };
            let swapped = t.test("and", &[is("fp.isZero", a), is("fp.isInfinite", b)]);
            t.choose(t.test("or", &[product(a, b), swapped]), none, step)
        }
        Operation::FloatRound(_, mode) => t.rounded("fp.roundToIntegral", rounding(mode), &[a]),
        Operation::FloatConvert { to, .. } => {
            return Some(bits(t, t.converted("to_fp", toward, a, format(to)), to));
        }
        Operation::IntToFloat {
            signed,
            bits: width,
            to,
        } => {
            let operator = if signed { "to_fp" } else { "to_fp_unsigned" };
            let value = t.extract(raw, u32::from(width) - 1, 0);
            t.converted(operator, toward, value, format(to))
        }
        Operation::FloatToInt {
            signed,
            bits: width,
            invalid,
            rounding: mode,
            ..
        } => {
            let width = u32::from(width);
            let rounded = t.rounded("fp.roundToIntegral", rounding(mode), &[a]);
            let boundary = 1u128 << (width - u32::from(signed));
            let upper = decimal(t, &format!("{boundary}.0"), format_of);
            let lower = if signed {
                t.apply("fp.neg", &[upper])
            } else {
                decimal(t, "0.0", format_of)
            };
            let limit = |limit: Limit| t.constant(limit.value(signed, width));
            let operator = if signed { "fp.to_sbv" } else { "fp.to_ubv" };
            let converted = t.integer(operator, "RTZ", rounded, width);
            let converted = if width < 64 {
                t.zero_extend(converted, 64 - width)
            } else {
                converted
            };
            let above = t.test("fp.geq", &[rounded, upper]);
            let converted = t.choose(above, limit(invalid.above), converted);
            let below = t.test("fp.lt", &[rounded, lower]);
            let converted = t.choose(below, limit(invalid.below), converted);
            return Some(t.choose(is("fp.isNaN", a), limit(invalid.nan), converted));
        }
        _ => unreachable!("precision was selected for a modeled operation"),
    };
    Some(bits(t, result, precision))
}
