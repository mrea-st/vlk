use super::{Value, binary, constant, field, low, signed};
use vlk_ir::ir::{Estimated, Operation};

/// The low or the high half of the product of two values below `2^bits` whose partial
/// products are added without a carry.
pub(super) fn carryless(a: &str, b: &str, bits: u32, high: bool) -> String {
    let product = (0..bits).fold(constant(0), |product, index| {
        let partial = if high {
            binary("bvlshr", "x", &constant(u64::from(bits - index)))
        } else {
            binary("bvshl", "x", &constant(u64::from(index)))
        };
        let added = format!(
            "(ite (= ((_ extract {index} {index}) y) #b1) {partial} {})",
            constant(0)
        );
        binary("bvxor", &product, &added)
    });
    format!("(let ((x {a}) (y {b})) {product})")
}

pub(super) fn zero_count(a: &str, bits: u32, leading: bool) -> String {
    let mut result = constant(u64::from(bits));
    for bit in 0..bits {
        let index = if leading { bit } else { bits - 1 - bit };
        let count = bits - 1 - bit;
        result = format!(
            "(ite (= ((_ extract {index} {index}) {a}) #b1) {} {result})",
            constant(u64::from(count))
        );
    }
    result
}

/// The 8-bit estimate the 9-bit `index` term chooses, as a decision on its
/// bits from the top. The index is bound to a name, since the decision reads
/// it at each of its hundreds of branches.
fn estimate_table(index: &str, square_root: bool) -> String {
    fn decide(square_root: bool, bit: i32, chosen: u32) -> String {
        if bit < 0 {
            let lowest = if square_root { 128 } else { 256 };
            let value = if chosen < lowest {
                0
            } else {
                vlk_ir::ir::semantics::estimate(chosen, square_root)
            };
            return constant(u64::from(value));
        }
        let one = decide(square_root, bit - 1, chosen | 1 << bit);
        let zero = decide(square_root, bit - 1, chosen);
        if one == zero {
            return one;
        }
        format!("(ite (= ((_ extract {bit} {bit}) index) #b1) {one} {zero})")
    }
    format!("(let ((index {index})) {})", decide(square_root, 8, 0))
}

fn shift(value: String, by: u64) -> String {
    format!("(bvshl {value} {})", constant(by))
}

fn integer_estimate(a: &str, square_root: bool) -> String {
    let top = field(a, 23, 9);
    format!(
        "(ite (bvult {top} {}) {} {})",
        constant(if square_root { 128 } else { 256 }),
        constant(0xffff_ffff),
        shift(estimate_table(&top, square_root), 23)
    )
}

fn float_estimate(a: &str, square_root: bool, of: Estimated) -> String {
    let flushed = of == Estimated::Single { flushed: true };
    // The bits of the fraction and of the exponent.
    let (fraction, exponent) = if of == Estimated::Double {
        (52, 11)
    } else {
        (23, 8)
    };
    let one = 1u64 << fraction;
    let exponents = (1u64 << exponent) - 1;
    let bias = exponents >> 1;
    let number = |value: u64| constant(value);
    let estimate = |index: String| {
        shift(
            format!(
                "(bvand {} {})",
                estimate_table(&index, square_root),
                number(255)
            ),
            u64::from(fraction - 8),
        )
    };
    // The fraction's top eight bits after a one, or its top seven after 01.
    let top = |from: u32| {
        format!(
            "(bvor {} (bvlshr fraction {}))",
            number(one >> from),
            number(from.into())
        )
    };
    let finite = if square_root {
        let scaled = format!(
            "(ite (= ((_ extract 0 0) exponent) #b1) {} {})",
            top(fraction - 7),
            top(fraction - 8)
        );
        let power = format!(
            "(bvudiv (bvsub {} exponent) {})",
            number(3 * bias - 1),
            number(2)
        );
        format!(
            "(bvor {} {})",
            shift(power, fraction.into()),
            estimate(scaled)
        )
    } else {
        let normal = format!(
            "(bvor sign {} fraction)",
            shift(
                format!("(bvsub {} exponent)", number(2 * bias - 1)),
                fraction.into()
            )
        );
        let least = |exponent: u64, by: u64, otherwise: String| {
            let result = if flushed {
                "sign".to_owned()
            } else {
                format!(
                    "(bvor sign (bvlshr (bvor fraction {}) {}))",
                    number(one),
                    number(by)
                )
            };
            format!(
                "(ite (= exponent {}) {result} {otherwise})",
                number(exponent)
            )
        };
        let result = least(2 * bias - 1, 1, least(2 * bias, 2, normal));
        format!(
            "(let ((fraction {})) {result})",
            estimate(top(fraction - 8))
        )
    };
    // A subnormal has the exponent and the fraction it would have with its first one before
    // the point.
    let finite = if flushed {
        finite
    } else {
        let first = (0..fraction).fold(number(0), |found, bit| {
            format!(
                "(ite (= ((_ extract {bit} {bit}) fraction) #b1) {} {found})",
                number(u64::from(fraction - bit))
            )
        });
        format!(
            "(let ((first (ite (= exponent {}) {first} {}))) (let ((exponent (ite (= exponent {}) (bvsub {} first) exponent)) (fraction (bvand (bvshl fraction first) {}))) {finite}))",
            number(0),
            number(0),
            number(0),
            number(1),
            number(one - 1)
        )
    };
    let infinity = format!("(bvor sign {})", number(exponents << fraction));
    let default_nan = number(exponents << fraction | one >> 1);
    let nan = if flushed {
        default_nan.clone()
    } else {
        format!("(bvor sign {default_nan} fraction)")
    };
    let least = match (flushed, square_root) {
        (true, _) => number(one),
        (false, true) => number(1),
        (false, false) => number(one >> 2),
    };
    let zero = format!("(and (= exponent {}) (bvult fraction {least}))", number(0));
    let special = format!(
        "(ite (= fraction {}) {} {nan})",
        number(0),
        if square_root {
            format!("(ite (= sign {}) {} {default_nan})", number(0), number(0))
        } else {
            "sign".to_owned()
        }
    );
    let finite = if square_root {
        format!("(ite (= sign {}) {finite} {default_nan})", number(0))
    } else {
        finite
    };
    format!(
        "(let ((sign (bvand {a} {})) (exponent {}) (fraction {})) (ite (= exponent {}) {special} (ite {zero} {infinity} {finite})))",
        number(1 << (fraction + exponent)),
        field(a, fraction, exponent),
        field(a, 0, fraction),
        number(exponents)
    )
}

pub(super) fn operation(op: Operation, args: &[Value]) -> Option<String> {
    let a = &args[0].term;
    let mut result = constant(0);
    match op {
        Operation::CountLeadingZeros(bits) | Operation::CountTrailingZeros(bits) => {
            return Some(zero_count(
                a,
                u32::from(bits),
                matches!(op, Operation::CountLeadingZeros(_)),
            ));
        }
        Operation::ReverseBits(bits) => {
            let bits = u32::from(bits);
            for index in 0..bits {
                result = binary(
                    "bvor",
                    &result,
                    &binary(
                        "bvshl",
                        &field(a, index, 1),
                        &constant(u64::from(bits - 1 - index)),
                    ),
                );
            }
        }
        Operation::SignBits(bits) => {
            let bits = u32::from(bits);
            for index in 0..64 / bits {
                result = binary(
                    "bvor",
                    &result,
                    &binary(
                        "bvshl",
                        &field(a, (index + 1) * bits - 1, 1),
                        &constant(u64::from(index)),
                    ),
                );
            }
        }
        Operation::InterleaveLow(bits) | Operation::InterleaveHigh(bits) => {
            let bits = u32::from(bits);
            let start = if matches!(op, Operation::InterleaveHigh(_)) {
                32
            } else {
                0
            };
            for index in 0..32 / bits {
                for (half, value) in args.iter().enumerate() {
                    let lane = field(&value.term, start + index * bits, bits);
                    result = binary(
                        "bvor",
                        &result,
                        &binary(
                            "bvshl",
                            &lane,
                            &constant(u64::from(2 * index * bits) + half as u64 * u64::from(bits)),
                        ),
                    );
                }
            }
        }
        Operation::Widen {
            bits,
            signed: is_signed,
            high,
        } => {
            let bits = u32::from(bits);
            let start = if high { 32 } else { 0 };
            for index in 0..32 / bits {
                let lane = field(a, start + index * bits, bits);
                let wide = if is_signed {
                    low(&signed(&lane, bits), 2 * bits)
                } else {
                    lane
                };
                result = binary(
                    "bvor",
                    &result,
                    &binary("bvshl", &wide, &constant(u64::from(index * 2 * bits))),
                );
            }
        }
        Operation::Narrow(from) => {
            let from = u32::from(from);
            for index in 0..128 / from {
                let source = if index < 64 / from { a } else { &args[1].term };
                let lane = field(source, (index % (64 / from)) * from, from / 2);
                result = binary(
                    "bvor",
                    &result,
                    &binary("bvshl", &lane, &constant(u64::from(index * from / 2))),
                );
            }
        }
        Operation::Pack { from, unsigned } => {
            let from = u32::from(from);
            let narrow = from / 2;
            let minimum = if unsigned {
                0
            } else {
                -(1i64 << (narrow - 1)) as u64
            };
            let maximum = if unsigned {
                vlk_ir::ir::semantics::mask(narrow)
            } else {
                (1u64 << (narrow - 1)) - 1
            };
            for index in 0..128 / from {
                let source = if index < 64 / from { a } else { &args[1].term };
                let lane = signed(&field(source, (index % (64 / from)) * from, from), from);
                let held = format!(
                    "(ite (bvslt {lane} {}) {} (ite (bvsgt {lane} {}) {} {lane}))",
                    constant(minimum),
                    constant(minimum),
                    constant(maximum),
                    constant(maximum)
                );
                result = binary(
                    "bvor",
                    &result,
                    &binary(
                        "bvshl",
                        &low(&held, narrow),
                        &constant(u64::from(index * narrow)),
                    ),
                );
            }
        }
        Operation::Permute { bits, tables } => {
            let bits = u32::from(bits);
            let width = 64 * u32::from(tables);
            let count = width / bits;
            // The table as one value, lowest half in the lowest bits, shifted
            // down to each chosen lane.
            let table = args[1..]
                .iter()
                .rev()
                .map(|value| value.term.clone())
                .reduce(|high, low| format!("(concat {high} {low})"))
                .unwrap_or_else(|| constant(0));
            let index_bits = count.trailing_zeros();
            for lane in 0..64 / bits {
                let chosen = format!(
                    "((_ zero_extend {}) ((_ extract {} {}) {a}))",
                    width - index_bits,
                    lane * bits + index_bits - 1,
                    lane * bits
                );
                let offset = format!("(bvmul {chosen} (_ bv{bits} {width}))");
                let value = format!(
                    "((_ zero_extend {}) ((_ extract {} 0) (bvlshr {table} {offset})))",
                    64 - bits,
                    bits - 1
                );
                result = binary(
                    "bvor",
                    &result,
                    &binary("bvshl", &value, &constant(u64::from(lane * bits))),
                );
            }
        }
        Operation::Lookup { tables } => {
            let width = 64 * u32::from(tables);
            let table = args[2..]
                .iter()
                .rev()
                .map(|value| value.term.clone())
                .reduce(|high, low| format!("(concat {high} {low})"))
                .unwrap_or_else(|| constant(0));
            for lane in 0..8u32 {
                let byte =
                    |value: &str| format!("((_ extract {} {}) {value})", 8 * lane + 7, 8 * lane);
                let (index, outside) = (byte(a), byte(&args[1].term));
                let offset = format!(
                    "(bvmul ((_ zero_extend {}) {index}) (_ bv8 {width}))",
                    width - 8
                );
                let value = format!(
                    "((_ zero_extend 56) (ite (bvult {index} (_ bv{} 8)) ((_ extract 7 0) (bvlshr {table} {offset})) {outside}))",
                    8 * tables
                );
                result = binary(
                    "bvor",
                    &result,
                    &binary("bvshl", &value, &constant(u64::from(8 * lane))),
                );
            }
        }
        Operation::Gf2Affine(transform_constant) => {
            let matrix = &args[1].term;
            let mut bits = Vec::new();
            for byte in (0..8).rev() {
                for bit in (0..8).rev() {
                    let terms = (0..8)
                        .map(|k| {
                            format!(
                                "(bvand ((_ extract {0} {0}) {matrix}) ((_ extract {1} {1}) {a}))",
                                8 * (7 - bit) + k,
                                8 * byte + k
                            )
                        })
                        .reduce(|x, y| format!("(bvxor {x} {y})"))
                        .unwrap_or_default();
                    let flip = (transform_constant >> bit) & 1;
                    bits.push(format!("(bvxor {terms} #b{flip})"));
                }
            }
            return Some(format!("(concat {})", bits.join(" ")));
        }
        Operation::Compress {
            bits,
            parts,
            position,
        }
        | Operation::Expand {
            bits,
            parts,
            position,
        } => {
            let bits = u32::from(bits);
            let per_part = 64 / bits;
            let lanes = u32::from(parts) * per_part;
            let rest = &args[1 + usize::from(parts)].term;
            // `below{lane}` is the number of selected lanes below it.
            let moves = |selected: u32, count: u32| {
                format!(
                    "(and (= ((_ extract {selected} {selected}) {a}) #b1) (= below{selected} {}))",
                    constant(u64::from(count))
                )
            };
            for lane in 0..per_part {
                let to = u32::from(position) * per_part + lane;
                let mut value = field(rest, lane * bits, bits);
                for from in 0..lanes {
                    // A lane has at most as many below it as its number.
                    let moved = match op {
                        Operation::Compress { .. } if to <= from => moves(from, to),
                        Operation::Expand { .. } if from <= to => moves(to, from),
                        _ => continue,
                    };
                    let source = &args[1 + (from / per_part) as usize].term;
                    let source = field(source, from % per_part * bits, bits);
                    value = format!("(ite {moved} {source} {value})");
                }
                result = binary(
                    "bvor",
                    &result,
                    &binary("bvshl", &value, &constant(u64::from(lane * bits))),
                );
            }
            for lane in (1..lanes).rev() {
                let below = lane - 1;
                let count = format!("(bvadd below{below} {})", field(a, below, 1));
                result = format!("(let ((below{lane} {count})) {result})");
            }
            return Some(format!("(let ((below0 {})) {result})", constant(0)));
        }
        Operation::SumAbsoluteDifferences => {
            let b = &args[1].term;
            for index in 0..8 {
                let (x, y) = (field(a, 8 * index, 8), field(b, 8 * index, 8));
                result = format!(
                    "(bvadd {result} (ite (bvuge {x} {y}) (bvsub {x} {y}) (bvsub {y} {x})))"
                );
            }
        }
        Operation::LaneMask(bits) => {
            let bits = u32::from(bits);
            for lane in 0..64 / bits {
                let ones = vlk_ir::ir::semantics::mask(bits) << (lane * bits);
                result = format!(
                    "(bvor {result} (ite (= ((_ extract {lane} {lane}) {a}) #b1) {} {}))",
                    constant(ones),
                    constant(0)
                );
            }
        }
        Operation::ReciprocalEstimate {
            square_root,
            of: Estimated::Fraction,
        } => return Some(integer_estimate(a, square_root)),
        Operation::ReciprocalEstimate { square_root, of } => {
            return Some(float_estimate(a, square_root, of));
        }
        Operation::SumLanes(bits) => {
            let bits = u32::from(bits);
            for value in args {
                for index in 0..64 / bits {
                    result = binary("bvadd", &result, &field(&value.term, index * bits, bits));
                }
            }
            result = low(&result, bits);
        }
        _ => return None,
    }
    Some(result)
}
