use super::{called, definition};
use crate::render::helpers::Helpers;
use crate::render::unit::Definition;
use vlk_ir::ir::{ChosenSign, Estimated, LaneOp, Operation, SignificandInterval, semantics};

#[test]
fn a_checksum_step_is_defined_where_it_is_called() {
    let op = Operation::Crc32 {
        castagnoli: true,
        bits: 32,
    };
    let helpers = Helpers::default();
    let name = called(op, &helpers);
    let dropped = called(Operation::GatherBits, &helpers);
    let definitions: super::super::unit::Definitions = helpers
        .definitions(&[name.as_str()].into_iter().collect())
        .into_iter()
        .collect();
    let definitions = definitions.texts();
    assert!(
        definitions.contains(&format!("static inline uint32_t {name}(")),
        "{definitions}"
    );
    assert!(!definitions.contains(&dropped), "{definitions}");
}

#[test]
fn lane_helpers_need_no_128_bit_integers_below_64_bit_lanes() {
    use LaneOp::*;
    for lane in [
        Sub,
        Mul,
        Equal,
        GreaterSigned,
        GreaterUnsigned,
        GreaterEqualSigned,
        GreaterEqualUnsigned,
        MinSigned,
        MinUnsigned,
        MaxSigned,
        MaxUnsigned,
        ShiftLeft,
        ShiftRight,
        ShiftRightSigned,
        ShiftVariableUnsigned,
        ShiftVariableSigned,
        AddSaturatingSigned,
        AddSaturatingUnsigned,
        SubSaturatingSigned,
        SubSaturatingUnsigned,
        Average,
        MulHighSigned,
        MulHighUnsigned,
        MulCarryless,
        MulHighCarryless,
        PopCount,
        CountLeadingZeros,
    ] {
        for bits in [8, 16, 32] {
            let definition = definition(Operation::Lanes(lane, bits)).expect("a lane helper");
            assert!(!definition.contains("__int128"), "{definition}");
        }
    }
}

/// The functions compute, compiled, what the operations do.
#[test]
fn lane_moves_compute_what_their_operations_do() {
    let mut operations = vec![Operation::GatherBits, Operation::ScatterBits];
    for bits in [8, 16, 32, 64] {
        operations.push(Operation::LaneMask(bits));
        operations.extend(
            [LaneOp::MulCarryless, LaneOp::MulHighCarryless]
                .map(|half| Operation::Lanes(half, bits)),
        );
        for parts in [2, 4, 8] {
            for position in 0..parts {
                operations.push(Operation::Compress {
                    bits,
                    parts,
                    position,
                });
                operations.push(Operation::Expand {
                    bits,
                    parts,
                    position,
                });
            }
        }
    }
    let mut state = 1u64;
    let mut next = || {
        state = state
            .wrapping_mul(0x5851_f42d_4c95_7f2d)
            .wrapping_add(0x14057b7ef767814f);
        state ^ state >> 29
    };
    let helpers = Helpers::default();
    let mut checks = String::new();
    for op in operations {
        let name = called(op, &helpers);
        for selected in [0, u64::MAX, next(), next() & next(), next() | next()] {
            let mut args = vec![selected];
            args.resize_with(op.arity().expect("a fixed count"), &mut next);
            let expected = semantics::apply(op, &args);
            let args: Vec<String> = args.iter().map(|arg| format!("{arg:#x}u")).collect();
            checks.push_str(&format!(
                "    if ({name}({}) != {expected:#x}u) return puts(\"{name}\"), 1;\n",
                args.join(", ")
            ));
        }
    }
    run(
        "lane-moves",
        &helpers,
        &["stdint.h", "stdio.h"],
        "",
        &checks,
    );
}

/// The functions that set the mode compute what the interpreter does without one.
#[test]
fn rounded_operations_compute_what_the_interpreter_does() {
    use vlk_ir::ir::Rounding;
    use vlk_types::types::Precision::{Double, Single};
    let helpers = Helpers::default();
    let mut checks = String::new();
    let values = [1.0, 3.0, -0.7, 1e-17, f64::MAX, f64::MIN_POSITIVE];
    let mut operations = vec![Operation::FloatConvert {
        from: Double,
        to: Single,
    }];
    for p in [Single, Double] {
        operations.extend([
            Operation::FloatAdd(p),
            Operation::FloatSub(p),
            Operation::FloatMul(p),
            Operation::FloatDiv(p),
            Operation::FloatSqrt(p),
            Operation::FloatMulAdd(p),
        ]);
        operations.extend([false, true].map(|signed| Operation::IntToFloat {
            signed,
            bits: 64,
            to: p,
        }));
    }
    for op in operations {
        for rounding in [Rounding::TowardZero, Rounding::Down, Rounding::Up] {
            let op = op.rounded(rounding);
            for case in 0..values.len() * values.len() {
                let numbers = [case % values.len(), case / values.len(), case % 4];
                let numbers = numbers.map(|index| values[index]);
                let count = op.arity().expect("a fixed count");
                let args: Vec<u64> = match op.argument_precision() {
                    None => vec![u64::MAX >> case ^ (case as u64) << 40],
                    Some(Double) => numbers[..count].iter().map(|x| x.to_bits()).collect(),
                    Some(Single) => numbers[..count]
                        .iter()
                        .map(|x| u64::from((*x as f32).to_bits()))
                        .collect(),
                };
                checks.push_str(&float_check(op, &args, &helpers));
            }
        }
    }
    run_floats("rounded-operations", &helpers, &checks);
}

#[test]
fn reciprocal_steps_compute_what_the_interpreter_does() {
    use vlk_types::types::Precision::{Double, Single};
    let helpers = Helpers::default();
    let mut checks = String::new();
    let values = [0.0, -0.0, f64::INFINITY, f64::NAN, -1.5, 0.999_999_9];
    for precision in [Single, Double] {
        let values = values.map(|value| match precision {
            Single => u64::from((value as f32).to_bits()),
            Double => value.to_bits(),
        });
        let largest = match precision {
            Single => u64::from(f32::MAX.to_bits()),
            Double => f64::MAX.to_bits(),
        };
        for square_root in [false, true] {
            let op = Operation::ReciprocalStep {
                precision,
                square_root,
            };
            for a in values.into_iter().chain([largest]) {
                for b in values.into_iter().chain([largest]) {
                    checks.push_str(&float_check(op, &[a, b], &helpers));
                }
            }
        }
    }
    run_floats("reciprocal-steps", &helpers, &checks);
}

#[test]
fn choices_by_class_compute_what_the_interpreter_does() {
    use vlk_types::types::Precision::{Double, Single};
    let helpers = Helpers::default();
    let mut checks = String::new();
    let single = |value: f32| u64::from(value.to_bits());
    let singles = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        1.75,
        -3.0,
        6.5,
        1e-40,
        f32::MAX,
        f32::INFINITY,
        f32::NEG_INFINITY,
    ]
    .map(single);
    let doubles = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        1.75,
        -3.0,
        6.5,
        1e-310,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ]
    .map(f64::to_bits);
    for (precision, values, nans) in [
        (Single, singles, [0x7fc0_0001, 0xffa0_0001]),
        (
            Double,
            doubles,
            [0x7ff8_0000_0000_0001, 0xfff4_0000_0000_0001],
        ),
    ] {
        let values: Vec<u64> = values.into_iter().chain(nans).collect();
        for sign in [
            ChosenSign::First,
            ChosenSign::Chosen,
            ChosenSign::Positive,
            ChosenSign::Negative,
        ] {
            for (larger, absolute) in [(false, false), (false, true), (true, false), (true, true)] {
                let op = Operation::FloatChoice {
                    precision,
                    larger,
                    absolute,
                    sign,
                };
                for &a in &values {
                    for &b in &values {
                        checks.push_str(&float_check(op, &[a, b], &helpers));
                    }
                }
            }
        }
        for interval in [
            SignificandInterval::OneToTwo,
            SignificandInterval::HalfToTwo,
            SignificandInterval::HalfToOne,
            SignificandInterval::ThreeQuartersToThreeHalves,
        ] {
            for (positive, refused) in [(false, false), (false, true), (true, false), (true, true)]
            {
                let op = Operation::FloatSignificand {
                    precision,
                    interval,
                    positive,
                    refused,
                };
                for &value in &values {
                    checks.push_str(&float_check(op, &[value], &helpers));
                }
            }
        }
        let op = Operation::FloatFixup(precision);
        let name = called(op, &helpers);
        for value in values {
            for response in 0..16 {
                let table = response * 0x1111_1111;
                let expected = semantics::apply(op, &[7, value, table]);
                checks.push_str(&format!(
                    "    if ({name}(7, {value:#x}u, {table:#x}u) != {expected:#x}u) return puts(\"{name} {value:#x} {response}\"), 1;\n"
                ));
            }
            // Which place of the table the class selects.
            let expected = semantics::apply(op, &[7, value, 0xfedc_ba98]);
            checks.push_str(&format!(
                "    if ({name}(7, {value:#x}u, 0xfedcba98u) != {expected:#x}u) return puts(\"{name} {value:#x}\"), 1;\n"
            ));
        }
    }
    run_floats("choices-by-class", &helpers, &checks);
}

#[test]
fn estimates_compute_what_the_interpreter_does() {
    const SINGLES: [u64; 15] = [
        0,
        1,
        0x1f_ffff,
        0x20_0000,
        0x40_0000,
        0x7f_ffff,
        0x80_0000,
        0x3f80_0000,
        0x4049_0fdb,
        0x7e7f_ffff,
        0x7e80_0000,
        0x7f12_3456,
        0x7f80_0000,
        0x7f80_0001,
        0x7fc0_0001,
    ];
    const DOUBLES: [u64; 15] = [
        0,
        1,
        0x0003_ffff_ffff_ffff,
        0x0004_0000_0000_0000,
        0x0008_0000_0000_0000,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        0x3ff0_0000_0000_0000,
        0x4009_21fb_5444_2d18,
        0x7fcf_ffff_ffff_ffff,
        0x7fd0_0000_0000_0000,
        0x7fe1_2345_6789_abcd,
        0x7ff0_0000_0000_0000,
        0x7ff0_0000_0000_0001,
        0x7ff8_0000_0000_0001,
    ];
    let helpers = Helpers::default();
    let mut checks = String::new();
    for square_root in [false, true] {
        for of in [
            Estimated::Fraction,
            Estimated::Single { flushed: true },
            Estimated::Single { flushed: false },
            Estimated::Double,
        ] {
            let op = Operation::ReciprocalEstimate { square_root, of };
            let name = called(op, &helpers);
            let (values, negative) = if of == Estimated::Double {
                (DOUBLES, 1 << 63)
            } else {
                (SINGLES, 1 << 31)
            };
            for sign in [0, negative] {
                for value in values {
                    let value: u64 = sign | value;
                    let expected = semantics::apply(op, &[value]);
                    checks.push_str(&format!(
                        "    if ({name}({value:#x}u) != {expected:#x}u) return puts(\"{name} {value:#x}\"), 1;\n"
                    ));
                }
            }
        }
    }
    run("estimates", &helpers, &["stdint.h", "stdio.h"], "", &checks);
}

#[test]
fn conversions_to_halves_compute_what_the_interpreter_does() {
    use vlk_ir::ir::Rounding;
    use vlk_types::types::Precision::{Double, Single};
    let helpers = Helpers::default();
    let mut checks = String::new();
    // Zero, the least float, halfway to the least half and to the least normal one, halves
    // and what lies between them, the largest half and past it, and no numbers.
    let values = [
        0.0,
        f64::MIN_POSITIVE,
        2f64.powi(-25),
        2f64.powi(-14) * (1.0 - 2f64.powi(-11)),
        1.0,
        1.0 + 2f64.powi(-11),
        1.0 + 3.0 * 2f64.powi(-11),
        0.1,
        65504.0,
        65519.0,
        65520.0,
        f64::MAX,
        f64::INFINITY,
        f64::NAN,
    ];
    for precision in [Single, Double] {
        for rounding in [
            Rounding::NearestEven,
            Rounding::NearestAway,
            Rounding::TowardZero,
            Rounding::Down,
            Rounding::Up,
        ] {
            let op = Operation::FloatToHalf(precision).rounded(rounding);
            let name = called(op, &helpers);
            for value in values.into_iter().flat_map(|value| [value, -value]) {
                let bits = match precision {
                    Single => u64::from((value as f32).to_bits()),
                    Double => value.to_bits(),
                };
                let expected = semantics::apply(op, &[bits]);
                checks.push_str(&format!(
                    "    if ({name}({bits:#x}u) != {expected:#x}u) return puts(\"{name}({bits:#x})\"), 1;\n"
                ));
            }
        }
    }
    let headers = ["stdint.h", "stdio.h"];
    run("halves", &helpers, &headers, "", &checks);
}

#[test]
fn scaling_computes_what_the_interpreter_does() {
    use vlk_ir::ir::Rounding;
    use vlk_types::types::Precision::{Double, Single};
    let helpers = Helpers::default();
    let mut checks = String::new();
    let values = [
        0.0,
        -0.1,
        1.5,
        f64::INFINITY,
        f64::MAX,
        f64::MIN_POSITIVE,
        f64::NAN,
    ];
    let powers = [
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::MAX,
        -1e30,
        -0.1,
        2.9,
        -148.5,
        -1074.0,
        1023.0,
    ];
    for precision in [Single, Double] {
        let bits = |value: f64| match precision {
            Single => u64::from((value as f32).to_bits()),
            Double => value.to_bits(),
        };
        for rounding in [
            Rounding::NearestEven,
            Rounding::TowardZero,
            Rounding::Down,
            Rounding::Up,
        ] {
            let op = Operation::FloatScale(precision).rounded(rounding);
            for a in values {
                for b in powers {
                    checks.push_str(&float_check(op, &[bits(a), bits(b)], &helpers));
                }
            }
        }
    }
    run_floats("scaling", &helpers, &checks);
}

/// A check that the function for `op` gives what the interpreter does; none for a NaN,
/// which the processor chooses.
fn float_check(op: Operation, args: &[u64], helpers: &Helpers) -> String {
    use vlk_types::types::Precision::{Double, Single};
    let name = called(op, helpers);
    let float = |precision, bits: u64| match precision {
        Double => format!("f64({bits:#x}u)"),
        Single => format!("f32({bits:#x}u)"),
    };
    let args_text: Vec<String> = args
        .iter()
        .map(|bits| match op.argument_precision() {
            None => format!("{bits:#x}u"),
            Some(precision) => float(precision, *bits),
        })
        .collect();
    let to = op.result_precision().expect("a float");
    let expected = semantics::apply(op, args);
    let nan = match to {
        Double => f64::from_bits(expected).is_nan(),
        Single => f32::from_bits(expected as u32).is_nan(),
    };
    if nan {
        return String::new();
    }
    let (call, expected) = (args_text.join(", "), float(to, expected));
    format!(
        "    {{ {0} got = {name}({call}), expected = {expected}; if (memcmp(&got, &expected, sizeof got)) return puts(\"{name}({call})\"), 1; }}\n",
        to.name()
    )
}

fn run_floats(name: &str, helpers: &Helpers, checks: &str) {
    let reads = "static double f64(uint64_t bits) { double value; memcpy(&value, &bits, 8); return value; }\nstatic float f32(uint32_t bits) { float value; memcpy(&value, &bits, 4); return value; }\n";
    let headers = ["fenv.h", "math.h", "stdint.h", "stdio.h", "string.h"];
    run(name, helpers, &headers, reads, checks);
}

fn run(name: &str, helpers: &Helpers, headers: &[&str], reads: &str, checks: &str) {
    let kept = checks
        .split(|letter: char| !letter.is_ascii_alphanumeric() && letter != '_')
        .collect();
    let mut source: String = headers
        .iter()
        .map(|header| format!("#include <{header}>\n"))
        .collect();
    let definitions = helpers.definitions(&kept);
    let quad = definitions
        .iter()
        .any(|definition| definition.text().contains("_Float128"))
        .then(Definition::quad);
    for definition in quad.iter().chain(&definitions) {
        source.push_str(definition.text());
        source.push('\n');
    }
    source.push_str(&format!(
        "{reads}int main(void) {{\n{checks}    return 0;\n}}\n"
    ));
    let directory = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join("target/vector-helper-tests");
    std::fs::create_dir_all(&directory).unwrap();
    let input = directory.join(format!("{name}.c"));
    let output = directory.join(name);
    std::fs::write(&input, &source).unwrap();
    let compiled = std::process::Command::new("clang")
        .args(["-std=c11", "-Werror", "-O2"])
        .arg(&input)
        .arg("-o")
        .arg(&output)
        .arg("-lm")
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let ran = std::process::Command::new(&output).output().unwrap();
    assert!(
        ran.status.success(),
        "{} differs",
        String::from_utf8_lossy(&ran.stdout).trim_end()
    );
}

/// Only where the compiler has a quadruple float.
#[cfg(target_os = "linux")]
#[test]
fn the_sum_of_quadruple_floats_matches_the_interpreter() {
    let helpers = Helpers::default();
    let mut checks = String::new();
    let values = [
        [0u64, 0x3fff << 48],
        [1, 0x3fff << 48],
        [0, 0xbf8d << 48],
        [1, 0x3f8e << 48],
        [u64::MAX, 0x7ffe_ffff_ffff_ffff],
        [3, 0],
        [5, 1 << 63],
        [0, 0xffff << 48],
        [0x5455_6346_5432_1f00, 0x3fff_edcb_a524_4987],
    ];
    for high in [false, true] {
        let op = Operation::QuadAdd { high };
        let name = called(op, &helpers);
        for a in values {
            for b in values {
                let args = [a[0], a[1], b[0], b[1]];
                let expected = semantics::apply(op, &args);
                let args = args.map(|word| format!("{word:#x}u")).join(", ");
                checks.push_str(&format!(
                    "    if ({name}({args}) != {expected:#x}u) return puts(\"{name}({args})\"), 1;\n"
                ));
            }
        }
    }
    run("quadruple", &helpers, &["stdint.h", "stdio.h"], "", &checks);
}
