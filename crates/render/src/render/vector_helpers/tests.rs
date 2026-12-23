use super::{called, definition};
use crate::render::helpers::Helpers;
use vlk_ir::ir::{LaneOp, Operation, semantics};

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
            let name = called(op, &helpers);
            let to = op.result_precision().expect("a float");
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
                let texts: Vec<String> = args
                    .iter()
                    .map(|bits| match op.argument_precision() {
                        None => format!("{bits:#x}u"),
                        Some(Double) => format!("f64({bits:#x}u)"),
                        Some(Single) => format!("f32({bits:#x}u)"),
                    })
                    .collect();
                let expected = semantics::apply(op, &args);
                let expected = match to {
                    Double if f64::from_bits(expected).is_nan() => continue,
                    Single if f32::from_bits(expected as u32).is_nan() => continue,
                    Double => format!("f64({expected:#x}u)"),
                    Single => format!("f32({expected:#x}u)"),
                };
                let texts = texts.join(", ");
                checks.push_str(&format!(
                    "    {{ {0} got = {name}({texts}), expected = {expected}; if (memcmp(&got, &expected, sizeof got)) return puts(\"{name}({texts})\"), 1; }}\n",
                    to.name()
                ));
            }
        }
    }
    let reads = "static double f64(uint64_t bits) { double value; memcpy(&value, &bits, 8); return value; }\nstatic float f32(uint32_t bits) { float value; memcpy(&value, &bits, 4); return value; }\n";
    run(
        "rounded-operations",
        &helpers,
        &["fenv.h", "math.h", "stdint.h", "stdio.h", "string.h"],
        reads,
        &checks,
    );
}

fn run(name: &str, helpers: &Helpers, headers: &[&str], reads: &str, checks: &str) {
    let kept = checks
        .split(|letter: char| !letter.is_ascii_alphanumeric() && letter != '_')
        .collect();
    let mut source: String = headers
        .iter()
        .map(|header| format!("#include <{header}>\n"))
        .collect();
    for definition in helpers.definitions(&kept) {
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
