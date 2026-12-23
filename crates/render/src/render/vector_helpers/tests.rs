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
    run("lane-moves", &helpers, &["stdint.h", "stdio.h"], &checks);
}

fn run(name: &str, helpers: &Helpers, headers: &[&str], checks: &str) {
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
    source.push_str(&format!("int main(void) {{\n{checks}    return 0;\n}}\n"));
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
