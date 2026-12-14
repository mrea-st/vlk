mod common;

use std::path::Path;
use std::process::Command;

use vlk::service::Binary;

const FUNCTIONS: [&str; 11] = [
    "fscale",
    "mixed",
    "backfill",
    "many",
    "pile",
    "words",
    "narrow",
    "widen",
    "compare",
    "call_all",
    "call_pile",
];

/// Calls every function on values that reach each kind of result,
/// infinities and NaNs among them, and prints what each returns; the
/// functions that call the others run on a few finite values.
fn driver() -> String {
    let doubles = [
        "0.0",
        "-0.0",
        "1.0",
        "-2.5",
        "1e300",
        "-1e-300",
        "3.0",
        "INFINITY",
        "-INFINITY",
        "NAN",
    ];
    let finite = ["0.0", "1.0", "-2.5", "3.0", "100.25"];
    let mut main = String::from("int main(void) {\n");
    let mut line = |text: String| {
        main.push_str(&text);
        main.push('\n');
    };
    for a in doubles {
        line(format!("printf(\"%a\\n\", narrow({a}));"));
        line(format!("printf(\"%a\\n\", widen((float){a}));"));
        for b in doubles {
            line(format!(
                "printf(\"%a\\n\", fscale((float){a}, (float){b}));"
            ));
            line(format!(
                "printf(\"%a\\n\", mixed((float){a}, {b}, (float){b}, 7));"
            ));
            line(format!(
                "printf(\"%a\\n\", backfill((float){a}, {b}, (float){b}, {a}, 0.25f));"
            ));
            line(format!("printf(\"%d\\n\", compare({a}, (float){b}));"));
            line(format!(
                "printf(\"%a\\n\", many({a}, {b}, {a}, {b}, {a}, {b}, {a}, {b}, {a}, 9, (float){b}));"
            ));
            line(format!(
                "printf(\"%a\\n\", pile((float){a}, (float){b}, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, (float){b}, -3));"
            ));
            line(format!(
                "printf(\"%a\\n\", words(1LL << 40, (float){a}, 3, {b}, -5));"
            ));
        }
    }
    for a in finite {
        line(format!("printf(\"%a\\n\", call_pile((float){a}));"));
        for b in finite {
            line(format!("printf(\"%a\\n\", call_all({a}, (float){b}));"));
        }
    }
    main.push_str("return 0;\n}\n");
    main
}

fn run(source: &Path, executable: &Path) -> String {
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-std=c17", "-O0", "-ffp-contract=off", "-lm", "-o"])
            .arg(executable)
            .arg(source),
        None,
    );
    assert!(
        output.status.success(),
        "{}: {}",
        source.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new(executable).output().expect("run program");
    assert!(
        output.status.success(),
        "{}: {output:?}",
        executable.display()
    );
    String::from_utf8(output.stdout).expect("printed text")
}

/// Code built for the VFP variant of the ARM procedure call standard passes
/// floats in s0 to s15 and doubles in d0 to d7, filling a single register a
/// double's alignment skipped and spilling to the stack once they run out;
/// the printed C takes and returns the declared floats and computes what
/// the original source does.
#[test]
fn hard_float_code_takes_and_returns_floats_in_float_registers() {
    let scratch = common::root().join("target/hard-float-tests");
    std::fs::create_dir_all(&scratch).expect("create scratch directory");
    let case = common::root().join("tests/cases/hard_float.c");
    let source = std::fs::read_to_string(&case).expect("read case");
    let prelude = "#include <math.h>\n#include <stdio.h>\n";
    let reference = scratch.join("reference.c");
    std::fs::write(&reference, format!("{prelude}{source}{}", driver())).expect("write reference");
    let expected = run(&reference, &scratch.join("reference"));
    let mut compiled = 0;
    for (target, mode) in [
        ("armv7-unknown-linux-gnueabihf", "-marm"),
        ("thumbv7-unknown-linux-gnueabihf", "-mthumb"),
    ] {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{mode}{level}");
            let object = scratch.join(format!("{tag}.o"));
            let mut compiler = Command::new("clang");
            compiler
                .arg(format!("--target={target}"))
                .args([
                    "-c",
                    "-fno-pic",
                    "-fno-inline",
                    "-ffp-contract=off",
                    "-mfloat-abi=hard",
                    mode,
                    level,
                ])
                .arg(&case)
                .arg("-o")
                .arg(&object)
                .arg("-g");
            if !common::compiler::run(&mut compiler, None).status.success() {
                vlk_base::skip_test(format!("no compiler for {target} on PATH"));
                continue;
            }
            let mut binary = Binary::open(&object).expect("open object");
            let mut code = String::new();
            for function in FUNCTIONS {
                let address = binary.find(function).expect("function exists").addr;
                let printed = binary.decompile(address, None, None).expect("decompile");
                assert!(!printed.contains("unsupported"), "{tag}: {printed}");
                code.push_str(&printed);
            }
            let printed = scratch.join(format!("{tag}.c"));
            std::fs::write(
                &printed,
                format!("{prelude}{}{}", vlk::render::combine(&code), driver()),
            )
            .expect("write printed C");
            assert_eq!(
                run(&printed, &scratch.join(&tag)),
                expected,
                "{tag}: {}",
                printed.display()
            );
            compiled += 1;
        }
    }
    if compiled == 0 {
        vlk_base::skip_test("no compiler for a hard-float ARM target on PATH");
    }
}
