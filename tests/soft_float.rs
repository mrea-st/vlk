use crate::common;

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use vlk::service::Binary;

const FUNCTIONS: [&str; 8] = [
    "mix",
    "fmix",
    "compare",
    "fcompare",
    "convert",
    "narrow",
    "split",
    "call_split",
];

/// Calls every function on values that reach each kind of result,
/// infinities and NaNs among them, and prints what each returns.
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
    // IEEE 754 leaves the sign and payload of most NaN results open.
    let mut main = String::from(
        "static void show(double x) {\n    if (x != x) puts(\"nan\");\n    else printf(\"%a\\n\", x);\n}\nint main(void) {\n",
    );
    for a in doubles {
        writeln!(main, "show(narrow({a}));").expect("writing to a String succeeds");
        writeln!(main, "show(call_split({a}));").expect("writing to a String succeeds");
        for b in doubles {
            writeln!(main, "show(mix({a}, (float){b}, 7));").expect("writing to a String succeeds");
            writeln!(main, "show(fmix((float){a}, (float){b}));")
                .expect("writing to a String succeeds");
            writeln!(main, "printf(\"%d\\n\", compare({a}, {b}));")
                .expect("writing to a String succeeds");
            writeln!(main, "printf(\"%d\\n\", fcompare((float){a}, (float){b}));")
                .expect("writing to a String succeeds");
        }
    }
    for (v, u, w, i) in [
        ("0LL", "0u", "0ULL", "0"),
        (
            "-1LL",
            "4294967295u",
            "18446744073709551615ULL",
            "-2147483647 - 1",
        ),
        (
            "9007199254740993LL",
            "16777217u",
            "9223372036854775809ULL",
            "16777217",
        ),
        ("-9223372036854775807LL - 1", "1u", "1ULL", "-16777217"),
    ] {
        writeln!(main, "show(convert({v}, {u}, {w}, {i}));").expect("writing to a String succeeds");
    }
    main.push_str("return 0;\n}\n");
    main
}

fn run(source: &Path, executable: &Path) -> String {
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-std=c17", "-O0", "-ffp-contract=off", "-o"])
            .arg(executable)
            .arg(source)
            .arg("-lm"),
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

/// Code built for a convention without float registers passes floats in
/// integer registers and calls a run-time function for each operation; the
/// printed C takes and returns the floats and performs those operations,
/// computing what the original source does.
#[test]
fn soft_float_code_prints_the_float_operations_it_calls_for() {
    let scratch = common::root().join("target/soft-float-tests");
    std::fs::create_dir_all(&scratch).expect("create scratch directory");
    let case = common::root().join("tests/cases/soft_float.c");
    let source = std::fs::read_to_string(&case).expect("read case");
    let prelude = "#include <math.h>\n#include <stdio.h>\n";
    let reference = scratch.join("reference.c");
    std::fs::write(&reference, format!("{prelude}{source}{}", driver())).expect("write reference");
    let expected = run(&reference, &scratch.join("reference"));
    let mut compiled = 0;
    for (target, flags) in [
        ("riscv32-linux-gnu", &["-march=rv32imac", "-mabi=ilp32"][..]),
        ("armv7-linux-gnueabi", &["-mfloat-abi=soft", "-marm"]),
        ("armv7-linux-gnueabi", &["-mfloat-abi=soft", "-mthumb"]),
        ("riscv64-linux-gnu", &["-march=rv64imac", "-mabi=lp64"]),
        ("mipsel-linux-gnu", &["-msoft-float"]),
        ("mips-linux-gnu", &["-msoft-float", "-fpic"]),
        ("mips64el-linux-gnuabi64", &["-msoft-float"]),
        ("mips64-linux-gnuabi64", &["-msoft-float", "-fpic"]),
        ("powerpc-linux-gnu", &["-msoft-float"]),
    ] {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{}{level}", flags.join(""));
            let object = scratch.join(format!("{tag}.o"));
            let mut compiler = Command::new("clang");
            compiler
                .arg(format!("--target={target}"))
                .args(["-c", "-fno-pic", "-fno-inline", level])
                .args(flags)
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
                assert!(
                    !["__aeabi_", "df3(", "sf3(", "df2(", "sf2(", "idf(", "isf("]
                        .iter()
                        .any(|helper| printed.contains(helper)),
                    "{tag}: a helper call is left: {printed}"
                );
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
        vlk_base::skip_test("no compiler for a soft-float target on PATH");
    }
}
