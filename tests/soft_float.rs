use crate::common;

use std::fmt::Write as _;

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

/// Code built for a convention without float registers passes floats in
/// integer registers and calls a run-time function for each operation; the
/// printed C takes and returns the floats and performs those operations,
/// computing what the original source does.
#[test]
fn soft_float_code_prints_the_float_operations_it_calls_for() {
    let program = common::Program::default();
    let source = std::fs::read_to_string(common::root().join("tests/cases/soft_float.c"))
        .expect("read case");
    let prelude = "#include <math.h>\n#include <stdio.h>\n";
    let run = |program: &str| {
        common::compiler::run_c_with(
            "soft-float",
            &["-ffp-contract=off"],
            &format!("{prelude}{program}{}", driver()),
        )
    };
    let expected = run(&source);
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
            let target_flag = format!("--target={target}");
            let mut options = vec![target_flag.as_str(), "-fno-pic", "-fno-inline", "-g", level];
            options.extend(flags);
            let Some(mut binary) = common::compiler::object("soft-float", &options, &source) else {
                continue;
            };
            let mut code = String::new();
            for function in FUNCTIONS {
                let address = binary.find(function).expect("function exists").addr;
                let printed = program
                    .decompile(&mut binary, address, None)
                    .expect("decompile");
                assert!(!printed.contains("unsupported"), "{tag}: {printed}");
                assert!(
                    !["__aeabi_", "df3(", "sf3(", "df2(", "sf2(", "idf(", "isf("]
                        .iter()
                        .any(|helper| printed.contains(helper)),
                    "{tag}: a helper call is left: {printed}"
                );
                code.push_str(&printed);
            }
            assert_eq!(run(&program.joined(&code)), expected, "{tag}: {code}");
        }
    }
}

/// A library function returns its float in the integer registers too.
#[test]
fn soft_float_code_takes_what_a_library_function_returns() {
    let source = "double scaled(int k, double x) { return ldexp(x, k); }
double lowered(double x) { return floor(x) * 3 + 1; }
float lowered_single(float x) { return floorf(x) * 3 + 1; }
";
    let run = |program: &str| {
        common::compiler::run_c_with(
            "soft-float-library",
            &["-ffp-contract=off"],
            &format!(
                "#include <math.h>\n#include <stdio.h>\n{program}
int main(void) {{
    printf(\"%a %a %a\\n\", scaled(3, 1.75), lowered(-2.5), lowered_single(6.25f));
    return 0;
}}
"
            ),
        )
    };
    let expected = run(source);
    let program = common::Program::default();
    for (target, flags) in [
        ("armv7-linux-gnueabi", &["-mfloat-abi=soft"][..]),
        (
            "armv7-linux-gnueabi",
            &["-mfloat-abi=softfp", "-mfpu=vfpv3-d16"],
        ),
        ("riscv32-linux-gnu", &["-march=rv32imac", "-mabi=ilp32"]),
        ("riscv64-linux-gnu", &["-march=rv64imac", "-mabi=lp64"]),
        ("mipsel-linux-gnu", &["-msoft-float"]),
    ] {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{}{level}", flags.join(""));
            let target_flag = format!("--target={target}");
            let mut options = vec![target_flag.as_str(), "-g", "-fno-builtin", level];
            options.extend(flags);
            let declared = format!(
                "double ldexp(double, int); double floor(double); float floorf(float);\n{source}"
            );
            let Some(mut binary) =
                common::compiler::object("soft-float-library", &options, &declared)
            else {
                continue;
            };
            let mut code = String::new();
            for function in ["scaled", "lowered", "lowered_single"] {
                let address = binary.find(function).expect("function exists").addr;
                let printed = program
                    .decompile(&mut binary, address, None)
                    .expect("decompile");
                code.push_str(&printed);
            }
            assert_eq!(run(&program.joined(&code)), expected, "{tag}: {code}");
        }
    }
}
