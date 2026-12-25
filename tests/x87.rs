//! The x87 80-bit format in the printed C: its helpers, compiled and run on the host,
//! compute what the interpreter does.

use crate::common;

use std::fmt::Write as _;

use vlk::ir::{Expr, FunctionIr, Operation, Stmt, semantics};
use vlk::target::Isa;
use vlk::types::{CType, Param, Precision};

/// Every exponent field at the ends of the ranges, the fractions at the places a
/// rounding decides, and NaNs with and without the quiet bit.
fn floats(precision: Precision) -> Vec<u64> {
    let (exponent_bits, fraction_bits) = match precision {
        Precision::Single => (8, 23),
        Precision::Double => (11, 52),
    };
    let special = (1u64 << exponent_bits) - 1;
    let ones = (1u64 << fraction_bits) - 1;
    let mut values = Vec::new();
    for exponent in [0, 1, 2, special / 2, special - 1, special] {
        for fraction in [0, 1, ones / 2, ones / 2 + 1, ones / 2 + 2, ones] {
            for sign in [0, 1] {
                values.push((sign << exponent_bits | exponent) << fraction_bits | fraction);
            }
        }
    }
    values
}

fn extended() -> Vec<(u64, u64)> {
    let significands = [
        0,
        1,
        0x4000_0000_0000_0000,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        0x8000_0000_0000_0001,
        0x8000_0080_0000_0000,
        0x8000_0080_0000_0001,
        0x8000_0180_0000_0000,
        0x8000_0000_0000_0400,
        0x8000_0000_0000_0401,
        0x8000_0000_0000_0c00,
        0xc000_0000_0000_0000,
        0xffff_ff80_0000_0000,
        0xffff_ffff_ffff_fbff,
        0xffff_ffff_ffff_fc00,
        u64::MAX,
    ];
    let subnormals = (0x3bc9..0x3c03).chain(0x3f67..0x3f83);
    let ends = [0, 1, 0x3fff, 0x407e, 0x407f, 0x43fe, 0x43ff, 0x7ffe, 0x7fff];
    subnormals
        .chain(ends)
        .flat_map(|exponent| {
            significands
                .into_iter()
                .flat_map(move |value| [(value, exponent), (value, exponent | 0x8000)])
        })
        .collect()
}

/// The printed function that returns `op` of its integer parameters.
fn printed(op: Operation, name: &str, ret: &str) -> String {
    let registers = &[7, 6][..op.arity().expect("a fixed count")];
    let args = registers
        .iter()
        .map(|index| Expr::reg(*index, 64))
        .collect();
    let value = Expr::apply(op, args);
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::ret(value)]);
    ir.name = Some(name.to_owned());
    ir.declaration.ret_type = CType::Named(ret.to_owned());
    ir.declaration.params = registers
        .iter()
        .enumerate()
        .map(|(position, index)| Param::new(*index, format!("a{position}"), CType::U64))
        .collect();
    vlk::render::render(&ir, &[], &vlk::render::Symbols::default(), &[])
}

#[test]
fn the_printed_conversions_compute_what_the_interpreter_does() {
    let mut source = String::new();
    let mut checks = String::new();
    let mut check = |op: Operation, name: &str, ret: &str, inputs: Vec<Vec<u64>>| {
        source.push_str(&printed(op, name, ret));
        write!(checks, "    static const uint64_t {name}_rows[][3] = {{").unwrap();
        for args in &inputs {
            let second = args.get(1).copied().unwrap_or(0);
            let expected = semantics::apply(op, args);
            write!(checks, "{{{}u, {second}u, {expected}u}},", args[0]).unwrap();
        }
        let call = if op.arity() == Some(2) {
            "row[0], row[1]"
        } else {
            "row[0]"
        };
        writeln!(
            checks,
            "}};\n    for (int i = 0; i < {}; ++i) {{\n        const uint64_t *row = {name}_rows[i];\n        union {{ {ret} value; uint64_t bits; }} out = {{ .bits = 0 }};\n        out.value = {name}({call});\n        if (out.bits != row[2]) {{ printf(\"{name} %llx %llx: %llx, not %llx\\n\", (unsigned long long)row[0], (unsigned long long)row[1], (unsigned long long)out.bits, (unsigned long long)row[2]); failed = 1; }}\n    }}",
            inputs.len()
        )
        .unwrap();
    };
    for (precision, ty) in [(Precision::Single, "float"), (Precision::Double, "double")] {
        let narrow = || {
            floats(precision)
                .into_iter()
                .map(|bits| vec![bits])
                .collect()
        };
        for (quiet, name) in [(true, "significand"), (false, "unquieted_significand")] {
            check(
                Operation::ExtendSignificand {
                    from: precision,
                    quiet,
                },
                &format!("{name}_of_{ty}"),
                "uint64_t",
                narrow(),
            );
        }
        check(
            Operation::ExtendTop(precision),
            &format!("top_of_{ty}"),
            "uint64_t",
            narrow(),
        );
        check(
            Operation::RoundExtended(precision),
            &format!("round_to_{ty}"),
            ty,
            extended()
                .into_iter()
                .map(|(significand, top)| vec![significand, top])
                .collect(),
        );
    }
    let program = format!(
        "#include <stdio.h>\n{source}\nint main(void) {{\n    int failed = 0;\n{checks}    return failed;\n}}\n"
    );
    let directory = common::scratch("x87");
    let path = directory.join("conversions.c");
    std::fs::write(&path, &program).expect("write the program");
    common::compiler::compile_and_run(&path).unwrap_or_else(|error| panic!("{error}"));
}

/// Compiles functions that return floats on the x87 stack, with the
/// declarations in debug information, and gives the printed code of each.
fn returned(target: &str, level: &str) -> impl Fn(&str) -> String {
    let source = "\
        __attribute__((noinline)) double load(double *p) { return *p; }\n\
        double half(void) { return 0.5; }\n\
        __attribute__((noinline)) float narrow(double *p) { return (float)*p; }\n\
        float again(double *p) { return narrow(p + 1); }\n\
        double both(double *p) { double x = load(p); return half() < 1 ? x : 0; }\n\
        long double same(long double x) { return x; }\n\
        double down(long double x) { return (double)x; }\n\
        long double up(double *p) { return *p; }\n\
        int after(int a, long double x, int b) { return a - b; }\n\
        double outside();\n\
        double unknown(double *p) { *p = outside(); return *p; }\n";
    let binary = common::compiler::object(
        "x87-returned",
        &[&format!("--target={target}"), level, "-g"],
        source,
    )
    .expect("a compiler for the target");
    let binary = std::cell::RefCell::new(binary);
    move |name| {
        let mut binary = binary.borrow_mut();
        let address = binary.find(name).expect("the function").addr;
        binary
            .decompile(address, None)
            .expect("the function decompiles")
    }
}

/// The function `code` prints, without the definitions before it.
fn body(code: &str) -> &str {
    let parts = code.rsplit("/* end vlk prelude */");
    parts
        .into_iter()
        .next()
        .expect("the code after the prelude")
}

#[test]
fn floats_are_returned_on_the_x87_stack() {
    for (target, level) in [("i386-linux-gnu", "-O0"), ("i386-linux-gnu", "-O2")] {
        let code = returned(target, level);
        for (name, expected) in [
            ("load", "double load("),
            ("half", "return 5e-1;"),
            ("narrow", "float narrow("),
            ("again", "narrow("),
            ("both", "load("),
            ("up", "long double up("),
        ] {
            let printed = code(name);
            let printed = body(&printed);
            assert!(printed.contains(expected), "{level}\n{printed}");
            for fault in ["unsupported", "undefined", "vlk_extended_to"] {
                assert!(!printed.contains(fault), "{level}\n{printed}");
            }
        }
    }
}

#[test]
fn a_long_double_passed_and_returned_prints_as_itself() {
    for target in ["i386-linux-gnu", "x86_64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            let code = returned(target, level);
            for name in ["same", "down"] {
                let printed = code(name);
                let printed = body(&printed);
                let line = printed
                    .lines()
                    .find(|line| line.contains("return "))
                    .unwrap_or_else(|| panic!("{target} {level}\n{printed}"));
                assert!(
                    ["return a0;", "return x;"].contains(&line.trim()),
                    "{target} {level}\n{printed}"
                );
            }
        }
    }
    // The long double takes no integer register from the parameter after it.
    let printed = returned("x86_64-linux-gnu", "-O2")("after");
    let printed = body(&printed);
    assert!(printed.contains(" - b;"), "{printed}");
}

#[test]
fn a_float_from_an_unknown_callee_is_a_long_double() {
    let printed = returned("i386-linux-gnu", "-O2")("unknown");
    let printed = body(&printed);
    assert!(printed.contains("long double "), "{printed}");
    assert!(!printed.contains("unsupported"), "{printed}");
}

#[test]
fn a_long_double_a_call_returns_is_taken_whole() {
    let source = "\
        extern long double outside(long double);\n\
        extern int both(int, long double, int, long double);\n\
        int two(int c, long double x, long double y) { return both(c, x + 1, 5, y); }\n\
        long double passed(long double x) { return outside(x); }\n\
        long double added(long double x) { return outside(x) + 1; }\n\
        long double chosen(int c, long double x) { if (c) return outside(x); return x; }\n\
        long double through(long double (*f)(void)) { return f() + 1; }\n\
        void rounded(double *to, long double x) { *to = passed(x); }\n";
    for (target, chosen) in [
        ("i386-linux-gnu", "outside(v"),
        ("x86_64-linux-gnu", "outside(a0, v"),
    ] {
        for level in ["-O1", "-O2"] {
            let Some(mut binary) = common::compiler::object(
                "x87-call-result",
                &[&format!("--target={target}"), "-fno-inline", level],
                source,
            ) else {
                continue;
            };
            for (name, expected) in [
                ("passed", "long double passed("),
                ("added", "long double added("),
                ("chosen", "long double chosen("),
                // No integer register takes one, so it goes on the stack before they are full.
                ("chosen", chosen),
                ("two", " + 1.0f, "),
                ("two", "a2);"),
                ("through", "(long double (*)())"),
                ("rounded", "(double)"),
            ] {
                let address = binary.find(name).expect("the function").addr;
                let code = binary
                    .decompile(address, None)
                    .expect("the function decompiles");
                let printed = body(&code);
                assert!(printed.contains(expected), "{target} {level}\n{printed}");
                for fault in ["unsupported", "undefined", "vlk_extended"] {
                    assert!(!printed.contains(fault), "{target} {level}\n{printed}");
                }
            }
        }
    }
}

#[test]
fn a_long_double_of_eight_bytes_is_a_double() {
    let Some(mut binary) = common::compiler::object(
        "eight-byte-long-double",
        &["--target=armv7-linux-gnueabihf", "-O2", "-g"],
        "long double twice(long double x) { return x + x; }\n",
    ) else {
        return;
    };
    let address = binary.find("twice").expect("the function").addr;
    let code = binary
        .decompile(address, None)
        .expect("the function decompiles");
    assert!(code.contains("double twice(double x)"), "{code}");
    assert!(!code.contains("long double"), "{code}");
}

#[test]
fn a_result_no_declaration_names_is_found_on_the_x87_stack() {
    let source = "\
        extern double outside(int);\n\
        __attribute__((noinline)) double load(double *p) { return *p; }\n\
        __attribute__((noinline)) float single(float *p) { return *p; }\n\
        __attribute__((noinline)) long double whole(long double *p) { return *p; }\n\
        double last(double *p, int n) { double x = 0; while (n--) x = *p++; return x; }\n\
        void rounds(long double *p, double *to) { *to = whole(p); }\n\
        void takes(double *to) { *to = outside(1); }\n\
        double passed(double *p) { return load(p + 1); }\n\
        int integer(double *p, double *to) { *to = *p; return 7; }\n";
    for level in ["-O0", "-O2"] {
        let Some(mut binary) = common::compiler::object(
            "result-no-declaration",
            &["--target=i386-linux-gnu", "-mno-sse", level],
            source,
        ) else {
            continue;
        };
        for (name, start) in [
            ("load", "double load("),
            ("single", "float single("),
            // Its one caller rounds it to a double.
            ("whole", "double whole("),
            ("last", "double last("),
            ("passed", "double passed("),
            ("integer", "int32_t integer("),
            ("takes", "takes("),
        ] {
            let address = binary.find(name).expect("the function").addr;
            let code = binary
                .decompile(address, None)
                .expect("the function decompiles");
            assert!(code.contains(start), "{level}\n{code}");
            assert!(!code.contains("unsupported"), "{level}\n{code}");
        }
    }
}

#[test]
fn code_using_the_x87_type_refuses_another_long_double() {
    let code = returned("i386-linux-gnu", "-O2")("same");
    assert!(code.contains("long double same("), "{code}");
    let directory = common::scratch("x87-refused");
    let input = directory.join("refused.c");
    std::fs::write(&input, format!("#include <stdint.h>\n{code}"))
        .expect("the source must be writable");
    let compiles = |target: &str| {
        std::process::Command::new("clang")
            .args([target, "-ffreestanding", "-fsyntax-only"])
            .arg(&input)
            .output()
            .expect("clang must run")
    };
    let accepted = compiles("--target=i386-linux-gnu");
    let message = String::from_utf8_lossy(&accepted.stderr);
    assert!(accepted.status.success(), "{message}\n{code}");
    for target in [
        "--target=aarch64-linux-gnu",
        "--target=arm64-apple-macos",
        "--target=i386-pc-windows-msvc",
    ] {
        let refused = compiles(target);
        let message = String::from_utf8_lossy(&refused.stderr);
        assert!(!refused.status.success(), "{target}\n{code}");
        assert!(
            message.contains("needs the 80-bit long double of x86"),
            "{message}"
        );
    }
}

/// What the functions of [`the_printed_arithmetic_computes_what_the_code_does`]
/// compute in the 80-bit format, with the results stored as the code stores them:
/// `kept` is the type a sum is kept in from one round of the loop to the next.
const ARITHMETIC_REFERENCES: &str = "\
typedef long double wide;\n\
static double ref_mul_add(double x, double y, double z) { return (double)((wide)x * y + z); }\n\
static double ref_quotient(double x, double y, double z) { (void)z; return (double)(((wide)x - y) / ((wide)x + y)); }\n\
static double ref_reversed(double x, double y, double z) { return (double)(z - (wide)y / x); }\n\
static double ref_opposite(double x, double y, double z) { (void)z; return (double)-((wide)x * y); }\n\
static double ref_size(double x, double y, double z) { (void)z; return (double)__builtin_fabsl((wide)x + y); }\n\
static double ref_root(double x, double y, double z) { (void)z; return (double)__builtin_sqrtl((wide)x + y); }\n\
static double ref_sum(double x, double y, double z) { kept s = 0; for (int i = 0; i < 3; ++i) s = (kept)((wide)s * x + y - z); return (double)s; }\n\
static double ref_product(double x, double y, double z) { (void)z; return (float)((wide)(float)x * (float)y); }\n\
static double ref_counted(double x, double y, double z) { (void)y; (void)z; return (double)((wide)(int)(long long)x + 0.5L); }\n\
static double ref_scaled(double x, double y, double z) { (void)z; return (double)((wide)(x > -9e18 && x < 9e18 ? (long long)x : 1) * y); }\n\
static double ref_whole(double x, double y, double z) { (void)y; (void)z; return x > -2147483649.0 && x < 2147483648.0 ? (int)x : -2147483648.0; }\n\
static double ref_long_whole(double x, double y, double z) { (void)y; (void)z; return x >= -0x1p63 && x < 0x1p63 ? (long long)x : -0x1p63; }\n\
static double ref_order(double x, double y, double z) { (void)z; return (x < y) | (x <= y) << 1 | (x == y) << 2 | (x != y) << 3 | (x > y) << 4 | (x >= y) << 5; }\n\
static double ref_branch(double x, double y, double z) { if ((wide)x * y > z) return 1; if (x < y) return 2; return x == z ? 3 : 4; }\n\
static double ref_twice(double x, double y, double z) { kept a = (kept)((wide)x + y), b = (kept)((wide)x - y); return (double)((wide)a * b + (wide)a / z + b); }\n\
static double ref_clamped(double x, double y, double z) { return x < y ? y : x > z ? z : x; }\n";

/// The printed code is compiled for x86-64, whose `long double` is the format the
/// i386 code computed in, and run.
#[test]
fn the_printed_arithmetic_computes_what_the_code_does() {
    let units = common::Program::default();
    let source = "\
        double mul_add(double x, double y, double z) { return x * y + z; }\n\
        double quotient(double x, double y, double z) { return (x - y) / (x + y); }\n\
        double reversed(double x, double y, double z) { return z - y / x; }\n\
        double opposite(double x, double y, double z) { return -(x * y); }\n\
        double size(double x, double y, double z) { return __builtin_fabs(x + y); }\n\
        double root(double x, double y, double z) { return __builtin_sqrt(x + y); }\n\
        double sum_of(double x, double y, double z, int n) { double s = 0; for (int i = 0; i < n; ++i) s = s * x + y - z; return s; }\n\
        float product_of(float x, float y) { return x * y; }\n\
        double counted_of(int n) { return n + 0.5; }\n\
        double scaled_of(long long n, double y) { return n * y; }\n\
        int whole_of(double x) { return (int)x; }\n\
        long long long_whole_of(double x) { return (long long)x; }\n\
        int order_of(double x, double y) { return (x < y) | (x <= y) << 1 | (x == y) << 2 | (x != y) << 3 | (x > y) << 4 | (x >= y) << 5; }\n\
        int branch_of(double x, double y, double z) { if (x * y > z) return 1; if (x < y) return 2; return x == z ? 3 : 4; }\n\
        double twice(double x, double y, double z) { double a = x + y, b = x - y; return a * b + a / z + b; }\n\
        double clamped(double x, double y, double z) { return x < y ? y : x > z ? z : x; }\n";
    let wrappers = "\
static double call_mul_add(double x, double y, double z) { return mul_add(x, y, z); }\n\
static double call_quotient(double x, double y, double z) { return quotient(x, y, z); }\n\
static double call_reversed(double x, double y, double z) { return reversed(x, y, z); }\n\
static double call_opposite(double x, double y, double z) { return opposite(x, y, z); }\n\
static double call_size(double x, double y, double z) { return size(x, y, z); }\n\
static double call_root(double x, double y, double z) { return root(x, y, z); }\n\
static double call_sum(double x, double y, double z) { return sum_of(x, y, z, 3); }\n\
static double call_product(double x, double y, double z) { (void)z; return product_of((float)x, (float)y); }\n\
static double call_counted(double x, double y, double z) { (void)y; (void)z; return counted_of((int)(long long)x); }\n\
static double call_scaled(double x, double y, double z) { (void)z; return scaled_of(x > -9e18 && x < 9e18 ? (long long)x : 1, y); }\n\
static double call_whole(double x, double y, double z) { (void)y; (void)z; return (int)whole_of(x); }\n\
static double call_long_whole(double x, double y, double z) { (void)y; (void)z; return (long long)long_whole_of(x); }\n\
static double call_order(double x, double y, double z) { (void)z; return (int)order_of(x, y); }\n\
static double call_branch(double x, double y, double z) { return (int)branch_of(x, y, z); }\n\
static double call_twice(double x, double y, double z) { return twice(x, y, z); }\n\
static double call_clamped(double x, double y, double z) { return clamped(x, y, z); }\n";
    let functions = [
        "mul_add",
        "quotient",
        "reversed",
        "opposite",
        "size",
        "root",
        "sum_of",
        "product_of",
        "counted_of",
        "scaled_of",
        "whole_of",
        "long_whole_of",
        "order_of",
        "branch_of",
        "twice",
        "clamped",
    ];
    let checks: String = functions
        .iter()
        .map(|name| format!("CHECK({});\n", name.trim_end_matches("_of")))
        .collect();
    let (compiler, _) = common::compiler::cross();
    let dir = common::scratch("x87");
    // Compiles to an object or a program at a level.
    type Compile<'a> = &'a dyn Fn(&str, &std::path::Path) -> std::process::Command;
    let object: Compile = &|level, input| {
        let mut command = std::process::Command::new(&compiler);
        command
            .args([
                "--target=i386-linux-gnu",
                "-mno-sse",
                "-fno-math-errno",
                "-g",
                level,
                "-c",
            ])
            .arg(input);
        command
    };
    // Another compiler's exchanges and comparisons, in a program whose start code
    // tells the precision.
    const WINDOWS: &str = "i686-w64-mingw32-gcc";
    let program: Compile = &|level, input| {
        let main = input.with_file_name("main.c");
        std::fs::write(&main, "int main(void) { return 0; }\n").expect("the source is writable");
        let mut command = std::process::Command::new(WINDOWS);
        command
            .args(["-mfpmath=387"])
            .args(["-fno-math-errno", "-g", level])
            .args([input, &main]);
        command
    };
    let mut compilers = vec![("elf", object)];
    if common::tool_available(WINDOWS, "x87 code of Windows") {
        compilers.push(("windows", program));
    }
    for (system, level, kept, compile) in compilers.into_iter().flat_map(|(system, compile)| {
        [("-O0", "double"), ("-O2", "wide")].map(|(level, kept)| (system, level, kept, compile))
    }) {
        let level = &format!("{system}{level}");
        let input = dir.join(format!("arithmetic-{level}.c"));
        let object = input.with_extension("o");
        let flag = level.trim_start_matches(system);
        common::compiler::compile_file(
            compile(flag, &input).arg("-o").arg(&object),
            &input,
            source,
        );
        let mut binary =
            vlk::service::Binary::open(&object).expect("the compiled object must be readable");
        let printed: String = functions
            .iter()
            .map(|name| {
                let address = binary.find(name).expect("the function").addr;
                let code = units
                    .decompile(&mut binary, address, None)
                    .expect("the function decompiles");
                assert!(!code.contains("unsupported"), "{level}\n{code}");
                assert!(!code.contains("undefined"), "{level}\n{code}");
                assert!(!code.contains("__asm__"), "{level}\n{code}");
                for helper in ["vlk_extended_significand(", "vlk_extended_to_"] {
                    assert!(!body(&code).contains(helper), "{level}\n{code}");
                }
                // The names of a Windows program start with an underscore.
                let renamed = if system == "windows" {
                    format!("#define {name} _{name}\n")
                } else {
                    String::new()
                };
                format!("{renamed}{code}")
            })
            .collect();
        let program = format!(
            "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n{}\n{}\n{wrappers}\n\
             static uint64_t bits(double value) {{ uint64_t out; if (value != value) return 0; memcpy(&out, &value, 8); return out; }}\n\
             #define CHECK(name) do {{ double got = call_##name(x, y, z), expected = ref_##name(x, y, z); if (bits(got) != bits(expected)) {{ if (failed++ < 20) printf(#name \" %a %a %a: %a, not %a\\n\", x, y, z, got, expected); }} }} while (0)\n\
             int main(void) {{\n\
             static const double values[] = {{ 0.0, -0.0, 1.0, -1.0, 0.1, 3.0, 0x1.fffffffffffffp0, 0x1.0000000000001p0, 0x1p-53, 0x1.8p-53, -2.5, 1e16, 123456789.75, -2147483648.5, 2147483647.5, 0x1p62, 0x1.fffffffffffffp1023, 0x1p-1022, 0x1p-1074, 0x1.23456789abcdep-1000, __builtin_inf(), -__builtin_inf(), __builtin_nan(\"\") }};\n\
             enum {{ COUNT = sizeof values / sizeof *values }};\n\
             int failed = 0;\n\
             for (int i = 0; i < COUNT; ++i) for (int j = 0; j < COUNT; ++j) for (int k = 0; k < COUNT; ++k) {{\n\
             double x = values[i], y = values[j], z = values[k];\n{checks}}}\n\
             return failed != 0;\n}}\n",
            units.joined(&printed),
            ARITHMETIC_REFERENCES.replace("kept", kept),
        );
        let path = dir.join(format!("run-{level}.c"));
        std::fs::write(&path, program).expect("the program must be writable");
        if cfg!(all(target_arch = "aarch64", not(target_os = "macos"))) {
            continue;
        }
        for run_level in ["-O0", "-O2"] {
            let executable = path.with_extension("run");
            let mut command = std::process::Command::new("cc");
            if cfg!(target_os = "macos") {
                command.args(["-arch", "x86_64"]);
            }
            let compiled = command
                .args(["-fwrapv", "-fno-strict-aliasing", run_level])
                .arg(&path)
                .arg("-lm")
                .arg("-o")
                .arg(&executable)
                .output()
                .expect("running the C compiler");
            let message = String::from_utf8_lossy(&compiled.stderr);
            assert!(
                compiled.status.success(),
                "{level} {}\n{message}",
                path.display()
            );
            let ran = std::process::Command::new(&executable)
                .output()
                .expect("running the compiled checks");
            assert!(
                ran.status.success(),
                "{level} {run_level} {}\n{}",
                path.display(),
                String::from_utf8_lossy(&ran.stdout)
            );
        }
    }
}

#[test]
fn declared_floats_are_read_where_each_i386_convention_passes_them() {
    let conventions = [
        ("plain", "cdecl"),
        ("standard", "stdcall"),
        ("fast", "fastcall"),
        ("member", "thiscall"),
        ("registers", "regparm(3)"),
    ];
    let source: String = conventions
        .iter()
        .map(|(name, convention)| {
            format!(
                "__attribute__(({convention}, noinline)) double {name}(int a, float x, double y, int b) {{ return (a + b * 3) * y - x; }}\n\
                 double call_{name}(int a, float *x, double *y, int b) {{ return {name}(a, *x, *y, b); }}\n"
            )
        })
        .collect();
    for level in ["-O0", "-O2"] {
        let Some(mut binary) = common::compiler::object(
            "declared-floats-read",
            &["--target=i386-linux-gnu", "-mno-sse", "-g", level],
            &source,
        ) else {
            continue;
        };
        for (name, _) in conventions {
            let mut printed = |name: &str| {
                let address = binary.find(name).expect("the function").addr;
                binary
                    .decompile(address, None)
                    .expect("the function decompiles")
            };
            let code = printed(name);
            let code = body(&code);
            assert!(
                code.contains(&format!(" {name}(int a, float x, double y, int b)")),
                "{level}\n{code}"
            );
            for read in ["a", "x", "y", "b"] {
                let text = code.split_once('{').expect("a body").1;
                let mut words = text.split(|at: char| !at.is_alphanumeric() && at != '_');
                assert!(words.any(|word| word == read), "{level} {read}\n{code}");
            }
            for fault in ["unsupported", "undefined", "vlk_entry", "union"] {
                assert!(!code.contains(fault), "{level}\n{code}");
            }
            let code = printed(&format!("call_{name}"));
            let code = body(&code);
            let call = code
                .lines()
                .find(|line| line.contains(&format!(" {name}(a, ")))
                .unwrap_or_else(|| panic!("{level}\n{code}"));
            assert!(call.contains(", b)"), "{level}\n{code}");
        }
    }
}

/// What the code reads of the unit's own words is read there, not made up.
#[test]
fn the_words_of_the_x87_unit_are_read_from_it() {
    let source = "unsigned short status(void) { unsigned short w; __asm__(\"fnstsw %0\" : \"=a\"(w)); return w; }\n\
                  unsigned short control(void) { unsigned short w; __asm__(\"fnstcw %0\" : \"=m\"(w)); return w; }\n\
                  int single(void) { unsigned short w; __asm__(\"fnstcw %0\" : \"=m\"(w)); return (w & 0x300) == 0; }\n";
    let Some(mut binary) = common::compiler::object(
        "words-x87-unit",
        &["--target=i386-linux-gnu", "-mno-sse", "-O2"],
        source,
    ) else {
        return;
    };
    for (name, instruction) in [
        ("status", "fnstsw"),
        ("control", "fnstcw"),
        ("single", "fnstcw"),
    ] {
        let address = binary.find(name).expect("the function").addr;
        let code = binary
            .decompile(address, None)
            .expect("the function decompiles");
        assert!(
            code.contains(&format!("__asm__ volatile (\"{instruction} %0\"")),
            "{code}"
        );
        assert!(!code.contains("undefined"), "{code}");
    }
}
