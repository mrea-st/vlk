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
    let registers = &[7, 6][..op.arity()];
    let args = registers
        .iter()
        .map(|index| Expr::reg(*index, 64))
        .collect();
    let value = Expr::apply(op, args);
    let mut ir = FunctionIr::single_block(Isa::X86_64, vec![Stmt::Ret { value, at: None }]);
    ir.name = Some(name.to_owned());
    ir.ret_type = CType::Named(ret.to_owned());
    ir.params = registers
        .iter()
        .enumerate()
        .map(|(position, index)| Param {
            index: *index,
            name: format!("a{position}"),
            ty: CType::U64,
        })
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
        let call = if op.arity() == 2 {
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
        check(
            Operation::ExtendSignificand(precision),
            &format!("significand_of_{ty}"),
            "uint64_t",
            narrow(),
        );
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
    let directory = common::root().join("target/x87");
    std::fs::create_dir_all(&directory).expect("a directory for the program");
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
    let dir = common::root().join("target/x87");
    std::fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let input = dir.join(format!("returned-{target}{level}.c"));
    let object = input.with_extension("o");
    common::compiler::compile_file(
        std::process::Command::new("clang")
            .args([&format!("--target={target}"), level, "-g", "-c"])
            .arg(&input)
            .arg("-o")
            .arg(&object),
        &input,
        source,
    );
    let binary = std::cell::RefCell::new(
        vlk::service::Binary::open(&object).expect("the compiled object must be readable"),
    );
    move |name| {
        let mut binary = binary.borrow_mut();
        let address = binary.find(name).expect("the function").addr;
        let code = binary
            .decompile(address, None, None)
            .expect("the function decompiles");
        let body = code.rsplit("/* end vlk prelude */").next();
        body.expect("the code after the prelude").to_owned()
    }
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
    assert!(printed.contains(" - b;"), "{printed}");
}

#[test]
fn a_float_from_an_unknown_callee_is_marked() {
    let printed = returned("i386-linux-gnu", "-O2")("unknown");
    assert!(
        printed.contains("unsupported: x87 result of the call"),
        "{printed}"
    );
}
