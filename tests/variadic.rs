mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use vlk::service::Binary;

const SOURCE: &str = r#"
int sum(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int total = 0;
    for (int i = 0; i < count; ++i) total += __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return total;
}
"#;

#[test]
fn integer_lists_recompile_across_target_abis() {
    integer_lists_recompile(
        "variadic-tests",
        Path::new("clang"),
        &[
            ("sysv", "x86_64-unknown-linux-gnu", "-O0"),
            ("aapcs", "aarch64-unknown-linux-gnu", "-O0"),
            ("apple", "arm64-apple-macos11", "-O0"),
        ],
    );
}

fn integer_lists_recompile(directory: &str, compiler: &Path, targets: &[(&str, &str, &str)]) {
    let dir = common::root().join("target").join(directory);
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    fs::write(&source, SOURCE).expect("the generated test files must be writable");
    for &(name, target, optimization) in targets {
        let object = dir.join(format!("{name}.o"));
        let output = Command::new(compiler)
            .args(["-target", target, optimization, "-g", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .expect("the test compiler must be executable");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).expect("the compiled fixture must be readable");
        let address = binary
            .find("sum")
            .or_else(|_| binary.find("_sum"))
            .expect("the compiled fixture must contain the requested function")
            .addr;
        let summary = binary
            .summary(address, None)
            .expect("variadic function summary");
        assert_eq!(summary["signature"]["variadic"], true, "{name}: {summary}");
        assert_eq!(
            summary["signature"]["parameterCount"], 1,
            "{name}: {summary}"
        );
        let code = binary
            .decompile(address, None, None)
            .expect("the compiled fixture must support decompilation");
        fs::write(dir.join(format!("{name}.c")), &code)
            .expect("the generated test files must be writable");
        assert!(code.contains("va_start("), "{name}: {code}");
        assert!(code.contains("va_arg("), "{name}: {code}");
        assert!(code.contains("va_end("), "{name}: {code}");
        assert!(!code.contains("vlk_entry_stack_pointer"), "{name}: {code}");
        let driver = format!(
            r#"
#include <stdint.h>
#include <stdbool.h>
{code}
#define sum expected
{SOURCE}
#undef sum
int main(void) {{
    for (int count = -1; count <= 12; ++count) {{
        int a = sum(count, (char)-7, (short)12, -21, 33, -45, 57, -69, 81, -93, 105, -117, 129);
        int b = expected(count, (char)-7, (short)12, -21, 33, -45, 57, -69, 81, -93, 105, -117, 129);
        if (a != b) return 1;
    }}
    if (sum(8, 2147483647, 1, 2147483647, 1, -1, -1, 2147483647, 1)
        != expected(8, 2147483647, 1, 2147483647, 1, -1, -1, 2147483647, 1)) return 2;
    return 0;
}}
"#
        );
        let driver_path = dir.join(format!("{name}-driver.c"));
        fs::write(&driver_path, driver).expect("the generated test files must be writable");
        for level in ["-O0", "-O2"] {
            let executable = dir.join(format!("{name}{level}"));
            let output = Command::new("clang")
                .args([
                    level,
                    "-fwrapv",
                    "-fno-strict-aliasing",
                    "-Werror=implicit-function-declaration",
                ])
                .arg(&driver_path)
                .arg("-o")
                .arg(&executable)
                .output()
                .expect("the test compiler must be executable");
            assert!(
                output.status.success(),
                "{name}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                Command::new(executable)
                    .status()
                    .expect("the compiled test program must be executable")
                    .success(),
                "{name} {level}"
            );
        }
    }
}

#[test]
fn metrics_lists_use_stdarg() {
    for fixture in [
        "calls.x86_64.O0.debug.elf",
        "calls.aarch64.O0.debug.elf",
        "calls.aarch64.O2.debug.elf",
    ] {
        let mut binary =
            Binary::open(&common::fixtures_dir().join("metrics").join(fixture)).unwrap();
        let address = binary.find("sum_varargs").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("va_arg("), "{fixture}: {code}");
    }
}

#[test]
fn uncertain_integer_layouts_keep_the_original_accesses() {
    use vlk::ir::{BinOp, Expr, Stmt};
    use vlk::target::Format;
    let mut binary =
        Binary::open(&common::fixtures_dir().join("metrics/calls.x86_64.O0.debug.elf")).unwrap();
    let address = binary.find("sum_varargs").unwrap().addr;
    let original = binary.analysis(address, None).unwrap().ir.clone();
    let symbols = vlk::render::callee_names(binary.program());
    for mutation in 0..9 {
        let mut ir = original.clone();
        let mut symbols = vlk::render::Symbols {
            target_format: symbols.target_format,
            ..Default::default()
        };
        match mutation {
            0 => symbols.target_format = None,
            1 => symbols.target_format = Some(Format::Pe),
            2 => {
                let mut changed = false;
                for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let Stmt::Brif {
                        rhs: Expr::Const(limit),
                        ..
                    } = stmt
                        && *limit == 40
                    {
                        *limit = 48;
                        changed = true;
                    }
                }
                assert!(changed);
            }
            3 => {
                let mut changed = false;
                for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let Stmt::Store {
                        value:
                            Expr::Bin {
                                op: BinOp::Add,
                                rhs,
                                ..
                            },
                        width: 8,
                        ..
                    } = stmt
                        && matches!(rhs.as_ref(), Expr::Const(8))
                    {
                        **rhs = Expr::Const(16);
                        changed = true;
                    }
                }
                assert!(changed);
            }
            4 => {
                let mut changed = false;
                for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let Stmt::Store {
                        value: Expr::Const(offset),
                        width: 4,
                        ..
                    } = stmt
                        && *offset == 8
                    {
                        *offset = 16;
                        changed = true;
                    }
                }
                assert!(changed);
            }
            5 => {
                let mut changed = false;
                for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let Stmt::Br {
                        target: Some(target),
                        ..
                    } = stmt
                    {
                        *target = u64::MAX;
                        changed = true;
                        break;
                    }
                }
                assert!(changed);
            }
            6 => {
                let mut changed = false;
                for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let Stmt::Brif {
                        lhs: Expr::Bin { lhs, .. },
                        rhs: Expr::Const(40),
                        ..
                    } = stmt
                        && let Expr::Reg { width, .. } = lhs.as_mut()
                    {
                        *width = 16;
                        changed = true;
                    }
                }
                assert!(changed);
            }
            7 => {
                symbols.reserved_names.insert("va_arg".to_owned());
            }
            _ => {
                let Some(Stmt::Ret { value, .. }) = ir
                    .blocks
                    .last_mut()
                    .and_then(|block| block.stmts.last_mut())
                else {
                    panic!("return statement");
                };
                *value = Expr::reg(u16::MAX, 64);
            }
        }
        let code = vlk::render::render(&ir, &[], &symbols, &[]);
        assert!(!code.contains("va_arg("), "mutation {mutation}: {code}");
        assert!(!code.contains("va_start("), "mutation {mutation}: {code}");
        assert!(
            code.contains("vlk_entry_stack_pointer"),
            "mutation {mutation}: {code}"
        );
    }
}

#[test]
fn wider_and_aligned_arguments_do_not_trigger_partial_recovery() {
    let dir = common::root().join("target/variadic-layout-tests");
    fs::create_dir_all(&dir).unwrap();
    let source = dir.join("input.c");
    fs::write(
        &source,
        r#"
long long aligned_values(int count, ...) {
    __builtin_va_list ap;
    __builtin_va_start(ap, count);
    __int128 total = __builtin_va_arg(ap, int);
    for (int i = 0; i < count; ++i) total += __builtin_va_arg(ap, __int128);
    total += __builtin_va_arg(ap, int);
    __builtin_va_end(ap);
    return (long long)total;
}
unsigned long long widened_values(int count, ...) {
    __builtin_va_list ap;
    __builtin_va_start(ap, count);
    unsigned long long total = 0;
    for (int i = 0; i < count; ++i) total += __builtin_va_arg(ap, unsigned int);
    __builtin_va_end(ap);
    return total;
}

"#,
    )
    .unwrap();
    for (name, target, optimization) in [
        ("sysv", "x86_64-unknown-linux-gnu", "-O0"),
        ("aapcs", "aarch64-unknown-linux-gnu", "-O0"),
        ("aapcs-o2", "aarch64-unknown-linux-gnu", "-O2"),
        ("apple", "arm64-apple-macos11", "-O0"),
    ] {
        let object = dir.join(format!("{name}.o"));
        let output = Command::new("clang")
            .args(["-target", target, optimization, "-g", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).unwrap();
        if optimization == "-O2" {
            let widened = binary
                .find("widened_values")
                .or_else(|_| binary.find("_widened_values"))
                .unwrap()
                .addr;
            let code = binary.decompile(widened, None, None).unwrap();
            assert!(!code.contains("va_arg("), "{name}: {code}");
            assert!(!code.contains("va_start("), "{name}: {code}");
        }
        let address = binary
            .find("aligned_values")
            .or_else(|_| binary.find("_aligned_values"))
            .unwrap()
            .addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(!code.contains("va_arg("), "{name}: {code}");
        assert!(!code.contains("va_start("), "{name}: {code}");
    }
}

#[test]
fn apple_lists_require_all_named_parameters() {
    let dir = common::root().join("target/variadic-named-tests");
    fs::create_dir_all(&dir).unwrap();
    let source = dir.join("input.c");
    fs::write(
        &source,
        r#"
int skipped(int count, int unused, ...) {
    __builtin_va_list ap;
    __builtin_va_start(ap, unused);
    int total = 0;
    for (int i = 0; i < count; ++i) total += __builtin_va_arg(ap, int);
    __builtin_va_end(ap);
    return total;
}
"#,
    )
    .unwrap();
    let object = dir.join("input.o");
    let output = Command::new("clang")
        .args(["-target", "arm64-apple-macos11", "-O2", "-g", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("_skipped").unwrap().addr;
    let ir = binary.analysis(address, None).unwrap().ir.clone();
    let symbols = vlk::render::callee_names(binary.program());
    assert_eq!(symbols.variadic_functions.get(&address), Some(&2));
    assert_eq!(ir.params.len(), 1);
    let code = binary.decompile(address, None, None).unwrap();
    assert!(!code.contains("va_start("), "{code}");
    assert!(!code.contains("va_arg("), "{code}");
}

#[test]
fn eight_byte_integer_arguments_keep_their_width_and_stack_alignment() {
    wide_lists_recompile(
        "variadic-wide-tests",
        Path::new("clang"),
        &[
            ("sysv", "x86_64-unknown-linux-gnu"),
            ("aapcs", "aarch64-unknown-linux-gnu"),
            ("apple", "arm64-apple-macos11"),
        ],
    );
}

fn wide_lists_recompile(directory: &str, compiler: &Path, targets: &[(&str, &str)]) {
    let dir = common::root().join("target").join(directory);
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    let text = SOURCE
        .replace("int sum(", "long long sum(")
        .replace("int total =", "long long total =")
        .replace("va_arg(args, int)", "va_arg(args, long long)");
    fs::write(&source, &text).expect("the generated test files must be writable");
    for &(name, target) in targets {
        let object = dir.join(format!("{name}.o"));
        let output = Command::new(compiler)
            .args(["-target", target, "-O0", "-g", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .expect("the test compiler must be executable");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).expect("the compiled fixture must be readable");
        let address = binary
            .find("sum")
            .or_else(|_| binary.find("_sum"))
            .expect("the compiled fixture must contain the requested function")
            .addr;
        let code = binary
            .decompile(address, None, None)
            .expect("the compiled fixture must support decompilation");
        assert!(
            code.contains("va_arg(varargs, long long)"),
            "{name}: {code}"
        );
        let driver = format!(
            r#"
#include <stdint.h>
{code}
#define sum expected
{text}
#undef sum
int main(void) {{
    for (int count = 0; count <= 12; ++count) {{
        long long a = sum(count, -0x123456789LL, 0x234567890LL, -3LL, 4LL, -5LL, 6LL, -7LL, 8LL, -9LL, 10LL, -11LL, 0x345678901LL);
        long long b = expected(count, -0x123456789LL, 0x234567890LL, -3LL, 4LL, -5LL, 6LL, -7LL, 8LL, -9LL, 10LL, -11LL, 0x345678901LL);
        if (a != b) return 1;
    }}
    return 0;
}}
"#
        );
        let driver_path = dir.join(format!("{name}.c"));
        fs::write(&driver_path, driver).expect("the generated test files must be writable");
        for level in ["-O0", "-O2"] {
            let executable = dir.join(format!("{name}{level}"));
            let output = Command::new("clang")
                .args([
                    level,
                    "-fwrapv",
                    "-fno-strict-aliasing",
                    "-Werror=implicit-function-declaration",
                ])
                .arg(&driver_path)
                .arg("-o")
                .arg(&executable)
                .output()
                .expect("the test compiler must be executable");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                Command::new(executable)
                    .status()
                    .expect("the compiled test program must be executable")
                    .success(),
                "{name} {level}"
            );
        }
    }
}

#[test]
fn promoted_floating_arguments_use_the_floating_register_state() {
    floating_lists_recompile(
        "variadic-float-tests",
        Path::new("clang"),
        "0",
        &[
            ("sysv", "x86_64-unknown-linux-gnu"),
            ("aapcs", "aarch64-unknown-linux-gnu"),
            ("apple", "arm64-apple-macos11"),
        ],
    );
}

/// Recompiles a sum of doubles that starts from `initial`.
fn floating_lists_recompile(
    directory: &str,
    compiler: &Path,
    initial: &str,
    targets: &[(&str, &str)],
) {
    let dir = common::root().join("target").join(directory);
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    let text = SOURCE
        .replace("int sum(", "double sum(")
        .replace("int total = 0", &format!("double total = {initial}"))
        .replace("va_arg(args, int)", "va_arg(args, double)");
    fs::write(&source, &text).expect("the generated test files must be writable");
    for &(name, target) in targets {
        let object = dir.join(format!("{name}.o"));
        let output = Command::new(compiler)
            .args(["-target", target, "-O0", "-g", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .expect("the test compiler must be executable");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut binary = Binary::open(&object).expect("the compiled fixture must be readable");
        let address = binary
            .find("sum")
            .or_else(|_| binary.find("_sum"))
            .expect("the compiled fixture must contain the requested function")
            .addr;
        let code = binary
            .decompile(address, None, None)
            .expect("the compiled fixture must support decompilation");
        fs::write(dir.join(format!("{name}-output.c")), &code)
            .expect("the generated test files must be writable");
        assert!(code.contains("va_arg(varargs, double)"), "{name}: {code}");
        let driver = format!(
            r#"
#include <stdint.h>
{code}
#define sum expected
{text}
#undef sum
int main(void) {{
    for (int count = -1; count <= 12; ++count) {{
        double a = sum(count, (float)1.25, -2.5, 3.75, -4.0, 5.25, -6.5, 7.75, -8.0, 9.25, -10.5, 11.75, -12.0);
        double b = expected(count, (float)1.25, -2.5, 3.75, -4.0, 5.25, -6.5, 7.75, -8.0, 9.25, -10.5, 11.75, -12.0);
        if (a != b) return 1;
    }}
    return 0;
}}
"#
        );
        let driver_path = dir.join(format!("{name}-driver.c"));
        fs::write(&driver_path, driver).expect("the generated test files must be writable");
        for level in ["-O0", "-O2"] {
            let executable = dir.join(format!("{name}{level}"));
            let output = Command::new("clang")
                .args([
                    level,
                    "-fwrapv",
                    "-fno-strict-aliasing",
                    "-Werror=implicit-function-declaration",
                ])
                .arg(&driver_path)
                .arg("-o")
                .arg(&executable)
                .output()
                .expect("the test compiler must be executable");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                Command::new(executable)
                    .status()
                    .expect("the compiled test program must be executable")
                    .success(),
                "{name} {level}"
            );
        }
    }
}

#[test]
fn optimized_integer_loops_require_exact_offset_and_stack_updates() {
    use vlk::ir::{Cond, Expr, Stmt};
    let mut binary =
        Binary::open(&common::fixtures_dir().join("metrics/calls.aarch64.O2.debug.elf")).unwrap();
    let address = binary.find("sum_varargs").unwrap().addr;
    let original = binary.analysis(address, None).unwrap().ir.clone();
    let symbols = vlk::render::callee_names(binary.program());
    assert!(vlk::render::render(&original, &[], &symbols, &[]).contains("va_arg("));
    for mutation in 0..9 {
        let mut ir = original.clone();
        let exit_target = ir.blocks[9].start;
        match mutation {
            0 => {
                let Stmt::Assign {
                    value: Expr::Load { width, .. },
                    ..
                } = &mut ir.blocks[1].stmts[3]
                else {
                    panic!("offset load")
                };
                *width = 8;
            }
            1 => {
                let Stmt::Assign { value, .. } = &mut ir.blocks[2].stmts[0] else {
                    panic!("stack copy")
                };
                *value = Expr::Const(0);
            }
            2 => {
                let Stmt::Brif { rhs, .. } = &mut ir.blocks[4].stmts[0] else {
                    panic!("sign test")
                };
                *rhs = Expr::Const(1);
            }
            3 => {
                let Stmt::Assign { value, .. } = &mut ir.blocks[5].stmts[0] else {
                    panic!("exhausted offset")
                };
                *value = Expr::Const(8);
            }
            4 => {
                let Stmt::Assign {
                    value: Expr::Bin { rhs, .. },
                    ..
                } = &mut ir.blocks[6].stmts[0]
                else {
                    panic!("offset step")
                };
                **rhs = Expr::Const(16);
            }
            5 => {
                let Stmt::Brif { rhs, .. } = &mut ir.blocks[6].stmts[2] else {
                    panic!("register limit")
                };
                *rhs = Expr::Const(0xffff_fff0);
            }
            6 => {
                let Stmt::Assign {
                    value: Expr::Bin { rhs, .. },
                    ..
                } = &mut ir.blocks[7].stmts[0]
                else {
                    panic!("stack step")
                };
                **rhs = Expr::Const(16);
            }
            7 => {
                let Stmt::Br { target, .. } = &mut ir.blocks[7].stmts[2] else {
                    panic!("stack edge")
                };
                *target = Some(exit_target);
            }
            _ => {
                let Stmt::Assign { value, .. } = &mut ir.blocks[3].stmts[2] else {
                    panic!("argument use")
                };
                *value = Expr::Select {
                    cond: Cond::Eq,
                    lhs: Box::new(Expr::Const(0)),
                    rhs: Box::new(Expr::Const(1)),
                    then: Box::new(value.clone()),
                    els: Box::new(Expr::Const(0)),
                };
            }
        }
        let code = vlk::render::render(&ir, &[], &symbols, &[]);
        assert!(!code.contains("va_arg("), "mutation {mutation}: {code}");
        assert!(!code.contains("va_start("), "mutation {mutation}: {code}");
        assert!(
            code.contains("vlk_entry_stack_pointer"),
            "mutation {mutation}: {code}"
        );
    }
}
#[test]
fn optimized_integer_lists_recompile() {
    integer_lists_recompile(
        "variadic-optimized-tests",
        Path::new("clang"),
        &[("aapcs-o2", "aarch64-unknown-linux-gnu", "-O2")],
    );
}

/// `VLK_TEST_CC`, or clang, when it builds `PowerPC` objects; the tests that
/// need one are skipped without it.
fn powerpc_compiler(directory: &str) -> Option<PathBuf> {
    let compiler =
        std::env::var_os("VLK_TEST_CC").map_or_else(|| PathBuf::from("clang"), PathBuf::from);
    let dir = common::root().join("target").join(directory);
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("probe.c");
    fs::write(&source, SOURCE).expect("the generated test files must be writable");
    let built = Command::new(&compiler)
        .args(["-target", "powerpc-unknown-linux-gnu", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(dir.join("probe.o"))
        .output()
        .is_ok_and(|output| output.status.success());
    if !built {
        eprintln!("skipped: {} builds no PowerPC objects", compiler.display());
    }
    built.then_some(compiler)
}

const POWERPC_TARGETS: [(&str, &str); 2] = [
    ("powerpc", "powerpc-unknown-linux-gnu"),
    ("elfv2", "powerpc64le-unknown-linux-gnu"),
];

#[test]
fn powerpc_lists_recompile() {
    let Some(compiler) = powerpc_compiler("variadic-powerpc-tests") else {
        return;
    };
    let integers: Vec<_> = POWERPC_TARGETS
        .iter()
        .map(|(name, target)| (*name, *target, "-O0"))
        .collect();
    integer_lists_recompile("variadic-powerpc-tests", &compiler, &integers);
    // An object leaves the 64-bit constant pool unrelocated; a zero computed
    // from the count needs none.
    floating_lists_recompile(
        "variadic-powerpc-float-tests",
        &compiler,
        "count - count",
        &POWERPC_TARGETS,
    );
    wide_lists_recompile(
        "variadic-powerpc-wide-tests",
        &compiler,
        &POWERPC_TARGETS[1..],
    );
    // On the 32-bit machine a 64-bit integer takes an aligned pair of
    // registers, which the recovery does not follow: the accesses stay.
    let dir = common::root().join("target/variadic-powerpc-pair-tests");
    fs::create_dir_all(&dir).unwrap();
    let source = dir.join("input.c");
    fs::write(
        &source,
        SOURCE
            .replace("int sum(", "long long sum(")
            .replace("int total =", "long long total =")
            .replace("va_arg(args, int)", "va_arg(args, long long)"),
    )
    .unwrap();
    let object = dir.join("input.o");
    let output = Command::new(&compiler)
        .args(["-target", POWERPC_TARGETS[0].1, "-O0", "-g", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("sum").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(!code.contains("va_arg("), "{code}");
    assert!(!code.contains("va_start("), "{code}");
}

#[test]
fn powerpc_fixture_lists_use_stdarg() {
    for fixture in ["powerpc/calls.O0.elf", "powerpc64/calls.O0.elf"] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let address = binary.find("sum_varargs").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(
            code.contains("va_start(varargs, count);"),
            "{fixture}: {code}"
        );
        assert!(code.contains("va_arg(varargs, int)"), "{fixture}: {code}");
        assert!(
            !code.contains("vlk_entry_stack_pointer"),
            "{fixture}: {code}"
        );
    }
}

/// Each change to the list protocol of the 32-bit `PowerPC` function, its
/// initial counts, overflow and save area addresses, register limit, save
/// scale, exhausted count or overflow step, keeps the original accesses.
#[test]
fn uncertain_powerpc_layouts_keep_the_original_accesses() {
    use vlk::ir::{BinOp, Expr, Stmt};
    fn shifts(expr: &mut Expr, found: &mut bool) {
        match expr {
            Expr::Bin { op, lhs, rhs } => {
                if *op == BinOp::Shl && **rhs == Expr::Const(2) {
                    **rhs = Expr::Const(3);
                    *found = true;
                }
                shifts(lhs, found);
                shifts(rhs, found);
            }
            Expr::SignExtend { value, .. } | Expr::Load { addr: value, .. } => {
                shifts(value, found);
            }
            _ => {}
        }
    }
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc/calls.O0.elf")).unwrap();
    let address = binary.find("sum_varargs").unwrap().addr;
    let original = binary.analysis(address, None).unwrap().ir.clone();
    let symbols = vlk::render::callee_names(binary.program());
    assert!(vlk::render::render(&original, &[], &symbols, &[]).contains("va_arg("));
    let sp = vlk::arch::stack_pointer(original.isa);
    let frame = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::Const(offset as u64));
    for mutation in 0..9 {
        let mut ir = original.clone();
        let mut changed = false;
        for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            match (mutation, stmt) {
                (
                    0,
                    Stmt::Store {
                        value: Expr::Const(count @ 1),
                        width: 1,
                        ..
                    },
                )
                | (
                    1,
                    Stmt::Store {
                        value: Expr::Const(count @ 0),
                        width: 1,
                        ..
                    },
                )
                | (
                    5,
                    Stmt::Store {
                        value: Expr::Const(count @ 8),
                        width: 1,
                        ..
                    },
                ) => {
                    *count = if *count == 8 { 7 } else { *count + 1 };
                    changed = true;
                }
                (
                    2,
                    Stmt::Store {
                        value, width: 4, ..
                    },
                ) if *value == frame(8) => {
                    *value = frame(12);
                    changed = true;
                }
                (
                    3,
                    Stmt::Brif {
                        lhs: Expr::Select { rhs, .. },
                        ..
                    },
                ) if **rhs == Expr::Const(7) => {
                    **rhs = Expr::Const(6);
                    changed = true;
                }
                (4, stmt) => {
                    for operand in stmt.operands_mut() {
                        shifts(operand, &mut changed);
                    }
                }
                (
                    6,
                    Stmt::Store {
                        value:
                            Expr::Bin {
                                op: BinOp::Add,
                                rhs,
                                ..
                            },
                        width: 4,
                        ..
                    },
                ) if **rhs == Expr::Const(4) => {
                    **rhs = Expr::Const(8);
                    changed = true;
                }
                (
                    7,
                    Stmt::Store {
                        value, width: 4, ..
                    },
                ) if *value == frame(-0x80) => {
                    *value = frame(-0x7c);
                    changed = true;
                }
                _ => {}
            }
        }
        if mutation == 8 {
            ir.big_endian = false;
            changed = true;
        }
        assert!(changed, "mutation {mutation}");
        let code = vlk::render::render(&ir, &[], &symbols, &[]);
        assert!(!code.contains("va_arg("), "mutation {mutation}: {code}");
        assert!(!code.contains("va_start("), "mutation {mutation}: {code}");
    }
}
