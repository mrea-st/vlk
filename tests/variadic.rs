use crate::common;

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
                .arg("-lm")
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
            assert!(
                code.contains("va_arg(varargs, unsigned int)"),
                "{name}: {code}"
            );
            widened_values_recompile(&dir, name, &code);
        }
        let address = binary
            .find("aligned_values")
            .or_else(|_| binary.find("_aligned_values"))
            .unwrap()
            .addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(!code.contains("va_arg("), "{name}: {code}");
        // Where a list is a pointer, the reads go through it as they are.
        assert_eq!(
            code.contains("va_start("),
            name == "apple",
            "{name}: {code}"
        );
    }
}

/// Compiles the printed `widened_values` for the host and compares its sums
/// with the source's, for arguments with the high bit set.
fn widened_values_recompile(dir: &Path, name: &str, code: &str) {
    let driver = format!(
        r#"
#include <stdint.h>
#include <stdbool.h>
{code}
unsigned long long expected(int count, ...) {{
    __builtin_va_list ap;
    __builtin_va_start(ap, count);
    unsigned long long total = 0;
    for (int i = 0; i < count; ++i) total += __builtin_va_arg(ap, unsigned int);
    __builtin_va_end(ap);
    return total;
}}
int main(void) {{
    for (int count = 0; count <= 10; ++count) {{
        unsigned long long a = widened_values(count, 0x80000000u, 0xffffffffu, 1u, 0x80000001u,
            0xfffffffeu, 2u, 0xc0000000u, 3u, 0xffffffffu, 0x80000000u);
        unsigned long long b = expected(count, 0x80000000u, 0xffffffffu, 1u, 0x80000001u,
            0xfffffffeu, 2u, 0xc0000000u, 3u, 0xffffffffu, 0x80000000u);
        if (a != b) return 1;
    }}
    return 0;
}}
"#
    );
    let driver_path = dir.join(format!("{name}-widened-driver.c"));
    fs::write(&driver_path, driver).expect("the generated test files must be writable");
    let executable = dir.join(format!("{name}-widened"));
    let output = Command::new("clang")
        .args(["-O0", "-fwrapv", "-fno-strict-aliasing"])
        .arg(&driver_path)
        .arg("-lm")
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
        Command::new(&executable)
            .status()
            .expect("the compiled test program must be executable")
            .success(),
        "{name}: {code}"
    );
}

#[test]
fn apple_lists_start_after_all_named_parameters() {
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
    // The debug information names the parameter the code never reads, so
    // a list may only start past it.
    assert_eq!(ir.params.len(), 2);
    let code = binary.decompile(address, None, None).unwrap();
    assert!(
        code.contains("int skipped(int count, int unused, ...)"),
        "{code}"
    );
    assert!(
        !code.contains("va_start(") || code.contains("va_start(varargs, unused)"),
        "{code}"
    );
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
        "-O0",
    );
}

fn wide_lists_recompile(directory: &str, compiler: &Path, targets: &[(&str, &str)], level: &str) {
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
            .args(["-target", target, level, "-g", "-c"])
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
                .arg("-lm")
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
        "double",
        "0",
        &[
            ("sysv", "x86_64-unknown-linux-gnu"),
            ("aapcs", "aarch64-unknown-linux-gnu"),
            ("apple", "arm64-apple-macos11"),
        ],
        "-O0",
    );
}

/// Recompiles a sum of doubles that starts from `initial` and is returned
/// as `result`.
fn floating_lists_recompile(
    directory: &str,
    compiler: &Path,
    result: &str,
    initial: &str,
    targets: &[(&str, &str)],
    level: &str,
) {
    let dir = common::root().join("target").join(directory);
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    let text = SOURCE
        .replace("int sum(", &format!("{result} sum("))
        .replace("int total = 0", &format!("double total = {initial}"))
        .replace("va_arg(args, int)", "va_arg(args, double)");
    fs::write(&source, &text).expect("the generated test files must be writable");
    for &(name, target) in targets {
        let object = dir.join(format!("{name}.o"));
        // Compilers differ in whether code for the soft-float convention
        // uses float instructions; this case reads the doubles with them.
        let fpu: &[&str] = if target.ends_with("gnueabi") {
            &["-mfloat-abi=softfp", "-mfpu=vfpv3-d16"]
        } else {
            &[]
        };
        let output = Command::new(compiler)
            .args(["-target", target, level, "-g", "-c"])
            .args(fpu)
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
                .arg("-lm")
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

/// A compiler that builds objects for `target`. One chosen by `VLK_TEST_CC`
/// or installed for its targets has to; a test is reported as skipped where
/// only the system's compiler is there and builds none.
fn cross_compiler(directory: &str, target: &str) -> Option<PathBuf> {
    let (compiler, promised) = common::compiler::cross();
    let dir = common::root().join("target").join(directory);
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("probe.c");
    fs::write(&source, SOURCE).expect("the generated test files must be writable");
    let output = Command::new(&compiler)
        .args(["-target", target, "-c"])
        .arg(&source)
        .arg("-o")
        .arg(dir.join("probe.o"))
        .output();
    if output.as_ref().is_ok_and(|output| output.status.success()) {
        return Some(compiler);
    }
    let reason = format!(
        "{directory}: {} builds no {target} objects",
        compiler.display()
    );
    assert!(!promised, "{reason}: {output:?}");
    vlk_base::skip_test(reason);
    None
}

const POWERPC_TARGETS: [(&str, &str); 2] = [
    ("powerpc", "powerpc-unknown-linux-gnu"),
    ("elfv2", "powerpc64le-unknown-linux-gnu"),
];

#[test]
fn powerpc_lists_recompile() {
    let Some(compiler) = cross_compiler("variadic-powerpc-tests", POWERPC_TARGETS[0].1) else {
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
        "double",
        "count - count",
        &POWERPC_TARGETS,
        "-O0",
    );
    wide_lists_recompile(
        "variadic-powerpc-wide-tests",
        &compiler,
        &POWERPC_TARGETS[1..],
        "-O0",
    );
}

/// A 64-bit integer that a 32-bit machine passes in an aligned pair of
/// registers or words is left to the original accesses.
fn wide_pairs_keep_their_accesses(directory: &str, compiler: &Path, target: &str) {
    let dir = common::root().join("target").join(directory);
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    fs::write(
        &source,
        SOURCE
            .replace("int sum(", "long long sum(")
            .replace("int total =", "long long total =")
            .replace("va_arg(args, int)", "va_arg(args, long long)"),
    )
    .expect("the generated test files must be writable");
    let object = dir.join(format!("{target}.o"));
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
        .expect("the compiled fixture must contain the requested function")
        .addr;
    let code = binary
        .decompile(address, None, None)
        .expect("the compiled fixture must support decompilation");
    assert!(!code.contains("va_arg("), "{target}: {code}");
    // They go through the list, which is a pointer on these targets.
    assert!(code.contains("va_start("), "{target}: {code}");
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

/// Targets whose list is a pointer into the saved argument registers, which
/// the arguments on the stack follow.
const POINTER_TARGETS: [(&str, &str); 8] = [
    ("mips64el", "mips64el-unknown-linux-gnuabi64"),
    ("mips64", "mips64-unknown-linux-gnuabi64"),
    ("riscv64", "riscv64-unknown-linux-gnu"),
    ("riscv32", "riscv32-unknown-linux-gnu"),
    ("mipsel", "mipsel-unknown-linux-gnu"),
    ("mips", "mips-unknown-linux-gnu"),
    ("arm", "armv7-unknown-linux-gnueabihf"),
    ("thumb", "thumbv7-unknown-linux-gnueabi"),
];

#[test]
fn pointer_lists_recompile() {
    let targets: Vec<_> = POINTER_TARGETS
        .into_iter()
        .filter(|(_, target)| cross_compiler("variadic-pointer-probe", target).is_some())
        .collect();
    let Some(compiler) = targets
        .first()
        .and_then(|(_, target)| cross_compiler("variadic-pointer-probe", target))
    else {
        return;
    };
    let integers: Vec<_> = targets
        .iter()
        .map(|(name, target)| (*name, *target, "-O0"))
        .collect();
    integer_lists_recompile("variadic-pointer-tests", &compiler, &integers);
    // A double returned on 32-bit Arm is not followed; one read and
    // converted is.
    let (arm, others): (Vec<_>, Vec<_>) = targets
        .iter()
        .partition(|(_, target)| target.starts_with("arm") || target.starts_with("thumb"));
    // Optimized, the list is walked with a pointer the loop keeps, which
    // becomes a count of the arguments taken.
    let optimized: Vec<_> = others
        .iter()
        .map(|(name, target)| (*name, *target, "-O2"))
        .collect();
    integer_lists_recompile("variadic-pointer-optimized-tests", &compiler, &optimized);
    floating_lists_recompile(
        "variadic-pointer-float-tests",
        &compiler,
        "double",
        "count - count",
        &others,
        "-O0",
    );
    floating_lists_recompile(
        "variadic-pointer-arm-float-tests",
        &compiler,
        "int",
        "count - count",
        &arm,
        "-O0",
    );
    let (wide, narrow): (Vec<_>, Vec<_>) = targets
        .iter()
        .partition(|(_, target)| target.contains("64"));
    wide_lists_recompile("variadic-pointer-wide-tests", &compiler, &wide, "-O0");
    // A 64-bit machine takes each double and long long from one slot, also
    // in an optimized loop.
    floating_lists_recompile(
        "variadic-pointer-optimized-float-tests",
        &compiler,
        "double",
        "count - count",
        &wide,
        "-O2",
    );
    wide_lists_recompile(
        "variadic-pointer-optimized-wide-tests",
        &compiler,
        &wide,
        "-O2",
    );
    for (_, target) in narrow {
        wide_pairs_keep_their_accesses("variadic-pointer-pair-tests", &compiler, target);
    }
}

#[test]
fn pointer_fixture_lists_use_stdarg() {
    for fixture in [
        "mips64/calls.O0.elf",
        "mips64be/calls.O0.elf",
        "riscv64/calls.O0.elf",
        "riscv32/calls.O0.elf",
        "mips32/calls.O0.elf",
        "mips32be/calls.O0.elf",
        "arm32/calls.arm.O0.elf",
        "arm32/calls.thumb.O0.elf",
        "arm32be/calls.arm.O0.elf",
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let address = binary.find("sum_varargs").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(
            code.contains("va_start(varargs, count);"),
            "{fixture}: {code}"
        );
        assert!(code.contains("va_arg(varargs, int)"), "{fixture}: {code}");
    }
}

/// Each change to a pointer list, where it starts, how far an argument moves
/// it, where the argument is read, the place of a save, the byte order or
/// the declaration, keeps the original accesses.
#[test]
fn uncertain_pointer_lists_keep_the_original_accesses() {
    use vlk::ir::{BinOp, Expr, Stmt};
    /// Moves `expr`, a constant distance from the frame when `frame` holds or
    /// from another register otherwise, from `from` to `to`.
    fn moved(expr: &mut Expr, sp: u16, frame: bool, from: u64, to: u64) -> bool {
        let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } = expr
        else {
            return false;
        };
        let based = matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp);
        if based != frame || **rhs != Expr::Const(from) {
            return false;
        }
        **rhs = Expr::Const(to);
        true
    }
    /// Reads every four bytes loaded from outside the frame one byte on.
    fn misread(expr: &mut Expr, sp: u16) -> bool {
        match expr {
            Expr::Load { addr, width: 4, .. }
                if !matches!(addr.as_ref(), Expr::Bin { lhs, .. }
                    if matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp)) =>
            {
                **addr = Expr::bin(BinOp::Add, *addr.clone(), Expr::Const(1));
                true
            }
            Expr::Bin { lhs, rhs, .. } => misread(lhs, sp) | misread(rhs, sp),
            Expr::Load { addr: value, .. } | Expr::SignExtend { value, .. } => misread(value, sp),
            _ => false,
        }
    }
    for fixture in ["mips32/calls.O0.elf", "mips64be/calls.O0.elf"] {
        let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).unwrap();
        let address = binary.find("sum_varargs").unwrap().addr;
        let original = binary.analysis(address, None).unwrap().ir.clone();
        assert!(
            vlk::render::render(
                &original,
                &[],
                &vlk::render::callee_names(binary.program()),
                &[]
            )
            .contains("va_arg(")
        );
        let sp = vlk::arch::stack_pointer(original.isa);
        // The size of a slot, where the list starts and where the last
        // register is saved.
        let (word, start, last) = if original.big_endian {
            (8, -0x38i64 as u64, -8i64 as u64)
        } else {
            (4, 4, 0xc)
        };
        for mutation in 0..6 {
            let mut ir = original.clone();
            let mut symbols = vlk::render::callee_names(binary.program());
            let mut changed = false;
            for stmt in ir.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                changed |= match (mutation, stmt) {
                    (0, Stmt::Store { value, .. }) => {
                        moved(value, sp, true, start, start.wrapping_add(word))
                    }
                    (1, Stmt::Store { value, .. }) => moved(value, sp, false, word, 2 * word),
                    (2, stmt) => stmt
                        .operands_mut()
                        .into_iter()
                        .fold(false, |found, operand| misread(operand, sp) | found),
                    (3, Stmt::Store { addr, .. }) => {
                        moved(addr, sp, true, last, last.wrapping_add(word))
                    }
                    _ => false,
                };
            }
            match mutation {
                // A word fills its slot in either byte order.
                4 if word == 4 => continue,
                4 => {
                    ir.big_endian = !ir.big_endian;
                    changed = true;
                }
                5 => {
                    ir.variadic = false;
                    symbols.variadic_functions.clear();
                    changed = true;
                }
                _ => {}
            }
            assert!(changed, "{fixture} mutation {mutation}");
            let code = vlk::render::render(&ir, &[], &symbols, &[]);
            assert!(
                !code.contains("va_arg("),
                "{fixture} mutation {mutation}: {code}"
            );
            // The accesses still go through the list where the address of
            // the first further argument and every saved register are in
            // their places.
            assert_eq!(
                code.contains("va_start("),
                !matches!(mutation, 0 | 3 | 5),
                "{fixture} mutation {mutation}: {code}"
            );
        }
    }
}

/// Functions that read their list in a loop, which an optimizer unrolls to
/// read several arguments a pass, and without one: a `long long`,
/// which 32-bit `PowerPC` passes in an even pair of registers, a double, and
/// single reads, which an optimizer makes from the count the list starts
/// with. Each comes with a call that passes more arguments than the
/// registers hold.
const READS: &[(&str, &str, &str)] = &[
    (
        "sum_ll",
        r#"long long sum_ll(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    long long total = 0;
    for (int i = 0; i < count; i++) total += __builtin_va_arg(args, long long);
    __builtin_va_end(args);
    return total;
}"#,
        "sum_ll(count, 1LL << 40, -3LL, 0x123456789LL, -(1LL << 50), 7LL, 0xffffffffLL)",
    ),
    (
        "sum_d",
        r#"double sum_d(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    double total = 0;
    for (int i = 0; i < count; i++) total += __builtin_va_arg(args, double);
    __builtin_va_end(args);
    return total;
}"#,
        "sum_d(count, 0.5, -1.25, 3.0, 1e10, -7.5, 0.125, 2.0, 9.75, -0.5, 4.0)",
    ),
    (
        "sum_i",
        r#"int sum_i(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int total = 0;
    for (int i = 0; i < count; i++) total += __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return total;
}"#,
        "sum_i(count, 1, -20, 300, -4000, 50000, -600000, 7, 8, 9, 10)",
    ),
    (
        "sum_pairs",
        r#"int sum_pairs(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int total = 0;
    for (int i = 0; i < count; i++) {
        int scale = __builtin_va_arg(args, int);
        total += scale * __builtin_va_arg(args, int);
    }
    __builtin_va_end(args);
    return total;
}"#,
        "sum_pairs(count, 1, -20, 300, -4000, 5, -6, 7, 8, 9, 10, 11, 12)",
    ),
    (
        "sum_mixed",
        r#"double sum_mixed(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    double total = 0;
    for (int i = 0; i < count; i++) {
        int scale = __builtin_va_arg(args, int);
        total += scale * __builtin_va_arg(args, double);
    }
    __builtin_va_end(args);
    return total;
}"#,
        "sum_mixed(count, 1, -0.5, 2, 0.25, 3, 4.0, 4, 5.5, 5, 6.0, 6, 7.0)",
    ),
    (
        "keep_all",
        r#"void keep_all(int *kept, int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    for (int i = 0; i < count; i++) kept[i] = __builtin_va_arg(args, int);
    __builtin_va_end(args);
}"#,
        "(keep_all(kept, count, 5, -6, 7, -8, 9, 10, 11), kept[0] + 3 * kept[count / 2] + 7 * kept[count ? count - 1 : 0])",
    ),
    (
        "first_ll",
        r#"long long first_ll(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    long long value = __builtin_va_arg(args, long long);
    __builtin_va_end(args);
    return value + count;
}"#,
        "first_ll(count, -(1LL << 45) + 3)",
    ),
    (
        "first_d",
        r#"double first_d(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    double value = __builtin_va_arg(args, double);
    __builtin_va_end(args);
    return value * count;
}"#,
        "first_d(count, -2.75)",
    ),
    (
        "first_i",
        r#"int first_i(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int value = __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return value + count;
}"#,
        "first_i(count, -40)",
    ),
    (
        "maybe_i",
        r#"int maybe_i(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int value = count > 0 ? __builtin_va_arg(args, int) : -1;
    __builtin_va_end(args);
    return value;
}"#,
        "maybe_i(count, 77)",
    ),
];

/// Not recovered yet.
const UNRECOVERED: &[&str] = &[
    // The loop counts its turns in the register it finds the arguments by.
    "riscv64-O2-sum_pairs",
    "riscv64-O2-sum_mixed",
    // Vectorized: one load takes several arguments.
    "elfv2-O2-sum_ll",
    "elfv2-O2-sum_i",
    "elfv2-O2-sum_pairs",
    "elfv2-O2-keep_all",
];

#[test]
fn single_and_wide_reads_recompile() {
    for (name, target) in [
        ("powerpc", "powerpc-unknown-linux-gnu"),
        ("sysv", "x86_64-unknown-linux-gnu"),
        ("aapcs", "aarch64-unknown-linux-gnu"),
        ("apple", "arm64-apple-macos11"),
        ("riscv64", "riscv64-unknown-linux-gnu"),
        ("elfv2", "powerpc64le-unknown-linux-gnu"),
    ] {
        let directory = format!("variadic-read-tests-{name}");
        let Some(compiler) = cross_compiler(&directory, target) else {
            continue;
        };
        let dir = common::root().join("target").join(&directory);
        let source = dir.join("input.c");
        let functions: Vec<&str> = READS.iter().map(|case| case.1).collect();
        fs::write(&source, functions.join("\n")).unwrap();
        for level in ["-O0", "-O2"] {
            let object = dir.join(format!("{name}{level}.o"));
            let output = Command::new(&compiler)
                .args(["-target", target, level, "-g", "-fno-inline", "-c"])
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
            for &(function_name, function, call) in READS {
                let address = binary.find(function_name).unwrap().addr;
                let code = binary.decompile(address, None, None).unwrap();
                let tag = format!("{name}{level}-{function_name}");
                if UNRECOVERED.contains(&tag.as_str()) {
                    assert!(!code.contains("va_arg("), "{tag}: {code}");
                    continue;
                }
                assert!(code.contains("va_arg("), "{tag}: {code}");
                assert!(!code.contains("vlk_entry_stack_pointer"), "{tag}: {code}");
                // Only a value that reads an argument is kept over `va_end`.
                if function_name.starts_with("sum_") || function_name == "keep_all" {
                    assert!(!code.contains("variadic_result"), "{tag}: {code}");
                }
                // A pointer of a 32-bit target cannot hold one of the host's.
                if name == "powerpc" && function.contains("int *kept") {
                    continue;
                }
                let driver = format!(
                    r#"
#include <stdint.h>
#include <stdbool.h>
{code}
#define {function_name} expected
{function}
#undef {function_name}
int main(void) {{
    int kept[8] = {{0}};
    for (int count = 0; count <= 6; ++count) {{
        if ({call} != ({call_expected})) return 1;
    }}
    return 0;
}}
"#,
                    call_expected = call.replacen(function_name, "expected", 1),
                );
                let driver_path = dir.join(format!("{tag}-driver.c"));
                fs::write(&driver_path, driver).unwrap();
                let executable = dir.join(&tag);
                let output = Command::new("clang")
                    .args(["-O0", "-fwrapv", "-fno-strict-aliasing"])
                    .arg(&driver_path)
                    .arg("-lm")
                    .arg("-o")
                    .arg(&executable)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{tag}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                assert!(
                    Command::new(&executable).status().unwrap().success(),
                    "{tag}: {code}"
                );
            }
        }
    }
}

#[test]
fn a_long_double_passed_to_a_format_function_is_built_from_its_words() {
    let dir = common::root().join("target/variadic-long-double-tests");
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    let text = "int printf(const char *, ...);\n\
                int constant(void) { return printf(\"%Lf %d\\n\", 1.5L, 7); }\n\
                int passed(int a, long double x, const char *s) { return printf(\"%d %Lf %s\\n\", a, x, s); }\n";
    // The words of 1.5 in the order memory holds them: binary128 on RISC-V
    // and MIPS, two doubles on PowerPC. The x87 format, pushed from the double
    // the image holds on x86-64, prints as a constant.
    for (target, words) in [
        ("riscv64-linux-gnu", Some("0, 0x3fff800000000000")),
        ("mips64-linux-gnuabi64", Some("0x3fff800000000000, 0")),
        ("powerpc64le-linux-gnu", Some("0x3ff8000000000000, 0")),
        ("x86_64-linux-gnu", None),
        ("i386-linux-gnu", None),
    ] {
        let object = dir.join(format!("{target}.o"));
        common::compiler::compile_file(
            Command::new(common::compiler::cross().0)
                .args([&format!("--target={target}"), "-O2", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            &source,
            text,
        );
        let mut binary = Binary::open(&object).expect("the compiled fixture must be readable");
        let union = if target.starts_with("i386") {
            "(union { uint32_t words[3]; long double value; }){ { "
        } else {
            "(union { uint64_t words[2]; long double value; }){ { "
        };
        let mut call = |name: &str| {
            let address = binary.find(name).expect("the fixture's function").addr;
            let code = binary.decompile(address, None, None).expect("decompiled");
            code.lines()
                .find(|line| line.contains("printf("))
                .unwrap_or_else(|| panic!("{target}\n{code}"))
                .to_owned()
        };
        let constant = call("constant");
        assert!(
            constant.contains(r#"printf("%Lf %d\n", "#),
            "{target}: {constant}"
        );
        if target.starts_with("x86_64") {
            assert!(constant.ends_with(", 1.5L, 7);"), "{target}: {constant}");
        } else {
            assert!(constant.contains(union), "{target}: {constant}");
            assert!(
                constant.ends_with(" } }.value, 7);"),
                "{target}: {constant}"
            );
        }
        if let Some(words) = words {
            assert!(
                constant.contains(&format!("{union}{words} }} }}.value")),
                "{target}: {constant}"
            );
        }
        // Position-independent i386 code loads the double through the
        // address of the global offset table, which a call finds: the
        // sign and exponent of the widened 1.5 are known.
        if target.starts_with("i386") {
            assert!(
                constant.ends_with(", 0x3fff } }.value, 7);"),
                "{target}: {constant}"
            );
        }
        let passed = call("passed");
        assert!(
            passed.contains(r#"printf("%d %Lf %s\n", "#),
            "{target}: {passed}"
        );
        if target.starts_with("x86_64") || target.starts_with("i386") {
            // The parameter whose words they are.
            assert!(!passed.contains("union"), "{target}: {passed}");
            continue;
        }
        assert!(passed.contains(union), "{target}: {passed}");
        // The words are the ones passed in, copied through the x87 stack
        // on x86, not a local left unwritten.
        assert!(!passed.contains("local_"), "{target}: {passed}");
        // The string follows the value made of the words.
        let after = passed.split(" } }.value, ").nth(1);
        assert!(
            after.is_some_and(|rest| rest.ends_with(");") && !rest.contains(", ")),
            "{target}: {passed}"
        );
    }
}

#[test]
fn doubles_passed_to_a_format_function_print_as_the_machine_code_prints_them() {
    let dir = common::root().join("target/variadic-format-double-tests");
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    let text = "int printf(const char *, ...);\n\
                int shown(int a, double x, const char *s) { return printf(\"%d %.3f %s\\n\", a, x, s); }\n\
                int many(double a, double b, double c, double d, double e, double f, double g, double h, double i, int k) \
                { return printf(\"%g %g %g %g %g %g %g %g %g %d\\n\", a, b, c, d, e, f, g, h, i, k); }\n";
    let run = |name: &str, code: &str, calls: &str| {
        let driver = dir.join(format!("{name}.c"));
        fs::write(
            &driver,
            format!("#include <stdint.h>\n#include <stdio.h>\n{code}\nint main(void) {{ {calls} return 0; }}\n"),
        )
        .expect("the generated test files must be writable");
        let executable = dir.join(name);
        let built = Command::new("clang")
            .args(["-O1", "-fwrapv", "-fno-strict-aliasing", "-w"])
            .arg(&driver)
            .arg("-o")
            .arg(&executable)
            .output()
            .expect("the test compiler must be executable");
        assert!(
            built.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        let ran = Command::new(&executable)
            .output()
            .expect("the compiled test program must be executable");
        String::from_utf8(ran.stdout).expect("printed text")
    };
    let expected = run(
        "expected",
        text,
        "shown(7, 2.5, \"text\"); many(1, 2, 3, 4, 5, 6, 7, 8, 9.5, -3);",
    );
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "arm64-apple-macos11",
    ] {
        let object = dir.join(format!("{target}.o"));
        common::compiler::compile_file(
            Command::new("clang")
                .args([&format!("--target={target}"), "-O2", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            &source,
            text,
        );
        let mut binary = Binary::open(&object).expect("the compiled fixture must be readable");
        let mut code = String::new();
        for name in ["shown", "many"] {
            let address = binary.find(name).expect("the fixture's function").addr;
            let decompiled = binary.decompile(address, None, None).expect("decompiled");
            let body = decompiled
                .split("/* end vlk prelude */")
                .last()
                .expect("a body");
            code.push_str(body);
        }
        // The registers do not tell how the integer and the floating-point
        // parameters interleave: the integer ones come first.
        assert!(
            code.contains("const char *a1, double a2)"),
            "{target}\n{code}"
        );
        let calls = "shown(7, \"text\", 2.5); many(-3, 1, 2, 3, 4, 5, 6, 7, 8, 9.5);";
        assert_eq!(run(target, &code, calls), expected, "{target}\n{code}");
    }
}

#[test]
fn an_x87_long_double_parameter_is_declared_and_passed_on_as_one() {
    let dir = common::root().join("target/variadic-long-double-parameter-tests");
    fs::create_dir_all(&dir).expect("the test output directory must be creatable");
    let source = dir.join("input.c");
    let text = "int printf(const char *, ...);\n\
                int passed(int a, long double x, const char *s) { return printf(\"%d %Lf %s\\n\", a, x, s); }\n\
                int last(int a, int b, int c, int d, int e, int f, long double x) \
                { return printf(\"%d %d %d %d %d %d %Lf\\n\", a, b, c, d, e, f, x); }\n";
    // On x86-64 the memory argument does not tell where it came among the
    // register ones: those come first.
    for (target, declared) in [
        (
            "x86_64-linux-gnu",
            [
                "passed(int a0, const char *a1, long double a2)",
                "last(int a0, int a1, int a2, int a3, int a4, int32_t a5, long double a6)",
            ],
        ),
        (
            "i386-linux-gnu",
            [
                "passed(int a0, long double a1, const char *a2)",
                "last(int a0, int a1, int a2, int a3, int a4, int a5, long double a6)",
            ],
        ),
    ] {
        let object = dir.join(format!("{target}.o"));
        common::compiler::compile_file(
            Command::new("clang")
                .args([&format!("--target={target}"), "-O2", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object),
            &source,
            text,
        );
        let mut binary = Binary::open(&object).expect("the compiled fixture must be readable");
        let mut code = String::new();
        for (name, declared) in ["passed", "last"].into_iter().zip(declared) {
            let address = binary.find(name).expect("the fixture's function").addr;
            let decompiled = binary.decompile(address, None, None).expect("decompiled");
            assert!(decompiled.contains(declared), "{target}\n{decompiled}");
            code.push_str(
                decompiled
                    .split("/* end vlk prelude */")
                    .last()
                    .expect("a body"),
            );
        }
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) && target.starts_with("x86_64") {
            let run = |name: &str, code: &str, calls: &str| {
                let driver = dir.join(format!("{name}.c"));
                fs::write(
                    &driver,
                    format!(
                        "#include <stdint.h>\n#include <stdio.h>\n{code}\n\
                         int main(void) {{ {calls} return 0; }}\n"
                    ),
                )
                .expect("the generated test files must be writable");
                let executable = dir.join(name);
                let built = Command::new("clang")
                    .args(["-O1", "-fwrapv", "-fno-strict-aliasing", "-w"])
                    .arg(&driver)
                    .arg("-o")
                    .arg(&executable)
                    .output()
                    .expect("the test compiler must be executable");
                assert!(
                    built.status.success(),
                    "{name}: {}",
                    String::from_utf8_lossy(&built.stderr)
                );
                let ran = Command::new(&executable)
                    .output()
                    .expect("the compiled test program must be executable");
                String::from_utf8(ran.stdout).expect("printed text")
            };
            let expected = run(
                "expected",
                text,
                "passed(7, 2.25L, \"text\"); last(1, 2, 3, 4, 5, 6, -0.5L);",
            );
            let decompiled = run(
                "decompiled",
                &code,
                "passed(7, \"text\", 2.25L); last(1, 2, 3, 4, 5, 6, -0.5L);",
            );
            assert_eq!(decompiled, expected, "{code}");
        }
    }
}

/// Functions that hand their list to one that takes a `va_list`, and a call
/// of each.
const WRAPPERS: &[(&str, &str)] = &[
    (
        "formatted",
        r#"int formatted(char *out, const char *format, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, format);
    int length = vsnprintf(out, 250, format, args);
    __builtin_va_end(args);
    return length;
}"#,
    ),
    (
        "copied_out",
        r#"int copied_out(char *out, int level, const char *format, ...) {
    char text[128];
    __builtin_va_list args;
    if (level < 3) return -1;
    __builtin_va_start(args, format);
    vsnprintf(text, sizeof text, format, args);
    __builtin_va_end(args);
    strcpy(out, text);
    return level;
}"#,
    ),
    (
        "between_calls",
        r#"int between_calls(char *out, const char *format, ...) {
    __builtin_va_list args;
    strcpy(out, format);
    __builtin_va_start(args, format);
    int length = vsprintf(out + strlen(format), format, args);
    __builtin_va_end(args);
    return length + (int)strlen(out);
}"#,
    ),
    (
        "started_twice",
        r#"int started_twice(char *out, const char *format, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, format);
    int length = vsnprintf(0, 0, format, args);
    __builtin_va_end(args);
    if (length > 250) return -1;
    __builtin_va_start(args, format);
    vsnprintf(out, length + 1, format, args);
    __builtin_va_end(args);
    return length;
}"#,
    ),
    (
        "copied_list",
        r#"int copied_list(char *out, const char *format, ...) {
    __builtin_va_list args, again;
    __builtin_va_start(args, format);
    __builtin_va_copy(again, args);
    int length = vsnprintf(0, 0, format, args);
    __builtin_va_end(args);
    length += vsprintf(out, format, again);
    __builtin_va_end(again);
    return length;
}"#,
    ),
    (
        "tried_again",
        r#"int tried_again(char *out, const char *format, ...) {
    int size = 8, length;
    for (;;) {
        __builtin_va_list args;
        __builtin_va_start(args, format);
        length = vsnprintf(out, size, format, args);
        __builtin_va_end(args);
        if (length < size) return size;
        size *= 2;
    }
}"#,
    ),
    (
        "read_first",
        r#"int read_first(char *out, int unused, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, unused);
    const char *format = __builtin_va_arg(args, const char *);
    int length = vsnprintf(out, 250, format, args);
    __builtin_va_end(args);
    return length;
}"#,
    ),
];

const WRAPPER_TARGETS: &[(&str, &str)] = &[
    ("sysv", "x86_64-unknown-linux-gnu"),
    ("sysv-macho", "x86_64-apple-macos11"),
    ("aapcs", "aarch64-unknown-linux-gnu"),
    ("apple", "arm64-apple-macos11"),
    ("riscv64", "riscv64-unknown-linux-gnu"),
    ("elfv2", "powerpc64le-unknown-linux-gnu"),
    ("mips64", "mips64-unknown-linux-gnu"),
    ("mips64el", "mips64el-unknown-linux-gnu"),
    ("powerpc", "powerpc-unknown-linux-gnu"),
    ("riscv32", "riscv32-unknown-linux-gnu"),
    ("mips32", "mips-unknown-linux-gnu"),
    ("i386", "i386-unknown-linux-gnu"),
    ("arm", "armv7-unknown-linux-gnueabihf"),
    ("thumb", "thumbv7-unknown-linux-gnueabihf"),
];

#[test]
fn lists_passed_to_library_functions_recompile() {
    let prelude = "typedef __SIZE_TYPE__ size_t;
int vsnprintf(char *, size_t, const char *, __builtin_va_list);
int vsprintf(char *, const char *, __builtin_va_list);
char *strcpy(char *, const char *);
size_t strlen(const char *);
";
    for (name, target) in WRAPPER_TARGETS {
        let directory = format!("variadic-wrapper-tests-{name}");
        let Some(compiler) = cross_compiler(&directory, target) else {
            continue;
        };
        let dir = common::root().join("target").join(&directory);
        let functions: Vec<&str> = WRAPPERS.iter().map(|case| case.1).collect();
        let source = dir.join("input.c");
        fs::write(&source, format!("{prelude}{}", functions.join("\n"))).unwrap();
        for level in ["-O0", "-O2"] {
            let object = dir.join(format!("{name}{level}.o"));
            let output = Command::new(&compiler)
                .args(["-target", target, level, "-g", "-fno-builtin"])
                .args(["-fno-stack-protector", "-c"])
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
            for (function_name, function) in WRAPPERS {
                let tag = format!("{name}{level}-{function_name}");
                let address = binary.find(function_name).unwrap().addr;
                let code = binary.decompile(address, None, None).unwrap();
                assert!(code.contains(", varargs)"), "{tag}: {code}");
                assert!(code.contains("va_end(varargs);"), "{tag}: {code}");
                assert!(!code.contains("vlk_entry_stack_pointer"), "{tag}: {code}");
                // The code of a 32-bit target keeps addresses in 32 bits,
                // which cannot hold the host's.
                if !target.contains("64") {
                    continue;
                }
                let (first, middle) = if matches!(*function_name, "copied_out" | "read_first") {
                    ("out", ", count + 2")
                } else {
                    ("out", "")
                };
                // Unoptimized MIPS code keeps the address of the global offset
                // table, which an object file does not have.
                let table: String = code
                    .lines()
                    .filter_map(|line| line.strip_prefix("extern uint8_t "))
                    .filter_map(|line| line.split_once(';'))
                    .map(|(name, _)| format!("uint8_t {name};\n"))
                    .collect();
                let driver = format!(
                    r#"
#include <stdbool.h>
{code}
{table}
#include <stdarg.h>
#include <string.h>
#include <stdio.h>
#define {function_name} expected_function
{function}
#undef {function_name}
int main(void) {{
    const char *few = "%d %s %.3f|";
    const char *many = "%d %s %.3f %lld %d %d %s %.1f %d %d %d %.2f %s %d %f %f %f %f %f %f %f %d|";
    for (int count = 0; count < 4; ++count) {{
        char out[512] = {{0}}, expected[512] = {{0}};
        if ({function_name}({first}{middle}, few, count, "text", count + 0.5)
            != expected_function(expected{middle}, few, count, "text", count + 0.5)) return 1;
        if (strcmp(out, expected)) return 2;
        #define MANY many, count, "a", 1.25, 1LL << 40, 4, -5, "b", 2.5, 7, 8, 9, 3.75, "c", count, \
            1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 99
        if ({function_name}({first}{middle}, MANY) != expected_function(expected{middle}, MANY)) return 3;
        if (strcmp(out, expected)) return 4;
    }}
    return 0;
}}
"#
                );
                let driver_path = dir.join(format!("{tag}-driver.c"));
                fs::write(&driver_path, driver).unwrap();
                let executable = dir.join(&tag);
                let output = Command::new("clang")
                    .args(["-O0", "-fwrapv", "-fno-strict-aliasing", "-w"])
                    .arg(&driver_path)
                    .arg("-o")
                    .arg(&executable)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{tag}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                let status = Command::new(&executable).status().unwrap();
                assert!(status.success(), "{tag}: {status} {code}");
            }
        }
    }
}

const RECEIVERS: &[(&str, &str)] = &[
    (
        "passed_on",
        r#"int passed_on(char *out, const char *format, __builtin_va_list args) {
    return vsnprintf(out, 250, format, args);
}"#,
    ),
    (
        "passed_after_a_test",
        r#"int passed_after_a_test(int level, char *out, const char *format, __builtin_va_list args) {
    char text[128];
    if (level < 3) return -1;
    int length = vsnprintf(text, sizeof text, format, args);
    strcpy(out, text);
    return length;
}"#,
    ),
];

#[test]
fn a_function_that_receives_a_list_compiles() {
    let prelude = "typedef __SIZE_TYPE__ size_t;
int vsnprintf(char *, size_t, const char *, __builtin_va_list);
char *strcpy(char *, const char *);
";
    for (name, target) in WRAPPER_TARGETS {
        let directory = format!("variadic-receiver-tests-{name}");
        let Some(compiler) = cross_compiler(&directory, target) else {
            continue;
        };
        let dir = common::root().join("target").join(&directory);
        let functions: Vec<&str> = RECEIVERS.iter().map(|case| case.1).collect();
        let source = dir.join("input.c");
        fs::write(&source, format!("{prelude}{}", functions.join("\n"))).unwrap();
        for (level, debug) in [("-O0", "-g"), ("-O0", "-g0"), ("-O2", "-g"), ("-O2", "-g0")] {
            let object = dir.join(format!("{name}{level}{debug}.o"));
            let output = Command::new(&compiler)
                .args(["-target", target, level, debug, "-fno-builtin", "-c"])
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
            for (function_name, _) in RECEIVERS {
                let tag = format!("{name}{level}{debug}-{function_name}");
                let address = binary.find(function_name).unwrap().addr;
                let code = binary.decompile(address, None, None).unwrap();
                assert!(code.contains("vsnprintf"), "{tag}: {code}");
                // The code of a 32-bit target keeps addresses in 32 bits,
                // which cannot hold the host's.
                if !target.contains("64") {
                    assert!(!code.contains(" va_list "), "{tag}: {code}");
                    continue;
                }
                let printed = dir.join(format!("{tag}.c"));
                fs::write(&printed, &code).unwrap();
                let output = Command::new(&compiler)
                    .arg("-fsyntax-only")
                    .arg(&printed)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{tag}: {}{code}",
                    String::from_utf8_lossy(&output.stderr)
                );
            }
        }
    }
}

#[test]
fn a_list_passed_to_a_function_of_the_program_compiles() {
    let text = "__attribute__((noinline)) int total(int count, __builtin_va_list args) {
    int sum = 0;
    while (count-- > 0) sum += __builtin_va_arg(args, int);
    return sum;
}
int hands_on(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int sum = total(count, args);
    __builtin_va_end(args);
    return sum + 1;
}
int hands_on_the_rest(int unused, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, unused);
    int count = __builtin_va_arg(args, int);
    int sum = total(count, args);
    __builtin_va_end(args);
    return sum + 1;
}
";
    for (name, target) in WRAPPER_TARGETS {
        let directory = format!("variadic-program-tests-{name}");
        let Some(compiler) = cross_compiler(&directory, target) else {
            continue;
        };
        let dir = common::root().join("target").join(&directory);
        let source = dir.join("input.c");
        fs::write(&source, text).unwrap();
        // Where a list is a structure, a caller that names one needs a
        // callee declared to take it.
        let structure = matches!(*name, "aapcs" | "arm" | "thumb");
        for (level, debug) in [("-O0", "-g"), ("-O0", "-g0"), ("-O2", "-g"), ("-O2", "-g0")] {
            let object = dir.join(format!("{name}{level}{debug}.o"));
            let output = Command::new(&compiler)
                .args(["-target", target, level, debug, "-c"])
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
            for function in ["hands_on", "hands_on_the_rest"] {
                let address = binary.find(function).unwrap().addr;
                let code = binary.decompile(address, None, None).unwrap();
                let tag = format!("{name}{level}{debug}-{function}");
                // Without debug information nothing says that a function whose
                // arguments are all on the stack, or in slots that every
                // function has, takes more than its named ones.
                if debug == "-g" || matches!(*name, "sysv" | "sysv-macho" | "powerpc") {
                    assert_eq!(code.contains(")varargs)"), !structure, "{tag}: {code}");
                }
                if !target.contains("64") {
                    continue;
                }
                let printed = dir.join(format!("{tag}.c"));
                fs::write(&printed, &code).unwrap();
                let output = Command::new(&compiler)
                    .arg("-fsyntax-only")
                    .arg(&printed)
                    .output()
                    .unwrap();
                assert!(
                    output.status.success(),
                    "{tag}: {}{code}",
                    String::from_utf8_lossy(&output.stderr)
                );
            }
        }
    }
}

#[test]
fn integers_read_from_the_stack_of_i386_print_as_va_arg() {
    let target = "i386-unknown-linux-gnu";
    let directory = "variadic-i386-tests";
    let Some(compiler) = cross_compiler(directory, target) else {
        return;
    };
    let dir = common::root().join("target").join(directory);
    let source = dir.join("input.c");
    let text = "int sum(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int sum = 0;
    while (count--) sum += __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return sum;
}
";
    fs::write(&source, text).unwrap();
    for level in ["-O0", "-O2"] {
        let object = dir.join(format!("sum{level}.o"));
        let output = Command::new(&compiler)
            .args(["-target", target, level, "-g", "-fno-vectorize", "-c"])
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
        for part in ["va_start(varargs, ", "va_arg(varargs, ", "va_end(varargs);"] {
            assert!(code.contains(part), "{level} {part}: {code}");
        }
        assert!(!code.contains("vlk_entry_stack_pointer"), "{level}: {code}");
    }
}

#[test]
fn an_unknown_import_gets_its_arguments_on_the_stack() {
    let text = "int logger(int level, const char *text, ...);
int plain(const char *name, int a, int b, int c, int d);
int nine(int x) {
    return logger(3, \"ten\", x, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8);
}
int five(int x) { return plain(\"name\", x, x + 1, x + 2, x + 3); }
";
    for (name, target) in WRAPPER_TARGETS.iter().chain(&[
        ("mipsel", "mipsel-unknown-linux-gnu"),
        ("win64", "x86_64-pc-windows-msvc"),
    ]) {
        // Apple passes further arguments on the stack alone.
        if *name == "apple" {
            continue;
        }
        let directory = format!("variadic-import-tests-{name}");
        let Some(compiler) = cross_compiler(&directory, target) else {
            continue;
        };
        let dir = common::root().join("target").join(&directory);
        let source = dir.join("input.c");
        fs::write(&source, text).unwrap();
        for level in ["-O0", "-O2"] {
            let object = dir.join(format!("{name}{level}.o"));
            let output = Command::new(&compiler)
                .args(["-target", target, level, "-c"])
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
            for (function, callee, count) in [("nine", "logger(", 11), ("five", "plain(", 5)] {
                let address = binary.find(function).unwrap().addr;
                let code = binary.decompile(address, None, None).unwrap();
                let body = code.split("/* end vlk prelude */").last().unwrap();
                let call = body
                    .lines()
                    .find(|line| line.contains(callee) && !line.contains("extern"))
                    .unwrap_or_else(|| panic!("{name}{level}: {code}"));
                let given = call.matches(", ").count() + 1;
                assert_eq!(given, count, "{name}{level} {function}: {code}");
            }
        }
    }
}
