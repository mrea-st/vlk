use crate::common;

use std::fs;
use std::process::Command;

use vlk::service::Binary;

#[test]
fn stored_function_addresses_recompile_across_architectures() {
    let directory = common::root().join("target/stored-function-addresses");
    fs::create_dir_all(&directory).unwrap();
    let source = directory.join("callbacks.c");
    fs::write(
        &source,
        r#"
int increment(int x) { return x + 7; }
int variable(int x) {
    int (*volatile function)(int) = increment;
    return function(x);
}
int structure(int x) {
    struct { int padding; int (*volatile function)(int); } callbacks;
    callbacks.padding = 0;
    callbacks.function = increment;
    return callbacks.function(x);
}
int table(int x) {
    int (*volatile callbacks[2])(int);
    callbacks[0] = increment;
    callbacks[1] = increment;
    return callbacks[1](x);
}
"#,
    )
    .unwrap();
    for target in [
        "x86_64-unknown-linux-gnu",
        "i386-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "armv7-unknown-linux-gnueabi",
        "x86_64-pc-windows-msvc",
    ] {
        let object = directory.join(format!("{target}.o"));
        let compiled = Command::new("clang")
            .args([
                "-target",
                target,
                "-O0",
                "-fno-pic",
                "-fno-pie",
                "-fno-stack-protector",
                "-c",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(compiled.status.success(), "{compiled:?}");
        let mut binary = Binary::open(&object).unwrap();
        let mut code = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
        for name in ["increment", "variable", "structure", "table"] {
            let address = binary.find(name).unwrap().addr;
            let summary = binary.summary(address, None).unwrap();
            assert_eq!(
                summary["signature"]["parameterCount"], 1,
                "{target} {name}: {summary}"
            );
            if name != "increment" {
                assert_eq!(
                    summary["calls"][0]["signature"]["parameterCount"], 1,
                    "{target} {name}: {summary}"
                );
                assert_eq!(
                    summary["calls"][0]["indirect"], false,
                    "{target} {name}: {summary}"
                );
            }
            code.push_str(&binary.decompile(address, None, None).unwrap());
        }
        code = vlk::render::combine(&code);
        code.push_str(
            r#"
int main(void) {
    for (int x = -1024; x <= 1024; ++x) {
        if ((int32_t)variable(x) != x + 7) return 1;
        if ((int32_t)structure(x) != x + 7) return 2;
        if ((int32_t)table(x) != x + 7) return 3;
    }
    return 0;
}
"#,
        );
        let driver = directory.join(format!("{target}.c"));
        fs::write(&driver, &code).unwrap();
        for optimization in ["-O0", "-O2"] {
            let executable = directory.join(format!("{target}{optimization}"));
            let compiled = Command::new("clang")
                .args([
                    optimization,
                    "-std=c11",
                    "-Werror=implicit-function-declaration",
                ])
                .arg(&driver)
                .arg("-o")
                .arg(&executable)
                .output()
                .unwrap();
            assert!(compiled.status.success(), "{target}: {compiled:?}\n{code}");
            let result = Command::new(executable).output().unwrap();
            assert!(result.status.success(), "{target}: {result:?}\n{code}");
        }
    }
}

#[test]
fn preserved_arguments_and_boolean_guards_recompile() {
    let directory = common::root().join("target/calling-conventions");
    fs::create_dir_all(&directory).unwrap();
    let assembly = directory.join("arguments.s");
    let object = directory.join("arguments.o");
    fs::write(
        &assembly,
        r#"
.text
.globl leaf
.type leaf,@function
leaf:
    leal (%rdi,%rdi,2), %eax
    ret
.size leaf, .-leaf
.globl use
.type use,@function
use:
    call leaf
    addl %esi, %eax
    ret
.size use, .-use
.globl caller
.type caller,@function
caller:
    movl %edi, %esi
    xorl $5, %esi
    jmp use
.size caller, .-caller
.globl recursive
.type recursive,@function
recursive:
    testl %edi, %edi
    je .Lbase
    subl $1, %edi
    call recursive
    addl %esi, %eax
    ret
.Lbase:
    xorl %eax, %eax
    ret
.size recursive, .-recursive
.globl guarded
.type guarded,@function
guarded:
    xorl %edx, %edx
    movl $3, %eax
    testl %edi, %edi
    je .Ljoin
.Lloop:
    leal 7(%rax), %ecx
    movl $1, %edx
    subq $1, %rax
    jns .Lloop
.Ljoin:
    testl %esi, %esi
    jne .Lfail
    testb %dl, %dl
    je .Lzero
    movl %ecx, %eax
    ret
.Lzero:
    movl %edi, %eax
    ret
.Lfail:
    movl $-1, %eax
    ret
.size guarded, .-guarded
"#,
    )
    .unwrap();
    let compiled = Command::new("clang")
        .args(["-target", "x86_64-unknown-linux-gnu", "-c"])
        .arg(&assembly)
        .arg("-o")
        .arg(&object)
        .output()
        .unwrap();
    assert!(compiled.status.success(), "{compiled:?}");
    let mut binary = Binary::open(&object).unwrap();
    let mut code = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
    for (name, count) in [
        ("leaf", 1),
        ("use", 2),
        ("caller", 1),
        ("guarded", 2),
        ("recursive", 2),
    ] {
        let address = binary.find(name).unwrap().addr;
        let summary = binary.summary(address, None).unwrap();
        assert_eq!(
            summary["signature"]["parameterCount"], count,
            "{name}: {summary}"
        );
        code.push_str(&binary.decompile(address, None, None).unwrap());
    }
    code = vlk::render::combine(&code);
    code.push_str(
        r#"
int main(void) {
    for (int x = -1024; x <= 1024; ++x) {
        if ((int32_t)caller(x) != x * 3 + (x ^ 5)) return 1;
        for (int y = -8; y <= 8; ++y) {
            if ((int32_t)use(x, y) != x * 3 + y) return 2;
            if ((int32_t)guarded(x, y) != (y ? -1 : x ? 7 : 0)) return 3;
        }
    }
    for (int n = 0; n <= 20; ++n) {
        for (int b = -16; b <= 16; ++b) {
            if ((int32_t)recursive(n, b) != n * b) return 4;
        }
    }
    return 0;
}
"#,
    );
    let source = directory.join("arguments.c");
    fs::write(&source, &code).unwrap();
    for optimization in ["-O0", "-O2"] {
        let executable = directory.join(format!("arguments{optimization}"));
        let compiled = Command::new("clang")
            .args([
                optimization,
                "-std=c11",
                "-Werror=implicit-function-declaration",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(compiled.status.success(), "{compiled:?}\n{code}");
        let result = Command::new(executable).output().unwrap();
        assert!(result.status.success(), "{result:?}\n{code}");
    }
}

/// Where the ABI has a caller extend a declared narrow integer argument and
/// a callee such a result, the analysis takes the declarations of the debug
/// information as facts: `item_last_key(struct item *items, int n)` enters
/// with `n` sign-extended, and a call to `int factorial(int)` leaves its
/// result so. Without the debug information the types are inferred, and
/// give nothing; nor does a 32-bit target, whose registers `int` fills.
#[test]
fn declared_narrow_integers_are_extended_where_the_abi_says() {
    use vlk::types::{Convention, Extension};
    let word = Extension {
        bits: 32,
        width: 64,
        signed: true,
    };
    for (directory, extended) in [
        ("riscv64", true),
        ("mips64", true),
        ("mips64be", true),
        ("powerpc64", true),
        ("riscv32", false),
        ("mips32", false),
        ("powerpc", false),
    ] {
        let open = |name: &str| {
            Binary::open(&common::fixtures_dir().join(format!("{directory}/{name}"))).unwrap()
        };
        let mut binary = open("struct_arrays.O2.elf");
        let convention = Convention::of(binary.image().isa, binary.image().format, false);
        let function = binary.find("item_last_key").unwrap().addr;
        let ir = &binary.analysis(function, None).unwrap().ir;
        let expected = if extended {
            [(convention.arguments()[1], word)].into()
        } else {
            std::collections::BTreeMap::new()
        };
        assert_eq!(ir.entry_extensions, expected, "{directory}");
        let mut stripped = open("struct_arrays.O2.nodebug.elf");
        let function = stripped.find("item_last_key").unwrap().addr;
        let ir = &stripped.analysis(function, None).unwrap().ir;
        assert!(ir.entry_extensions.is_empty(), "{directory}");
        let mut calls = open("calls.O0.elf");
        let factorial = calls.find("factorial").unwrap().addr;
        let ir = &calls.analysis(factorial, None).unwrap().ir;
        let expected = if extended {
            [(factorial, word)].into()
        } else {
            std::collections::BTreeMap::new()
        };
        assert_eq!(ir.result_extensions.callees, expected, "{directory}");
    }
}

/// The 32-bit ABIs of Arm, RISC-V, PowerPC and MIPS (o32) have the caller
/// widen a narrow argument to its word: `narrow_add(signed char a, signed
/// char b)` enters with both sign-extended from their low byte.
#[test]
fn declared_bytes_are_extended_to_the_word_on_32_bit_abis() {
    use vlk::types::{Convention, Extension};
    let byte = Extension {
        bits: 8,
        width: 32,
        signed: true,
    };
    for path in [
        "arm32/integers.arm.O2.elf",
        "arm32/integers.thumb.O2.elf",
        "riscv32/integers.O2.elf",
        "powerpc/integers.O2.elf",
        "mips32/integers.O2.elf",
    ] {
        let mut binary = Binary::open(&common::fixtures_dir().join(path)).unwrap();
        let convention = Convention::of(binary.image().isa, binary.image().format, false);
        let function = binary.find("narrow_add").unwrap().addr;
        let ir = &binary.analysis(function, None).unwrap().ir;
        let arguments = convention.arguments();
        assert_eq!(
            ir.entry_extensions,
            [(arguments[0], byte), (arguments[1], byte)].into(),
            "{path}"
        );
    }
}

/// `apply_pointer(unary f, int x)` calls `f`, declared to return an `int`:
/// where the ABI has the callee extend it, the call through `f` leaves the
/// result extended as a direct call does; a 32-bit `int` fills its register.
#[test]
fn a_call_through_a_declared_function_pointer_leaves_its_result_extended() {
    use vlk::types::Extension;
    let word = Extension {
        bits: 32,
        width: 64,
        signed: true,
    };
    for (directory, extended) in [
        ("riscv64", true),
        ("mips64", true),
        ("powerpc64", true),
        ("riscv32", false),
        ("mips32", false),
    ] {
        let path = common::fixtures_dir().join(format!("{directory}/calls.O2.elf"));
        let mut binary = Binary::open(&path).unwrap();
        let function = binary.find("apply_pointer").unwrap().addr;
        let ir = &binary.analysis(function, None).unwrap().ir;
        let sites: Vec<_> = ir.result_extensions.sites.values().copied().collect();
        let expected = if extended { vec![word] } else { Vec::new() };
        assert_eq!(sites, expected, "{directory}");
    }
}
