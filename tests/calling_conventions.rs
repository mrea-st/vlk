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

fn functions(target: &str, name: &str, options: &[&str], text: &str) -> vlk::service::Binary {
    let directory = common::root().join("target/argument-registers");
    std::fs::create_dir_all(&directory).expect("a scratch directory");
    let source = directory.join(format!("{name}.c"));
    let object = directory.join(format!("{name}-{target}.o"));
    common::compiler::compile_file(
        std::process::Command::new(common::compiler::cross().0)
            .args([
                &format!("--target={target}"),
                "-O2",
                "-fno-pic",
                "-ffreestanding",
                "-c",
            ])
            .args(options)
            .arg(&source)
            .arg("-o")
            .arg(&object),
        &source,
        text,
    );
    vlk::service::Binary::open(&object).expect("an object file")
}

fn printed(binary: &mut vlk::service::Binary, name: &str) -> String {
    let address = binary.find(name).expect("a function").addr;
    binary.decompile(address, None, None).expect("decompiled")
}

/// These conventions define only the low byte of a `_Bool` argument. C would make one of the
/// 256 a caller may pass for false.
#[test]
fn a_bool_argument_takes_only_the_low_byte() {
    for (target, call) in [
        ("x86_64-linux-gnu", "jmp pick"),
        ("aarch64-linux-gnu", "b pick"),
    ] {
        let mut binary = functions(
            target,
            "bool",
            &["-g", &format!("-DCALL=\"{call}\"")],
            "__attribute__((weak, noinline)) int pick(_Bool b) { return b ? 3 : 5; }\n\
             __asm__(\".text\\n.globl pass\\n.type pass,%function\\npass:\\n\" CALL\n\
                     \"\\n.size pass,.-pass\\n\");\n",
        );
        let code = printed(&mut binary, "pass");
        assert!(
            code.contains("pick((uint8_t)") || code.contains("& 0xff)"),
            "{target}\n{code}"
        );
    }
}

/// Where the result comes back in the register of the first argument, a caller that ignores it
/// shows that a function which leaves the register alone returns nothing.
#[test]
fn a_function_whose_result_no_caller_reads_returns_nothing() {
    for target in [
        "armv7-linux-gnueabihf",
        "aarch64-linux-gnu",
        "riscv32-linux-gnu",
        "riscv64-linux-gnu",
        "powerpc-linux-gnu",
        "powerpc64le-linux-gnu",
    ] {
        let mut binary = functions(
            target,
            "nothing",
            &[],
            "#define W __attribute__((weak, noinline))\n\
             W void nothing(int *p) { }\n\
             W void bump(int *p, int n) { for (int i = 0; i < n; i++) p[i]++; }\n\
             int caller(int *p, int n) { nothing(p); bump(p, n); return p[1]; }\n",
        );
        // At -O2 `bump` steps through the array in r0 on 32-bit ARM, which leaves a value there.
        let names: &[&str] = if target.starts_with("armv7") {
            &["nothing"]
        } else {
            &["nothing", "bump"]
        };
        for name in names {
            let code = printed(&mut binary, name);
            assert!(code.contains(&format!("void {name}(")), "{target}\n{code}");
        }
    }
}

const TARGETS: [(&str, &[&str]); 14] = [
    ("i386-linux-gnu", &[]),
    ("x86_64-linux-gnu", &[]),
    ("x86_64-pc-windows-msvc", &[]),
    ("aarch64-linux-gnu", &[]),
    ("armv7-linux-gnueabihf", &[]),
    ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
    ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"]),
    ("powerpc-linux-gnu", &[]),
    ("powerpc64le-linux-gnu", &[]),
    ("powerpc64-linux-gnu", &["-mabi=elfv2"]),
    ("mips-linux-gnu", &[]),
    ("mipsel-linux-gnu", &[]),
    ("mips64-linux-gnuabi64", &[]),
    ("mips64el-linux-gnuabi64", &[]),
];

/// The object `source`, named `name`, compiles to for `target`.
fn compiled_imports(
    name: &str,
    source: &str,
    target: &str,
    options: &[&str],
) -> Option<std::path::PathBuf> {
    let directory = common::root().join("target/import-floats");
    fs::create_dir_all(&directory).expect("the directory of the test");
    let path = directory.join(format!("{name}.{target}.c"));
    fs::write(&path, source).expect("the source of the test");
    let object = path.with_extension("o");
    let compiled = Command::new("clang")
        .arg(format!("--target={target}"))
        .args(options)
        .args(["-O2", "-ffp-contract=off", "-c"])
        .arg(&path)
        .arg("-o")
        .arg(&object)
        .output();
    if compiled.is_ok_and(|output| output.status.success()) {
        return Some(object);
    }
    vlk_base::skip_test(format!("{name}: no compiler for {target}"));
    None
}

/// The calls of [`IMPORTS`], by the function that makes one, with the number of
/// arguments it passes and what one of them is printed with.
const IMPORT_CALLS: [(&str, &str, usize, &str); 7] = [
    ("both", "scale", 2, "1.0"),
    ("between", "plot", 3, "3.0"),
    ("beside", "mix", 2, "+ 2"),
    ("constants", "mix", 2, "4.0"),
    ("handed", "three", 3, "2.0"),
    ("kept", "mix", 2, "1.0"),
    ("moved", "last", 2, "1.0"),
];

const IMPORTS: &str = "double scale(double, double); double plot(double, double, double);
double mix(int, double); double last(double, int); double three(double, int, double);
double get(void); float little(void);
#define FUNCTION __attribute__((noinline))
FUNCTION double both(double x, double y) { return scale(x + 1, y * 2) * y; }
FUNCTION double between(double x) { return plot(x, x + 1, 3.0) * 7; }
FUNCTION double beside(int k, double x) { return mix(k + 2, x * 3) * 7; }
FUNCTION double constants(void) { return mix(3, 4.0) * 7; }
FUNCTION double handed(double x, int k) { return three(x, k, 2.0) * 7; }
FUNCTION double kept(int k, double x) { return mix(k, x + 1) * 7; }
FUNCTION double moved(int k, double x) { return last(x + 1, k) * 7; }
FUNCTION double after(void) { return get() * 7; }
FUNCTION float later(void) { return little() * 7; }
double use(int n, double y) {
    double sum = both(y * 2, y) + between(y * 3) + beside(n + 1, y * 4) + constants();
    return sum + handed(y * 5, n + 2) + kept(n + 3, y * 6) + moved(n + 4, y) + after() + later();
}
";

/// The arguments of the call of `callee` in `code`, and whether a note says that there
/// may be more.
fn printed_call(code: &str, callee: &str) -> Option<(Vec<String>, bool)> {
    let name = format!("{callee}(");
    let (before, after) = code
        .lines()
        .filter(|line| line.starts_with(' '))
        .find_map(|line| line.split_once(&name))?;
    let (mut arguments, mut depth) = (vec![String::new()], 0);
    for character in after.chars() {
        match character {
            ')' if depth == 0 => break,
            '(' | '{' => depth += 1,
            ')' | '}' => depth -= 1,
            _ => {}
        }
        if character == ',' && depth == 0 {
            arguments.push(String::new());
        } else {
            arguments
                .last_mut()
                .expect("an argument is open")
                .push(character);
        }
    }
    let arguments = arguments
        .iter()
        .map(|argument| argument.trim().to_owned())
        .filter(|argument| !argument.is_empty())
        .collect();
    Some((arguments, before.contains("unknown call arguments")))
}

/// Nothing declares an import, so its calls show the arguments it takes and the float it
/// returns. On every target a call passes them all, or a note says that it may pass more.
#[test]
fn calls_of_undeclared_imports_leave_no_argument_out_without_a_note() {
    for (target, options) in TARGETS {
        let Some(object) = compiled_imports("floats", IMPORTS, target, options) else {
            continue;
        };
        let mut binary = Binary::open(&object).unwrap();
        let mut printed = |caller: &str| {
            let address = binary.find(caller).unwrap().addr;
            binary.decompile(address, None, None).unwrap()
        };
        for (caller, callee, count, value) in IMPORT_CALLS {
            let code = printed(caller);
            let (arguments, noted) =
                printed_call(&code, callee).unwrap_or_else(|| panic!("{target}: {code}"));
            // Under o32 a double after an integer goes in two general registers.
            let words = target.starts_with("mips") && !target.starts_with("mips64");
            // The third double goes on the stack there.
            if words && callee == "plot" {
                continue;
            }
            // On i386 a constant double is stored as two words.
            let stacked =
                target.starts_with("i386") && matches!(caller, "between" | "constants" | "handed");
            let split = words && callee == "mix" || stacked;
            assert!(noted || arguments.len() >= count, "{target}: {code}");
            assert!(
                split || noted || code.contains(value) && !code.contains("undefined"),
                "{target}: {code}"
            );
            // As numbers, not as the bits of their registers.
            assert!(
                split
                    || !arguments
                        .iter()
                        .any(|argument| argument.contains(".value = ")),
                "{target}: {code}"
            );
            assert!(
                code.contains(&format!("double {callee}();")),
                "{target}: {code}"
            );
        }
        for (caller, declared) in [("after", "double get()"), ("later", "float little()")] {
            let code = printed(caller);
            assert!(code.contains(declared), "{target}: {code}");
        }
    }
}

/// The debug information of a function that only passes its parameters on shows that the
/// registers hold some, though nothing calls the function.
#[test]
fn declared_parameters_handed_to_an_undeclared_import_are_passed() {
    let source = "int out(int, int); double real(double, int);
int narrow(int a, int b) { return out(a, b) + 1; }
double wide(double x, int k) { return real(x, k) * 2; }
";
    for (target, options) in TARGETS {
        for (name, debug) in [("bare", None), ("declared", Some("-g"))] {
            let options: Vec<&str> = options.iter().copied().chain(debug).collect();
            let Some(object) = compiled_imports(name, source, target, &options) else {
                continue;
            };
            let mut binary = Binary::open(&object).unwrap();
            let address = binary.find("narrow").unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            let (arguments, noted) =
                printed_call(&code, "out").unwrap_or_else(|| panic!("{target}: {code}"));
            // The words stored for the call show them on i386.
            if target.starts_with("i386") {
                assert!(!noted && arguments.len() == 2, "{target}: {code}");
                continue;
            }
            let expected: &[&str] = if debug.is_some() { &["a", "b"] } else { &[] };
            assert_eq!(arguments, expected, "{target}: {code}");
            assert_eq!(noted, debug.is_some(), "{target}: {code}");
            assert!(!noted || !code.contains(" out(void);"), "{target}: {code}");
            let address = binary.find("wide").unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            let (arguments, noted) =
                printed_call(&code, "real").unwrap_or_else(|| panic!("{target}: {code}"));
            if debug.is_some() {
                assert!(noted, "{target}: {code}");
                assert!(arguments.contains(&"x".to_owned()), "{target}: {code}");
            }
        }
    }
}

/// Nothing declares the function called, but its callers read both words it returns.
#[test]
fn an_undeclared_function_returns_both_words_its_callers_read() {
    for target in [
        "i386-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv32-linux-gnu",
        "powerpc-linux-gnu",
    ] {
        let mut binary = functions(
            target,
            "undeclared-wide",
            &[],
            "unsigned long long wide_out(unsigned long long);\n\
             int narrow_out(int);\n\
             void keep(unsigned long long *p, unsigned long long a) { *p = wide_out(a); }\n\
             int low(unsigned long long a) { return (int)wide_out(a) + 2; }\n\
             unsigned long long pass(unsigned long long a) { return wide_out(wide_out(a)); }\n\
             int narrow(int a) { return narrow_out(a) + 1; }\n",
        );
        for name in ["keep", "low"] {
            let code = printed(&mut binary, name);
            assert!(
                !code.contains("also returned by the call"),
                "{target}\n{code}"
            );
        }
        let code = printed(&mut binary, "pass");
        assert!(code.contains(" >> 32"), "{target}\n{code}");
        let code = printed(&mut binary, "narrow");
        assert!(code.contains("(uint32_t)(narrow_out("), "{target}\n{code}");
    }
}

/// Windows x64 gives each argument the register of its position, of either kind.
#[test]
fn calls_on_windows_pass_floats_in_the_registers_of_their_positions() {
    let directory = common::root().join("target/windows-floats");
    fs::create_dir_all(&directory).unwrap();
    let source = directory.join("floats.c");
    fs::write(
        &source,
        "__attribute__((noinline)) double later(int k, double x) { return x * k; }\n\
         __attribute__((noinline)) double first(double x, int k) { return x - k; }\n\
         double use(int n, double y) { return later(n + 2, y * 3) + first(y * 5, n + 7); }\n",
    )
    .unwrap();
    let object = directory.join("floats.o");
    let compiled = Command::new("clang")
        .args(["--target=x86_64-pc-windows-msvc", "-O2", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    if !compiled.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("Windows floats: no compiler");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("use").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    let arguments = |callee: &str| {
        let (_, call) = code
            .lines()
            .filter(|line| line.starts_with("    "))
            .find_map(|line| line.split_once(callee))
            .unwrap_or_else(|| panic!("{code}"));
        let (first, second) = call.split_once(", ").unwrap_or_else(|| panic!("{code}"));
        (first.to_owned(), second.to_owned())
    };
    let (integer, _) = arguments(" later(");
    assert!(integer.ends_with("+ 2"), "{code}");
    let (_, integer) = arguments(" first(");
    assert!(integer.contains("+ 7"), "{code}");
}

/// A `_Bool` is zero or one: the code's mask to its low bit says nothing more.
#[test]
fn a_bool_parameter_is_read_without_a_mask() {
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "i386-linux-gnu",
        "riscv64-linux-gnu",
    ] {
        let mut binary = functions(
            target,
            "bool-parameter",
            &["-g"],
            "#define W __attribute__((weak, noinline))\n\
             W int pick(_Bool b) { return b ? 3 : 5; }\n\
             W int add(_Bool b, int n) { return n + b; }\n\
             W int pass(_Bool b, int n) { return pick(b) + n; }\n\
             W int compare(int a, int n) { return pick(a > n) + n; }\n\
             int use(int n) { return add(n, n) + pass(n, n) + compare(n, 3); }\n",
        );
        for name in ["pick", "add", "pass", "compare"] {
            let code = printed(&mut binary, name);
            assert!(!code.contains(" & "), "{target}\n{code}");
        }
        // On i386 it is copied from the stack first.
        if target != "i386-linux-gnu" {
            let code = printed(&mut binary, "pass");
            assert!(code.contains("pick(b)"), "{target}\n{code}");
        }
    }
}

/// A function that only hands its argument on to an undeclared import shows none of its
/// own, but its caller leaves a parameter where it takes one.
#[test]
fn an_argument_handed_on_through_a_function_is_passed() {
    let source = "long outside(long);
__attribute__((noinline)) long inside(long v) { return outside(v) * 3; }
long in(long v) { return v ? inside(v) : 0; }
";
    // ARM sets the zero in the argument register under the opposite condition of the jump,
    // and the register is not followed for each condition apart.
    let others = TARGETS
        .into_iter()
        .filter(|(target, _)| !target.starts_with("arm"));
    for (target, options) in others {
        let Some(object) = compiled_imports("inside", source, target, options) else {
            continue;
        };
        let mut binary = Binary::open(&object).unwrap();
        for (caller, callee) in [("inside", "outside"), ("in", "inside")] {
            let address = binary.find(caller).unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            let (arguments, _) =
                printed_call(&code, callee).unwrap_or_else(|| panic!("{target}: {code}"));
            let copied = code.contains(" v1 = a0;");
            assert!(
                arguments == ["a0"] || copied && arguments == ["v1"],
                "{target}: {code}"
            );
        }
    }
}

/// A library calls its own functions through linkage stubs where another module may
/// replace them. The definition tells what the call passes all the same.
#[test]
fn a_call_through_a_stub_of_the_librarys_own_function_passes_what_it_reads() {
    let source = "__attribute__((weak)) unsigned long top(const char *n, unsigned long v) {
    return v >> 8 ^ (unsigned long)n[0];
}
__attribute__((weak)) unsigned long check(const unsigned long *p, unsigned given) {
    if (given >= 132 && p[1] >= given) return 1;
    return top(\"name\", given);
}
";
    let linux: &[&str] = &["-shared", "-fPIC", "-nostdlib", "-fuse-ld=lld"];
    let directory = common::root().join("target/own-stubs");
    fs::create_dir_all(&directory).unwrap();
    let path = directory.join("input.c");
    fs::write(&path, source).unwrap();
    for (target, options) in [
        ("x86_64-linux-gnu", linux),
        ("aarch64-linux-gnu", linux),
        ("armv7-linux-gnueabihf", linux),
        ("i386-linux-gnu", linux),
        ("arm64-apple-macos13", &["-dynamiclib"]),
        ("x86_64-apple-macos13", &["-dynamiclib"]),
    ] {
        let library = directory.join(format!("{target}.so"));
        let compiled = Command::new("clang")
            .arg(format!("--target={target}"))
            .arg("-O2")
            .args(options)
            .arg(&path)
            .arg("-o")
            .arg(&library)
            .output();
        if !compiled.is_ok_and(|output| output.status.success()) {
            vlk_base::skip_test(format!("own stubs: no compiler for {target}"));
            continue;
        }
        let mut binary = Binary::open(&library).unwrap();
        let address = binary.find("check").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        let (arguments, noted) =
            printed_call(&code, "top").unwrap_or_else(|| panic!("{target}: {code}"));
        assert!(!noted && arguments.len() == 2, "{target}: {code}");
        assert!(
            arguments[0].contains("\"name\"") || arguments[0].starts_with("0x"),
            "{target}: {code}"
        );
    }
}

/// Debug information for line numbers alone names a function without its parameters. One
/// the code reads is still there to be handed on.
#[test]
fn a_parameter_the_debug_information_leaves_out_is_handed_on() {
    let source = "long release(long *);
static inline long first(long *p) { return *p; }
long clean(long *p) { if (first(p) != 5) { release(p); return 0; } return p[1]; }
";
    let options = ["-gline-tables-only", "-fno-plt", "-fPIC"];
    let Some(object) = compiled_imports("release", source, "x86_64-linux-gnu", &options) else {
        return;
    };
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("clean").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    let (arguments, noted) = printed_call(&code, "release").unwrap_or_else(|| panic!("{code}"));
    assert!(noted && arguments == ["a0"], "{code}");
}
