use crate::common;

use std::fs;
use std::process::Command;

use vlk::service::Binary;

#[test]
fn stored_function_addresses_recompile_across_architectures() {
    let program = common::Program::default();
    let source_text = r#"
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
"#;
    for target in [
        "x86_64-unknown-linux-gnu",
        "i386-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "armv7-unknown-linux-gnueabi",
        "x86_64-pc-windows-msvc",
    ] {
        let Some(mut binary) = common::compiler::object(
            "stored-function-addresses",
            &[
                &format!("--target={target}"),
                "-O0",
                "-fno-pic",
                "-fno-pie",
                "-fno-stack-protector",
            ],
            source_text,
        ) else {
            continue;
        };
        let mut code = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
        for name in ["increment", "variable", "structure", "table"] {
            let address = binary.find(name).unwrap().addr;
            let summary = common::json(&binary.summary(address, None).unwrap());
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
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        code = program.joined(&code);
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
        common::compiler::run_c("stored-function-addresses", &code);
    }
}

#[test]
fn preserved_arguments_and_boolean_guards_recompile() {
    let program = common::Program::default();
    let mut binary = common::compiler::assembled(
        "preserved-arguments-boolean",
        "x86_64-unknown-linux-gnu",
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
    );
    let mut code = String::from("#include <stdint.h>\n#include <stdbool.h>\n");
    for (name, count) in [
        ("leaf", 1),
        ("use", 2),
        ("caller", 1),
        ("guarded", 2),
        ("recursive", 2),
    ] {
        let address = binary.find(name).unwrap().addr;
        let summary = common::json(&binary.summary(address, None).unwrap());
        assert_eq!(
            summary["signature"]["parameterCount"], count,
            "{name}: {summary}"
        );
        code.push_str(&program.decompile(&mut binary, address, None).unwrap());
    }
    code = program.joined(&code);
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
    common::compiler::run_c("preserved-arguments-boolean", &code);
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
        assert_eq!(ir.declaration.entry_extensions, expected, "{directory}");
        let mut stripped = open("struct_arrays.O2.nodebug.elf");
        let function = stripped.find("item_last_key").unwrap().addr;
        let ir = &stripped.analysis(function, None).unwrap().ir;
        assert!(ir.declaration.entry_extensions.is_empty(), "{directory}");
        let mut calls = open("calls.O0.elf");
        let factorial = calls.find("factorial").unwrap().addr;
        let ir = &calls.analysis(factorial, None).unwrap().ir;
        let expected = if extended {
            [(factorial, word)].into()
        } else {
            std::collections::BTreeMap::new()
        };
        assert_eq!(ir.calls.result_extensions.callees, expected, "{directory}");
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
            ir.declaration.entry_extensions,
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
        ("i386", false),
        ("riscv32", false),
        ("mips32", false),
    ] {
        let path = common::fixtures_dir().join(format!("{directory}/calls.O2.elf"));
        let mut binary = Binary::open(&path).unwrap();
        let function = binary.find("apply_pointer").unwrap().addr;
        let ir = &binary.analysis(function, None).unwrap().ir;
        let sites: Vec<_> = ir.calls.result_extensions.sites.values().copied().collect();
        let expected = if extended { vec![word] } else { Vec::new() };
        assert_eq!(sites, expected, "{directory}");
    }
}

fn functions(target: &str, name: &str, options: &[&str], text: &str) -> vlk::service::Binary {
    let target = format!("--target={target}");
    let mut flags = vec![target.as_str(), "-O2", "-fno-pic", "-ffreestanding"];
    flags.extend(options);
    common::compiler::object(name, &flags, text)
        .unwrap_or_else(|| vlk_base::end_test(format!("no compiler for {target}")))
}

fn printed(binary: &mut vlk::service::Binary, name: &str) -> String {
    let address = binary.find(name).expect("a function").addr;
    binary.decompile(address, None).expect("decompiled")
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

/// RISC-V and MIPS n64 sign-extend an unsigned word, where C extends the variable with zeros:
/// what the code does with the whole register is not what C does with the variable at 64 bits.
#[test]
fn an_unsigned_word_is_not_read_as_a_register_that_holds_its_sign_extension() {
    for target in ["riscv64-linux-gnu", "mips64el-linux-gnuabi64"] {
        let mut binary = functions(
            target,
            "words",
            &["-g"],
            "unsigned getuid(void);\n\
             unsigned quotient(unsigned x) { return x / 4294967294u; }\n\
             int below(unsigned x) { return x < 3000000000u; }\n\
             int less(unsigned x, unsigned y) { return x < y; }\n\
             int high(void) { return getuid() > 0xfffffff0u; }\n\
             int same(unsigned id) { return getuid() == id; }\n\
             unsigned who(void) { return getuid(); }\n",
        );
        for name in ["quotient", "below", "less", "high", "same", "who"] {
            let code = printed(&mut binary, name);
            assert!(
                !code.contains("uint64_t") && !code.contains("long"),
                "{target}\n{code}"
            );
        }
        assert!(printed(&mut binary, "less").contains("x < y"), "{target}");
        assert!(
            printed(&mut binary, "who").contains("return getuid();"),
            "{target}"
        );
    }
}

/// Where the result comes back in the register of the first argument, a caller that ignores it
/// shows that a function which leaves the register alone returns nothing.
#[test]
fn a_function_whose_result_no_caller_reads_returns_nothing() {
    let mut outcomes = Vec::new();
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
        for name in ["nothing", "bump"] {
            let code = printed(&mut binary, name);
            let right = code.contains(&format!("void {name}("));
            outcomes.push((
                format!("{name} {target}"),
                if right { Ok(()) } else { Err(code) },
            ));
        }
    }
    common::only_known_gaps(
        &[(
            "bump armv7-linux-gnueabihf",
            "at -O2 it steps through the array in r0, which leaves a value there",
        )],
        &outcomes,
    );
}

/// A function that only takes the address of another reads none of its results, but
/// whoever calls that one through the address may.
#[test]
fn a_function_reached_through_its_address_returns_its_result() {
    let object = common::compiler::assembled_file(
        "address-taken",
        "aarch64-linux-gnu",
        ".globl _start, next, forward, handler
.type _start, %function
_start:
    adrp x0, :got:handler
    ldr x0, [x0, :got_lo12:handler]
    mov w1, #0
    b run
.type run, %function
run:
    adrp x8, kept
    str x0, [x8, :lo12:kept]
    ret
.type next, %function
next:
    add w0, w0, #1
    ret
.type forward, %function
forward:
    b next
.type handler, %function
handler:
    mov w0, #1
    b forward
.local kept
.comm kept, 8, 8
",
    );
    let image = common::compiler::link("address-taken", &["-pie", "--no-relax"], &[&object]);
    let mut binary = Binary::open(&image).expect("the program");
    for name in ["handler", "forward"] {
        let code = printed(&mut binary, name);
        assert!(code.contains("return "), "{code}");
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
fn compiled_imports(name: &str, source: &str, target: &str, options: &[&str]) -> Option<Binary> {
    let target = format!("--target={target}");
    let mut flags = vec![target.as_str(), "-O2", "-ffp-contract=off"];
    flags.extend(options);
    common::compiler::object(name, &flags, source)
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

const IMPORT_GAPS: &[(&str, &str)] = &[
    ("between i386-linux-gnu", TWO_WORDS),
    ("constants i386-linux-gnu", TWO_WORDS),
    ("handed i386-linux-gnu", TWO_WORDS),
];
const TWO_WORDS: &str = "a constant double is stored as two words, passed as two arguments";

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
    let mut outcomes = Vec::new();
    for (target, options) in TARGETS {
        let Some(mut binary) = compiled_imports("floats", IMPORTS, target, options) else {
            continue;
        };
        let mut printed = |caller: &str| {
            let address = binary.find(caller).unwrap().addr;
            binary.decompile(address, None).unwrap()
        };
        for (caller, callee, count, value) in IMPORT_CALLS {
            let code = printed(caller);
            let (arguments, noted) =
                printed_call(&code, callee).unwrap_or_else(|| panic!("{target}: {code}"));
            let right = (noted
                || arguments.len() >= count && code.contains(value) && !code.contains("undefined"))
                // As numbers, not as the bits of their registers.
                && !arguments
                    .iter()
                    .any(|argument| argument.contains(".value = "))
                && code.contains(&format!("double {callee}();"));
            outcomes.push((
                format!("{caller} {target}"),
                if right { Ok(()) } else { Err(code) },
            ));
        }
        // The register left out before the double of its call is no parameter.
        let declarations = [
            ("after", "double get()"),
            ("later", "float little()"),
            ("constants", "double constants(void) {"),
        ];
        for (caller, declared) in declarations {
            let code = printed(caller);
            assert!(code.contains(declared), "{target}: {code}");
        }
    }
    common::only_known_gaps(IMPORT_GAPS, &outcomes);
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
            let Some(mut binary) = compiled_imports(name, source, target, &options) else {
                continue;
            };
            let address = binary.find("narrow").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let (arguments, noted) =
                printed_call(&code, "out").unwrap_or_else(|| panic!("{target}: {code}"));
            // The words stored for the call show them on i386.
            if target.starts_with("i386") {
                assert!(!noted && arguments.len() == 2, "{target}: {code}");
                continue;
            }
            let expected: &[&str] = if debug.is_some() { &["a", "b"] } else { &[] };
            assert_eq!(arguments, expected, "{target}: {code}");
            assert!(noted, "{target}: {code}");
            assert!(!code.contains(" out(void);"), "{target}: {code}");
            let address = binary.find("wide").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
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
        // One 64-bit argument is the same two words.
        let both = if target.starts_with("riscv32") {
            "wide_out((uint32_t)v1, (uint32_t)(v1 >> 32))"
        } else {
            "wide_out((uint64_t)wide_out(a0, a1))"
        };
        assert!(
            code.replace("/* unknown call arguments */ ", "")
                .contains(both),
            "{target}\n{code}"
        );
        let code = printed(&mut binary, "narrow");
        // The word it returns, whatever else its declaration says it does.
        assert!(
            code.replace("/* unknown call arguments */ ", "")
                .lines()
                .map(str::trim)
                .any(|line| {
                    line.contains("(uint32_t)(narrow_out(")
                        || line.contains("(uint32_t)narrow_out(")
                        || line.starts_with("uint32_t ") && line.contains(" = narrow_out(")
                }),
            "{target}\n{code}"
        );
    }
}

/// A linker leaves a call of an undefined weak function pointing at itself or
/// at zero, neither of which is a function. A linker's thunk hands on what
/// such a call returns.
#[test]
fn a_call_left_unresolved_returns_both_words_its_caller_reads() {
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    for (file, functions) in [
        ("riscv32/divmod_a64.O2.elf", &["lmod10"][..]),
        (
            "powerpc/divmod_a64.O2.elf",
            &["lmod3", "__LongThunk___moddi3"][..],
        ),
    ] {
        let mut binary = vlk::service::Binary::open(&fixtures.join(file)).expect("a fixture");
        for name in functions {
            let code = printed(&mut binary, name);
            assert!(
                !code.contains("also returned by the call"),
                "{file}\n{code}"
            );
            assert!(code.contains("\nuint64_t "), "{file}\n{code}");
            let narrow = |line: &str| {
                let line = line.trim_start();
                line.starts_with("int32_t ") || line.starts_with("uint32_t ")
            };
            assert!(!code.lines().any(narrow), "{file}\n{code}");
            assert!(!code.contains("on entry"), "{file}\n{code}");
            assert!(
                !code.contains("__LongThunk___moddi3(void)"),
                "{file}\n{code}"
            );
        }
    }
}

/// Windows x64 gives each argument the register of its position, of either kind.
#[test]
fn calls_on_windows_pass_floats_in_the_registers_of_their_positions() {
    let text = "__attribute__((noinline)) double later(int k, double x) { return x * k; }\n\
         __attribute__((noinline)) double first(double x, int k) { return x - k; }\n\
         double use(int n, double y) { return later(n + 2, y * 3) + first(y * 5, n + 7); }\n";

    let Some(mut binary) = common::compiler::object(
        "calls-windows-pass",
        &["--target=x86_64-pc-windows-msvc", "-O2"],
        text,
    ) else {
        return;
    };
    let address = binary.find("use").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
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
    let mut outcomes = Vec::new();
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
        let code = printed(&mut binary, "pass");
        let right = code.contains("pick(b)");
        outcomes.push((target.to_owned(), if right { Ok(()) } else { Err(code) }));
    }
    common::only_known_gaps(&[], &outcomes);
}

/// A function that returns the structure a callee builds in the memory it was given
/// itself takes no address, however many calls lie between.
#[test]
fn a_structure_a_callee_returns_is_returned_whole() {
    let source = "struct s { long a, b, c; };
__attribute__((noinline)) struct s pick(long x) {
    struct s r = { x, x * 3, x + 5 };
    return r;
}
__attribute__((noinline)) struct s tail(long x) { return pick(x + 1); }
__attribute__((noinline)) struct s far(long x) { return tail(x * 7); }
";
    let Some(mut binary) = compiled_imports("tail", source, "aarch64-linux-gnu", &[]) else {
        return;
    };
    for name in ["pick", "tail", "far"] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("return result;"), "{code}");
        assert!(!code.contains("a1) {"), "{code}");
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
    for (target, options) in TARGETS {
        let Some(mut binary) = compiled_imports("inside", source, target, options) else {
            continue;
        };
        for (caller, callee) in [("inside", "outside"), ("in", "inside")] {
            let address = binary.find(caller).unwrap().addr;
            let code = common::unnumbered(&binary.decompile(address, None).unwrap());
            let (arguments, _) =
                printed_call(&code, callee).unwrap_or_else(|| panic!("{target}: {code}"));
            let copied = code.contains(" v = a0;");
            assert!(
                arguments == ["a0"] || copied && arguments == ["v"],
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
    let directory = common::scratch("own-stubs");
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
        // Only the linker of the system makes these libraries.
        if target.contains("apple") && !cfg!(target_os = "macos") {
            continue;
        }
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
        let code = binary.decompile(address, None).unwrap();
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
    let Some(mut binary) = compiled_imports("release", source, "x86_64-linux-gnu", &options) else {
        return;
    };
    let address = binary.find("clean").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    let (arguments, noted) = printed_call(&code, "release").unwrap_or_else(|| panic!("{code}"));
    assert!(noted && arguments == ["a0"], "{code}");
}

/// The name of a library function says that a call does not return only where the
/// function is the library's: a program's own `err` returns when its code does.
#[test]
fn a_function_of_the_program_returns_as_its_code_does_whatever_its_name() {
    let source = "int sink(int); void errx(int, const char *, ...) __attribute__((noreturn));
#define FUNCTION __attribute__((noinline))
FUNCTION int err(int a) { return sink(a) + 1; }
int use(int a) { return sink(err(a)) * 3; }
int leave(int a) { if (a) errx(a, \"left\"); return sink(a) * 5; }
";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "riscv64-linux-gnu",
        "powerpc64le-linux-gnu",
        "x86_64-apple-darwin",
    ] {
        let mut binary = functions(target, "own_err", &["-std=c11"], source);
        let code = printed(&mut binary, "use");
        assert!(
            code.contains("sink(") && code.contains("return "),
            "{target}\n{code}"
        );
        let code = printed(&mut binary, "leave");
        let left = code.split("errx(").nth(1).expect("a call");
        let after = left.split_once(";\n").expect("a statement").1.trim_start();
        assert!(
            after.starts_with('}') || after.starts_with("__builtin"),
            "{target}\n{code}"
        );
    }
}

/// A function that clears the registers it used before it returns seems to return values in
/// them. The float arguments that a variadic one saves stay what it finds there. None of them
/// is a parameter it names.
#[test]
fn a_variadic_function_that_clears_its_registers_keeps_its_further_arguments() {
    let source = "typedef __builtin_va_list list; void sink(const char *, list);
__attribute__((noinline)) void report(const char *format, ...) {
    list l; __builtin_va_start(l, format); sink(format, l); __builtin_va_end(l); }
long none(long a) { report(\"a\"); report(\"b\"); return a; }
long some(long a, long b) { report(\"%ld\", b); return a; }
";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for cleared in ["skip", "used"] {
            let option = format!("-fzero-call-used-regs={cleared}");
            let mut binary = functions(target, "cleared-variadic", &[&option], source);
            let code = printed(&mut binary, "report");
            let mut lines = code.lines();
            let head = lines.find(|line| line.contains(" report(") && line.ends_with('{'));
            let head = head.unwrap_or_else(|| panic!("{target}\n{code}"));
            let named = head.ends_with(" a0, ...) {");
            assert!(named, "{target} {cleared}\n{code}");
            for (name, count) in [("none", 1), ("some", 2)] {
                let code = printed(&mut binary, name);
                let (arguments, noted) =
                    printed_call(&code, "report").unwrap_or_else(|| panic!("{target}\n{code}"));
                assert!(!noted && arguments.len() == count, "{target}\n{code}");
            }
        }
    }
}

/// Where the caller makes the room that a function saves its registers in, an aggregate that it
/// takes is saved there as further arguments are. One that hands the place to a function of the
/// library as a list is variadic.
#[test]
fn a_function_that_hands_a_list_to_the_library_is_variadic() {
    let source = "typedef __builtin_va_list list; int vprintf(const char *, list);
struct three { long v[3]; }; void take(struct three *);
int report(const char *format, ...) {
    list l; __builtin_va_start(l, format); int r = vprintf(format, l); __builtin_va_end(l); return r; }
void aggregate(long a, struct three s) { take(&s); }
";
    for target in [
        "mips-linux-gnu",
        "powerpc64le-linux-gnu",
        "x86_64-pc-windows-msvc",
        "riscv64-linux-gnu",
    ] {
        for level in ["-O0", "-O2"] {
            let mut binary = functions(target, "listed-variadic", &[level], source);
            let code = printed(&mut binary, "report");
            assert!(
                code.contains("a0, ...) {") && code.contains("a0, varargs)"),
                "{target} {level}\n{code}"
            );
            let code = printed(&mut binary, "aggregate");
            assert!(!code.contains("..."), "{target} {level}\n{code}");
        }
    }
}

/// A variadic function whose named arguments go on past the argument registers names those on
/// the stack too, and a call passes them before the further ones, in registers or not.
#[test]
fn a_variadic_function_names_arguments_on_the_stack() {
    let source = "typedef __builtin_va_list list; void sink(const char *, list); extern long g;
#define F __attribute__((noinline)) void
#define PASS(l, format) list l; __builtin_va_start(l, format); sink(format, l); __builtin_va_end(l);
F seven(long a, long b, long c, long d, long e, long f, const char *format, ...) {
    g = a + b * c - d + e * f; PASS(l, format) }
F nine(long a, long b, long c, long d, long e, long f, long i, long j, const char *format, ...) {
    g = a + b * c - d + e * f + i * 3 - j; PASS(l, format) }
F mixed(long a, double b) { seven(a, 2, 3, 4, 5, 6, \"%ld %f\", a, b); }
F alone(long a) { seven(a, 2, 3, 4, 5, 6, \"none\"); }
F more(long a, long b) { nine(a, b, 3, 4, 5, 6, 7, 8, \"%ld %ld\", b, a); }
";
    let calls = [
        ("mixed", "seven", 9, 6),
        ("alone", "seven", 7, 6),
        ("more", "nine", 11, 8),
    ];
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            let mut binary = functions(target, "variadic-named-stacked", &[level], source);
            for (name, count) in [("seven", 7), ("nine", 9)] {
                let code = printed(&mut binary, name);
                let head = code
                    .lines()
                    .find(|line| line.contains(&format!(" {name}(")));
                let list = head
                    .and_then(|head| head.split_once('('))
                    .expect("a head")
                    .1;
                assert_eq!(
                    list.split(", ").count(),
                    count + 1,
                    "{target} {level}\n{code}"
                );
                assert!(list.ends_with(", ...) {"), "{target} {level}\n{code}");
            }
            for (name, callee, count, format) in calls {
                let code = printed(&mut binary, name);
                let (arguments, noted) =
                    printed_call(&code, callee).unwrap_or_else(|| panic!("{target}\n{code}"));
                assert!(
                    !noted && arguments.len() == count,
                    "{target} {level}\n{code}"
                );
                assert!(arguments[format].contains('"'), "{target} {level}\n{code}");
                if name != "alone" {
                    let further = if name == "mixed" {
                        ["a0", "a1"]
                    } else {
                        ["a1", "a0"]
                    };
                    assert_eq!(arguments[format + 1..], further, "{target} {level}\n{code}");
                }
            }
        }
    }
}

/// Asserts that `name` passes `counts` arguments to `callee`, in the order of its calls, and
/// has no note.
fn assert_passed(binary: &mut vlk::service::Binary, name: &str, callee: &str, counts: &[usize]) {
    let code = printed(binary, name);
    let name = format!("{callee}(");
    // Through a cast where the definition has another list.
    let direct = code.replace(&format!("{callee})("), &name);
    let body = direct.split_once("{\n").expect("a body").1;
    let calls: Vec<usize> = body
        .split(&name)
        .skip(1)
        .filter_map(|after| printed_call(&format!(" {name}{after}"), callee))
        .map(|(arguments, _)| arguments.len())
        .collect();
    assert_eq!(calls, counts, "{callee}\n{code}");
    assert!(!code.contains("unknown call arguments"), "{code}");
}

/// A register pushed before the arguments of a call to keep the stack aligned is none of them
/// where the format asks for no more.
#[test]
fn a_word_pushed_for_alignment_is_not_what_a_format_asks_for() {
    let source = r#"
__attribute__((noinline)) void full(long a, long b, long c, long d, long e, long f,
    const char *format, ...) {
    extern long g; extern void sink(const char *, __builtin_va_list);
    __builtin_va_list l; g = a + b * c - d + e * f; __builtin_va_start(l, format);
    sink(format, l); __builtin_va_end(l); }
#define PASS "movq %rax, %rdi; movl $2, %esi; movl $3, %edx; movl $4, %ecx; movl $5, %r8d;" \
    "movl $6, %r9d;"
__asm__(".text; .type other, @function; other: movl $9, %eax; ret; .size other, .-other;"
    ".globl none; .type none, @function; none: pushq %rbx; call other; pushq %rax;"
    PASS "leaq plain(%rip), %rax; pushq %rax; xorl %eax, %eax; call full; addq $16, %rsp;"
    "popq %rbx; ret; .size none, .-none;"
    ".globl one; .type one, @function; one: call other; pushq %rax; pushq $7;" PASS
    "leaq number(%rip), %rax; pushq %rax; xorl %eax, %eax; call full; addq $24, %rsp; ret;"
    ".size one, .-one; .section .rodata.str1.1, \"aMS\", @progbits, 1;"
    "plain: .asciz \"nothing asked for\"; number: .asciz \"%ld units\";");
"#;
    let mut binary = functions("x86_64-linux-gnu", "variadic-filled", &[], source);
    assert_passed(&mut binary, "none", "full", &[7]);
    assert_passed(&mut binary, "one", "full", &[8]);
}

/// The vector register that copies a structure is no result, also where the integer one holds
/// only what a check of the stack guard left. One that a function loads for nothing else is.
#[test]
fn a_vector_that_is_only_copied_is_no_result() {
    let source = r#"
#define ENTER "subq $24, %rsp; movq %fs:40, %rax; movq %rax, 8(%rsp);"
#define LEAVE "movq 8(%rsp), %rax; subq %fs:40, %rax; jne 1f; addq $24, %rsp; ret;" \
    "1: call __stack_chk_fail;"
#define FUNCTION(name, body) ".globl " name "; .type " name ", @function; " name ": " body \
    ".size " name ", .-" name ";"
#define COPY "movups (%rsi), %xmm0; movups %xmm0, (%rdi);"
__asm__(".text;" FUNCTION("copied", COPY "ret;") FUNCTION("checked", ENTER COPY LEAVE)
    FUNCTION("loaded", ENTER "movsd (%rdi), %xmm0;" LEAVE)
    FUNCTION("both", ENTER "movsd (%rsi), %xmm0; movsd %xmm0, (%rdi);" LEAVE));
"#;
    let mut binary = functions("x86_64-linux-gnu", "vector-copied", &[], source);
    for (name, result) in [
        ("copied", "void"),
        ("checked", "void"),
        ("loaded", "double"),
        ("both", "double"),
    ] {
        let code = printed(&mut binary, name);
        assert!(code.contains(&format!("\n{result} {name}(")), "{code}");
    }
}

/// A register pushed before a call of a variadic function only to keep the stack aligned is no
/// parameter where the format asks for no more, whatever another call finds in its place. One
/// that it asks for is, one that each caller sets, and the format itself.
#[test]
fn a_word_pushed_past_what_a_format_asks_for_is_no_parameter() {
    let source = r#"
__attribute__((noinline)) void full(long a, long b, long c, long d, long e, long f,
    const char *format, ...) {
    extern long g; extern void sink(const char *, __builtin_va_list);
    __builtin_va_list l; g = a + b * c - d + e * f; __builtin_va_start(l, format);
    sink(format, l); __builtin_va_end(l); }
#define PASS "movl $2, %esi; movl $3, %edx; movl $4, %ecx; movl $5, %r8d; movl $6, %r9d;"
#define CALL(name, format) ".globl " name "; .type " name ", @function; " name ": subq $8, %rsp; pushq %rdx;" \
    PASS format "pushq %rax; xorl %eax, %eax; call full; addq $24, %rsp; ret;" \
    ".size " name ", .-" name ";"
__asm__(".text;" CALL("aligned", "leaq plain(%rip), %rax;") CALL("asked", "leaq number(%rip), %rax;")
    CALL("untold", "movq chosen(%rip), %rax;") CALL("set", "movq chosen(%rip), %rax;")
    ".globl format; .type format, @function; format: pushq %rdx;" PASS
    "xorl %eax, %eax; call full; addq $8, %rsp; ret; .size format, .-format;"
    ".globl either; .type either, @function; either: pushq %rbx; movq %rdi, %rbx; testq %rdi, %rdi;"
    "je 1f; pushq %rdx;" PASS "leaq plain(%rip), %rax; pushq %rax; xorl %eax, %eax; call full;"
    "addq $16, %rsp; popq %rbx; ret; 1: pushq %rbx;" PASS "leaq number(%rip), %rax; pushq %rax;"
    "xorl %eax, %eax; call full; addq $16, %rsp; popq %rbx; ret; .size either, .-either;"
    ".section .rodata.str1.1, \"aMS\", @progbits, 1;"
    "plain: .asciz \"nothing asked for\"; number: .asciz \"%ld units\";");
const char *chosen;
void set(long, long, long);
void caller(long a, long b) { set(a, 1, b * 3); set(b, 2, a * 5); }
"#;
    let mut binary = functions("x86_64-linux-gnu", "variadic-aligned", &[], source);
    for (name, count) in [
        ("aligned", 1),
        ("asked", 3),
        ("untold", 1),
        ("set", 3),
        ("format", 3),
        ("either", 1),
    ] {
        let code = printed(&mut binary, name);
        let list = code
            .split_once(&format!(" {name}("))
            .expect("a definition")
            .1;
        let list = list.split_once(')').expect("a list").0;
        assert_eq!(list.split(", ").count(), count, "{name}\n{code}");
    }
}

/// A System V variadic function may move the stack by a push and a pop of the register with the
/// count of float registers before it looks at that.
#[test]
fn a_variadic_function_may_push_the_count_of_float_registers() {
    let source = r#"
__asm__(".text; .globl moved; .type moved, @function; moved: pushq %rax; popq %rax;"
    "subq $216, %rsp; movq 224(%rsp), %r10; testb %al, %al; je 1f;"
    "movaps %xmm0, 80(%rsp); movaps %xmm1, 96(%rsp); movaps %xmm2, 112(%rsp);"
    "movaps %xmm3, 128(%rsp); movaps %xmm4, 144(%rsp); movaps %xmm5, 160(%rsp);"
    "movaps %xmm6, 176(%rsp); movaps %xmm7, 192(%rsp); 1: leaq 232(%rsp), %rax;"
    "movl $48, (%rsp); movl $48, 4(%rsp); movq %rax, 8(%rsp); leaq 32(%rsp), %rax;"
    "movq %rax, 16(%rsp); movq %rsp, %rax; pushq %rax; pushq %r10; call sink;"
    "addq $232, %rsp; ret; .size moved, .-moved;");
void moved(long, long, long, long, long, long, const char *, ...); extern long g;
void none(long a) { moved(a, 2, 3, 4, 5, 6, "none\n"); g = a; }
void some(long a, double b) { moved(a, 2, 3, 4, 5, 6, "%ld %f units\n", a, b); g = a; }
void more(long a, long b) { moved(a, b, 3, 4, 5, 6, "%ld %ld %ld units\n", a, b, 3L); g = a; }
"#;
    let mut binary = functions("x86_64-linux-gnu", "variadic-pushed", &[], source);
    let code = printed(&mut binary, "moved");
    assert!(code.contains(" a5, uint64_t a6, ...) {"), "{code}");
    for (name, count) in [("none", 7), ("some", 9), ("more", 10)] {
        assert_passed(&mut binary, name, "moved", &[count]);
    }
}

const LIST_SINK: &str = "extern int g; __attribute__((noinline)) int sink(const char *f, \
    __builtin_va_list l) { return g + *f + __builtin_va_arg(l, int); }\n";

/// The list of a variadic function of 32-bit ARM starts at the first further argument, which
/// may be past the registers. Code that returns early saves them later.
#[test]
fn a_variadic_function_of_arm_may_save_its_registers_late() {
    let source = r#"
__asm__(".text; .thumb; .syntax unified;"
    ".globl late; .type late, %function; late: tst.w r0, #16; beq 1f; cbnz r1, 2f;"
    "1: push {r2, r3}; push {lr}; sub sp, #12; add r1, sp, #20; str r1, [sp, #4];"
    "ldr r0, [sp, #16]; bl sink; movs r0, #1; add sp, #12; ldr lr, [sp], #4; add sp, #8;"
    "bx lr; 2: movs r0, #0; bx lr; .size late, .-late;"
    ".globl past; .type past, %function; past: push {r3}; push {r4, lr}; sub sp, #12;"
    "add r3, sp, #20; adds r4, r0, r1; ldr r0, [r3], #4; add r4, r2; str r3, [sp, #4];"
    "mov r1, r3; bl sink; add r0, r4; add sp, #12; pop.w {r4, lr}; add sp, #4; bx lr;"
    ".size past, .-past;");
int late(int, int, const char *, ...), past(int, int, int, const char *, ...);
int some(int a, int b) {
    return late(16, 0, "%d %d %d\n", a, b, 7) + past(a, b, 3, "%d %d units\n", b, a) + 1; }
int none(int a, int b) { return late(a, b, "none\n") + past(1, 2, 3, "none\n") + 1; }
"#;
    let source = [LIST_SINK, source].concat();
    let mut binary = functions("thumbv7m-none-eabi", "variadic-late", &[], &source);
    for (callee, some, none) in [("late", 6, 3), ("past", 6, 4)] {
        assert_passed(&mut binary, "some", callee, &[some]);
        assert_passed(&mut binary, "none", callee, &[none]);
    }
}

/// A register past what the format asks for that serves something else as well is not passed: one
/// popped to move the stack, one a system register is set from, and the half of a product nothing
/// reads. One written for the call alone is, as the text may then be no format.
#[test]
fn what_the_code_leaves_past_a_format_is_not_passed() {
    let source = r#"
__asm__(".text; .thumb; .syntax unified;"
    ".globl popped; .type popped, %function; popped: push {r3, lr}; bl other; pop.w {r3, lr};"
    "movs r2, #7; ldr r1, 1f; movs r0, #1; b.w say; .align 2; 1: .word number;"
    ".size popped, .-popped;"
    ".globl masked; .type masked, %function; masked: push {r4, lr}; movs r3, #95;"
    "msr basepri, r3; ldr r1, 1f; movs r0, #1; bl say; pop {r4, pc}; .align 2; 1: .word plain;"
    ".size masked, .-masked;"
    ".globl halved; .type halved, %function; halved: push {r4, lr}; umull r3, r2, r0, r1;"
    "ldr r1, 1f; movs r0, #1; bl say; pop {r4, pc}; .align 2; 1: .word number;"
    ".size halved, .-halved;"
    ".globl passed; .type passed, %function; passed: push {r4, lr}; ldrd r2, r3, [r0];"
    "ldr r1, 1f; movs r0, #1; bl say; pop {r4, pc}; .align 2; 1: .word plain;"
    ".size passed, .-passed; .section .rodata.str1.1, \"aMS\", %progbits, 1;"
    "number: .asciz \"%d units\"; plain: .asciz \"nothing asked for\"; .text;");
__attribute__((noinline)) int other(void) { return g; }
__attribute__((noinline)) int say(int to, const char *format, ...) {
    __builtin_va_list l; __builtin_va_start(l, format);
    int result = sink(format, l) + to; __builtin_va_end(l); return result; }
"#;
    let source = [LIST_SINK, source].concat();
    let target = "thumbv7em-none-eabi";
    let mut binary = functions(target, "variadic-left", &[], &source);
    for (name, count) in [("popped", 3), ("masked", 2), ("halved", 3), ("passed", 4)] {
        assert_passed(&mut binary, name, "say", &[count]);
    }
}

/// A function that keeps the start of a list right below the arguments on the stack is variadic,
/// and hands none of its further arguments on in place. One that keeps the address of a
/// structure there is not, as all its calls fill the registers.
#[test]
fn a_list_kept_below_the_arguments_makes_a_function_variadic() {
    let source = r#"
typedef __builtin_va_list List;
extern int g; int outside(const char *, List); void take(int *);
struct five { int v[5]; };
__attribute__((noinline)) int plain(const char *format, ...) {
    List l; __builtin_va_start(l, format); int result = outside(format, l) + 1;
    __builtin_va_end(l); return result; }
__attribute__((noinline)) int second(int n, const char *format, ...) {
    List l; if (!n) return 0;
    __builtin_va_start(l, format); int result = outside(format, l) + n;
    __builtin_va_end(l); return result; }
__attribute__((noinline)) int whole(int n, struct five all) {
    int *volatile kept = all.v; take(kept); return n + all.v[1]; }
int calls(int a, int b) {
    struct five all = {{a, b, 3, 4, 5}};
    return plain("%d %d\n", a, b) + plain("none\n") + second(a, "%d\n", b) + whole(a, all); }
"#;
    for target in [
        "thumbv7m-none-eabi",
        "armv7-linux-gnueabihf",
        "thumbv7-windows-msvc",
        "armv7-apple-ios",
        "riscv32-unknown-elf",
    ] {
        for optimization in ["-O0", "-O2"] {
            let options = [optimization];
            let mut binary = functions(target, "variadic-listed", &options, source);
            for (name, named) in [("plain", 1), ("second", 2)] {
                let code = printed(&mut binary, name);
                let header = code.lines().find(|line| line.ends_with(") {")).unwrap();
                assert!(
                    header.ends_with(", ...) {"),
                    "{target} {optimization}\n{code}"
                );
                assert_eq!(
                    header.matches(", ").count(),
                    named,
                    "{target} {optimization}\n{code}"
                );
                assert!(
                    code.contains("va_start(") && !code.contains(" on entry */"),
                    "{target} {optimization}\n{code}"
                );
                let (passed, _) = printed_call(&code, "outside").unwrap();
                assert_eq!(passed.len(), 2, "{target} {optimization}\n{code}");
            }
            assert!(
                !printed(&mut binary, "whole").contains("..."),
                "{target} {optimization}"
            );
            assert_passed(&mut binary, "calls", "plain", &[3, 1]);
            assert_passed(&mut binary, "calls", "second", &[3]);
        }
    }
}

/// The last named argument saved with the further ones stays a parameter, whether or not the
/// function keeps the list.
#[test]
fn a_named_argument_saved_for_the_list_stays_named() {
    let source = r#"
__asm__(".text; .thumb; .syntax unified; .globl kept; .type kept, %function;"
    "kept: push {r1, r2, r3}; push {r4, lr}; sub sp, #12; add r1, sp, #24; str r1, [sp, #4];"
    "mov r4, r0; ldr r0, [sp, #20]; bl sink; add r0, r4; add sp, #12; pop.w {r4, lr};"
    "add sp, #12; bx lr; .size kept, .-kept;"
    ".globl loose; .type loose, %function; loose: push {r1, r2, r3}; push {r4, lr}; sub sp, #12;"
    "add r1, sp, #24; mov r4, r0; ldr r0, [sp, #20]; bl sink; add r0, r4; add sp, #12;"
    "pop.w {r4, lr}; add sp, #12; bx lr; .size loose, .-loose;");
int kept(int, const char *, ...), loose(int, const char *, ...);
int calls(int a, int b) {
    int first = kept(a, "none\n") + kept(b, "%d units\n", a);
    return first + loose(a, "%d units\n", b) + loose(b, "none\n"); }
"#;
    let source = [LIST_SINK, source].concat();
    let mut binary = functions("thumbv7m-none-eabi", "variadic-named", &[], &source);
    for (name, counts) in [("kept", [2, 3]), ("loose", [3, 2])] {
        let code = printed(&mut binary, name);
        let header = code.lines().find(|line| line.ends_with(") {")).unwrap();
        assert!(header.ends_with(" a1, ...) {"), "{code}");
        assert_passed(&mut binary, "calls", name, &counts);
    }
}

/// The format of a call tells its arguments also where a relocation moves its address, which
/// the code loads from beside itself.
#[test]
fn a_format_whose_address_is_relocated_is_read() {
    let source = r#"
__attribute__((noinline)) int report(const char *format, ...) {
    __builtin_va_list l; __builtin_va_start(l, format); int r = sink(format, l);
    __builtin_va_end(l); return r; }
int some(int a, int b) {
    return report("%d %d %d %d units\n", a, b, 3, 4) + report("%d units\n", a) + 1; }
int left(int a, int b) { return report("%d units\n", b) + 1; }
"#;
    let source = [LIST_SINK, source].concat();
    let target = "--target=armv5te-linux-gnueabi";
    let flags = [target, "-O2", "-fno-pic", "-ffreestanding"];
    let Some(object) = common::compiler::object_file("relocated-format", &flags, &source) else {
        return;
    };
    let flags = ["-shared", "-z", "notext"];
    let image = common::compiler::link("relocated-format", &flags, &[&object]);
    let mut binary = vlk::service::Binary::open(&image).unwrap();
    assert_passed(&mut binary, "some", "report", &[5, 2]);
    assert_passed(&mut binary, "left", "report", &[2]);
}

/// A variadic function that ignores its arguments reads no register at all, but its calls give
/// the count of float registers. The calls of others that ignore theirs give none.
#[test]
fn a_function_whose_calls_count_float_registers_takes_further_arguments() {
    let source = r#"
__asm__(".text; .globl quiet; .type quiet, @function; quiet: ret; .size quiet, .-quiet;"
    ".globl plain; .type plain, @function; plain: ret; .size plain, .-plain;");
void quiet(const char *, ...), plain(long, long); extern long g;
void none(long a) { quiet("none\n"); g = a; }
void some(long a, double b) { quiet("%ld %f units\n", a, b); plain(a, 3); g = a; }
void more(long a, long b, long c) { quiet("%ld %ld units\n", c, a); plain(7, a); g = a; }
"#;
    let mut binary = functions("x86_64-linux-gnu", "variadic-ignored", &[], source);
    assert!(printed(&mut binary, "plain").contains(" plain(int64_t a0, int64_t a1) {"));
    for (name, count) in [("none", 1), ("some", 3), ("more", 3)] {
        assert_passed(&mut binary, name, "quiet", &[count]);
    }
    assert_passed(&mut binary, "more", "plain", &[2]);
}

/// Code clears the register that held the guard of its frame, which is no count of float
/// registers for the call after it.
#[test]
fn a_cleared_guard_is_no_count_of_float_registers() {
    let source = r#"
__asm__(".text; .globl stub; .type stub, @function; stub: xorl %eax, %eax; ret; .size stub, .-stub;");
int stub(const char *, long); void use(long *); extern long g;
#define GUARD(slot) __asm__ volatile("movq %%fs:0x28, %%rax; movq %%rax, %0; xorl %%eax, %%eax" \
    : "=m"(slot) : : "rax", "cc")
long first(long a, long b, long c) { long slot; GUARD(slot); g = stub("one", 5); use(&slot); return c; }
long later(long a, long b, long c) { use(&a); if (g) g = stub("two", 7); return c; }
"#;
    let mut binary = functions("x86_64-linux-gnu", "guard-cleared", &[], source);
    for name in ["first", "later"] {
        assert_passed(&mut binary, name, "stub", &[2]);
    }
}

/// A variadic function saves no float register that holds a named argument. The call passes it
/// before every further argument.
#[test]
fn a_variadic_function_names_the_floats_it_does_not_save() {
    let source = "typedef __builtin_va_list list; void sink(const char *, list);
extern long g; extern double h;
#define F __attribute__((noinline))
#define PASS(l, format) list l; __builtin_va_start(l, format); sink(format, l); __builtin_va_end(l);
F void scaled(double by, const char *format, ...) { h = by * 3; PASS(l, format) }
F void plain(const char *format, ...) { PASS(l, format) }
F int sum(double by, int count, double other, ...) {
    list l; __builtin_va_start(l, other); double s = other;
    for (int i = 0; i < count; i++)
        s += by * __builtin_va_arg(l, double) + __builtin_va_arg(l, int);
    __builtin_va_end(l); h = s; return count; }
F void full(long a, long b, long c, long d, long e, long f, double x, long s, double y,
            const char *format, ...) {
    g = a + b * c - d + e * f - s; h = x - y; PASS(l, format) }
F void one(long a, double c) { scaled(c, \"%ld %f\", a, c * 2); g = a; }
F void two(double c) { plain(\"%f units\", c); h = c; }
F int three(double c, double d) { return sum(c, 2, d, 1.5, 7, d * d, 9); }
F void four(long a, double c, double d) { full(a, 2, 3, 4, 5, 6, c, 7, d, \"%f %ld\", c * d, a); }
";
    let calls = [
        ("one", "scaled", "\"%ld %f\", a1, a0, "),
        ("two", "plain", "\"%f units\", a0)"),
        ("three", "sum", "(2, a0, a1, 7, 9, 1.5"),
    ];
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            let mut binary = functions(target, "variadic-named-floats", &[level], source);
            for (name, integers, doubles) in [
                ("scaled", 1, 1),
                ("plain", 1, 0),
                ("sum", 1, 2),
                ("full", 8, 2),
            ] {
                let code = printed(&mut binary, name);
                let head = code
                    .lines()
                    .find(|line| line.contains(&format!(" {name}(")));
                let list = head
                    .and_then(|head| head.split_once('('))
                    .expect("a head")
                    .1;
                assert_eq!(
                    list.matches("double a").count(),
                    doubles,
                    "{target} {level}\n{code}"
                );
                assert_eq!(
                    list.matches(", ").count(),
                    integers + doubles,
                    "{target}\n{code}"
                );
                assert!(list.ends_with(", ...) {"), "{target} {level}\n{code}");
            }
            for (name, callee, passed) in calls {
                let code = printed(&mut binary, name);
                let mut lines = code.lines().filter(|line| line.starts_with(' '));
                let line = lines.find(|line| line.contains(&format!("{callee}(")));
                assert!(
                    line.is_some_and(|line| line.contains(passed)),
                    "{target} {level}\n{code}"
                );
            }
            let code = printed(&mut binary, "four");
            let (arguments, noted) = printed_call(&code, "full").expect("a call");
            assert!(!noted && arguments.len() == 12, "{target} {level}\n{code}");
        }
    }
}

/// This convention has every further argument on the stack while registers are left. A function
/// nothing declares may take some, so a call passes what the code stores there for it.
#[test]
fn calls_of_undeclared_functions_pass_further_arguments_on_the_stack() {
    let source = "void one(long, ...), text(const char *, long, ...), plain(long, long);
void fill(void *), many(long, long, long, long, long, long, long, long, int, int, short, long);
extern void (*pointer)(long, ...);
void a(long x) { one(x, 2); }
void b(long x) { one(x, 2, x * 3); }
void c(long x) { one(x); }
void d(long x, const char *s) { text(\"%s %d\", x, s, 7); }
void e(long x) { long y = 3; fill(&y); one(x, y); }
void f(long x, int y) { many(x, 2, 3, 4, 5, 6, 7, 8, y, 10, 11, x); }
void g(long x) { pointer(x, 3, x); }
void h(long x) { long y[4] = { 1, 2, 3, x }; fill(y); plain(x, y[1]); }
";
    let calls = [
        ("a", "one", 2),
        ("b", "one", 3),
        ("c", "one", 1),
        ("d", "text", 4),
        ("e", "one", 2),
        ("e", "fill", 1),
        ("f", "many", 12),
        ("g", "pointer)", 3),
        ("h", "fill", 1),
        ("h", "plain", 2),
    ];
    for level in ["-O0", "-O2"] {
        let mut binary = functions("arm64-apple-macosx", "apple-further", &[level], source);
        for (name, callee, count) in calls {
            let code = printed(&mut binary, &format!("_{name}"));
            let (arguments, _) =
                printed_call(&code, callee).unwrap_or_else(|| panic!("{level}\n{code}"));
            assert_eq!(arguments.len(), count, "{level}\n{code}");
        }
    }
}

/// Compiled so that every function clears the registers it used, or all that a call may change,
/// a function still returns what it did: the cleared registers are no further results. One
/// whose second word is zero, which its callers read, keeps it.
#[test]
fn registers_cleared_before_a_return_are_no_results() {
    let source = "
#define F __attribute__((noinline))
typedef struct { long a, b; } pair; typedef struct { double a, b; } doubles;
typedef struct { long a; double b; } mixed;
extern long g; extern double d; long sink(long, long); void eat(double);
F void nothing(long a) { g = sink(a, 3) + 4; }
F long word(long a, long b) { return sink(a, b) * 3 + b; }
F long zero(long a) { g = sink(a, 7); return 0; }
F pair two(long a, long b) { pair p = { sink(a, b) + 1, a * b }; return p; }
__attribute__((weak)) pair half(long a) { pair p = { sink(a, 1) + 1, 0 }; return p; }
F double real(double a) { eat(a); return d * 2 + a; }
F doubles reals(double a) { eat(a); doubles r = { d * a, d + a }; return r; }
F mixed both(long a, double b) { mixed m = { sink(a, 2) + 5, d + b }; return m; }
long use(long a, long b, double x) {
    nothing(a); long r = word(a, b); zero(a); pair p = two(a, b), q = half(b);
    r += p.a * p.b + q.a - q.b; d = real(x); doubles s = reals(x); mixed m = both(a, x);
    d = m.b + s.a - s.b; return r + m.a; }
";
    for (target, both) in [
        ("x86_64-linux-gnu", "struct vlk_results_int64_double "),
        ("aarch64-linux-gnu", "struct vlk_results2 "),
        ("i386-linux-gnu", ""),
    ] {
        let words = both.is_empty();
        for level in ["-O0", "-O2"] {
            for cleared in ["skip", "used-gpr", "used", "all"] {
                let cleared = format!("-fzero-call-used-regs={cleared}");
                let options = [level, "-fno-optimize-sibling-calls", &cleared];
                let mut binary = functions(target, "cleared", &options, source);
                let mut head = |name: &str| {
                    let code = printed(&mut binary, name);
                    let start = format!(" {name}(");
                    let mut lines = code.lines();
                    let head = lines.find(|line| line.contains(&start) && line.ends_with('{'));
                    head.unwrap_or_else(|| panic!("{code}")).to_owned()
                };
                let of = format!("{target} {level} {cleared}");
                for name in ["nothing", "word", "zero"] {
                    let head = head(name);
                    let wide = head.starts_with("struct") || words && head.contains("int64_t ");
                    assert!(!wide, "{of}: {head}");
                }
                if words {
                    continue;
                }
                let expected = [
                    ("two", "struct vlk_results2 "),
                    ("half", "struct vlk_results2 "),
                    ("reals", "struct vlk_results_double_double "),
                    ("both", both),
                ];
                for (name, result) in expected {
                    let head = head(name);
                    assert!(head.starts_with(result), "{of}: {head}");
                }
                if cleared.ends_with("all") {
                    let head = head("real");
                    assert!(head.starts_with("double "), "{of}: {head}");
                }
            }
        }
    }
}

/// The first result register is cleared as well. A function whose zero there no caller reads
/// returns nothing, and one whose zero a caller reads returns it.
#[test]
fn a_cleared_register_no_caller_reads_is_no_result() {
    let source = "
#define F __attribute__((noinline, weak))
extern long g, h;
F void nothing(long a) { g = a + h; }
F long zero(long a) { g = a * h; return 0; }
long use(long a) { nothing(a); g = h * 3; return zero(a) + a; }
";
    for (target, levels) in [
        ("x86_64-linux-gnu", &["-O0", "-O2"][..]),
        // Optimized, a store comes after the zero, as it may after that of `return 0`.
        ("aarch64-linux-gnu", &["-O0"]),
    ] {
        for level in levels {
            for cleared in ["used-gpr", "used", "all"] {
                let cleared = format!("-fzero-call-used-regs={cleared}");
                let mut binary = functions(target, "cleared-first", &[level, &cleared], source);
                for head in ["void nothing(", "int32_t zero("] {
                    let name = head.split([' ', '(']).nth(1).unwrap();
                    let code = printed(&mut binary, name);
                    let own = code.lines().any(|line| line.starts_with(head));
                    assert!(own, "{target} {level} {cleared}: {code}");
                }
            }
        }
    }
}

/// The check of the stack guard leaves the guard, its copy or their difference in a register,
/// which is no result of a function that returns nothing.
#[test]
fn what_a_check_of_the_guard_compares_is_no_result() {
    let source = "
void fill(char *); void *out; int print(void *, const char *, __builtin_va_list); long g;
void note(const char *format, ...) {
    __builtin_va_list list; __builtin_va_start(list, format); print(out, format, list);
    __builtin_va_end(list); }
int level(int n, const char *format, ...) {
    if (n > 3) return 0;
    __builtin_va_list list; __builtin_va_start(list, format); int r = print(out, format, list);
    __builtin_va_end(list); return r; }
void clear(long a) { char b[64]; fill(b); g = a + b[3]; }
long word(long a) { char b[64]; fill(b); return a + b[3]; }
";
    for target in ["x86_64-linux-gnu", "i386-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            let options = [level, "-fstack-protector-all"];
            let mut binary = functions(target, "guarded", &options, source);
            for head in ["void note(", "int level(", "void clear(", "int word("] {
                let (kind, name) = head.trim_end_matches('(').split_once(' ').unwrap();
                let code = printed(&mut binary, name);
                let start = format!(" {name}(");
                let mut lines = code.lines();
                let own = lines.any(|line| line.starts_with(kind) && line.contains(&start));
                let checked = code.contains("stack_chk");
                assert!(own && !checked, "{target} {level} {name}: {code}");
            }
        }
    }
}

/// The same where the difference is taken in the register of the result, over a block that
/// only jumps to the failure, and beside a call the function ends in.
#[test]
fn the_difference_of_the_guard_from_its_copy_is_no_result() {
    let entry = "subq $24, %rsp; movq %fs:40, %rax; movq %rax, 8(%rsp); xorl %eax, %eax";
    let check = "movq 8(%rsp), %rax; subq %fs:40, %rax";
    let last = "movq g(%rip), %rax; movq %rax, h(%rip); ret";
    let fails = "call __stack_chk_fail";
    let bodies = [
        (
            "plain",
            format!("{entry}; call other; {check}; jne 1f; addq $24, %rsp; ret; 1: {fails}"),
        ),
        (
            "over",
            format!(
                "{entry}; call other; {check}; je 2f; jmp 1f; 3: ud2; 1: {fails}; 2: addq $24, %rsp; ret"
            ),
        ),
        (
            "ends",
            format!(
                "{entry}; testl %edi, %edi; je 2f; call other; {check}; jne 1f; addq $24, %rsp; ret; \
            2: {check}; jne 1f; addq $24, %rsp; jmp last; 1: {fails}"
            ),
        ),
        ("last", last.to_owned()),
        (
            "user",
            "subq $8, %rsp; movl $1, %edi; call ends; movl $1, %eax; addq $8, %rsp; ret".to_owned(),
        ),
    ];
    let source: String = bodies
        .iter()
        .map(|(name, body)| {
            format!(
                "__asm__(\".text; .globl {name}; .type {name}, @function; {name}: {body}; \
                 .size {name}, .-{name}\");\n"
            )
        })
        .collect();
    let mut binary = functions("x86_64-linux-gnu", "difference", &["-O2"], &source);
    for (name, _) in &bodies[..4] {
        let code = printed(&mut binary, name);
        let head = format!("void {name}(");
        let nothing = code.lines().any(|line| line.starts_with(&head));
        assert!(nothing && !code.contains("stack_chk"), "{code}");
    }
}

/// Where the first float register is among those a function clears, the integer it computed is
/// still its result, also where no caller tells.
#[test]
fn an_integer_result_beside_a_cleared_float_register_is_returned() {
    let source = "
#define F __attribute__((noinline, weak))
extern long g; extern double d; double make(long);
F long scratch(double a, long b) { d = a * 2 + d; g = b; return 0; }
F long kept(double a, long b) { d = make(b) + a; return 0; }
F double nil(double a, long b) { d = a; g = b * 3; return 0.0; }
long sum(long a, double x) { long r = scratch(x, a) + kept(x, a); kept(x, a); return r; }
long after(long a, double x) { long r = scratch(x, a); d = nil(x, a); return r + a; }
";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            for cleared in ["skip", "used-gpr", "used", "all"] {
                let cleared = format!("-fzero-call-used-regs={cleared}");
                let options = [level, "-fno-optimize-sibling-calls", &cleared];
                let mut binary = functions(target, "beside", &options, source);
                for head in [
                    "int32_t scratch(",
                    "int32_t kept(",
                    "double nil(",
                    "int64_t sum(",
                    "int64_t after(",
                ] {
                    let name = head.split([' ', '(']).nth(1).unwrap();
                    let code = printed(&mut binary, name);
                    let own = code.lines().any(|line| line.starts_with(head));
                    assert!(own, "{target} {level} {cleared}: {code}");
                }
            }
        }
    }
}

/// A function nothing declares may take a further argument, which is no use of what the call
/// before it left in that register: the function called there returns nothing more.
#[test]
fn a_possible_argument_of_an_undeclared_import_is_no_second_result() {
    let source = "
extern long g; long sink(long); void release(long, ...);
__attribute__((noinline)) void note(long a) { g = sink(a) + 1; }
long use(long a, long b) { note(a); release(b); return a + b; }
";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            let mut binary = functions(target, "further", &[level], source);
            let code = printed(&mut binary, "note");
            assert!(!code.contains("vlk_results"), "{target} {level}: {code}");
        }
    }
}

/// A function that fills what its first parameter points at and returns it reads like
/// one returning a structure in memory: a declared parameter keeps its name.
#[test]
fn a_declared_parameter_that_is_returned_keeps_its_name() {
    let source = "struct pair { int first, second; };
struct pair *fill(struct pair *into, int value) {
    into->first = value; into->second = value * 2; return into;
}
";
    let options = ["-std=c11", "-g"];
    let mut binary = functions("x86_64-linux-gnu", "returned_parameter", &options, source);
    let code = printed(&mut binary, "fill");
    assert!(
        code.contains("fill(struct pair *into, int value)"),
        "{code}"
    );
}

/// Whether a caller reads a result does not depend on the arguments of its next call
/// being known: a callee that does not read the register reads no result.
#[test]
fn a_function_called_before_another_returns_nothing_unless_it_is_read() {
    let source = "#define FUNCTION __attribute__((noinline))
int g;
FUNCTION void second(int unused, int *p) { *p = 1; }
FUNCTION void only(void) { g = 3; }
FUNCTION int three(void) { g = 5; return 3; }
FUNCTION int twice(int a) { g = 7; return a * 2; }
int use(int *q) { second(4, q); only(); only(); return twice(three()) + g; }
";
    for target in [
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
        "x86_64-linux-gnu",
    ] {
        let mut binary = functions(target, "unread_results", &["-std=c11"], source);
        for (name, void) in [("second", true), ("only", true), ("three", false)] {
            let code = printed(&mut binary, name);
            assert_eq!(
                code.contains(&format!("void {name}(")),
                void,
                "{target}\n{code}"
            );
        }
    }
}

/// A library function takes the parameters its header declares past the registers
/// from the stack, and integers beside floats from the registers of their kind.
#[test]
fn library_calls_pass_every_declared_argument() {
    for (target, source, expected) in [
        (
            "x86_64-pc-windows-msvc",
            "void *CreateFileW(const unsigned short *, unsigned, unsigned, void *, unsigned, unsigned, void *);\n\
             void *call(const unsigned short *name, void *file) { return CreateFileW(name, 1, 2, 0, 3, 128, file); }\n",
            ["CreateFileW(", ", 1, 2, 0, 3, 128, "],
        ),
        (
            "x86_64-unknown-linux-gnu",
            "int getnameinfo(const void *, unsigned, char *, unsigned, char *, unsigned, int);\n\
             int call(const void *address, char *host) { return getnameinfo(address, 16, host, 32, 0, 0, 5) + 1; }\n",
            ["getnameinfo(", ", 0, 0, 5)"],
        ),
        (
            "x86_64-unknown-linux-gnu",
            "double scalbn(double, int);\ndouble call(int n, double x) { return scalbn(x, n + 3) + 1; }\n",
            ["scalbn(", " + 3)"],
        ),
        (
            "aarch64-unknown-linux-gnu",
            "double scalbn(double, int);\ndouble call(int n, double x) { return scalbn(x, n + 3) + 1; }\n",
            ["scalbn(", " + 3)"],
        ),
    ] {
        for level in ["-O0", "-O2"] {
            let Some(mut binary) = common::compiler::object(
                "declared-library-arguments",
                &[
                    &format!("--target={target}"),
                    level,
                    "-fno-builtin",
                    "-fshort-wchar",
                ],
                source,
            ) else {
                return;
            };
            // A null pointer may be spelled either way.
            let code = printed(&mut binary, "call").replace(" 0x0,", " 0,");
            for text in expected {
                assert!(code.contains(text), "{target} {level}: {code}");
            }
        }
    }
}

/// A register returned as it came in is a word where the function tests only its low half
/// and no caller reads more of the result; the ABI says nothing of the upper half then.
#[test]
fn a_word_returned_as_it_came_in_is_a_word() {
    for (file, address) in [
        ("calls.aarch64.O2.stripped.elf", 0x2103dc),
        ("calls.aarch64.O2.stripped.elf", 0x2103ec),
        ("loops.aarch64.O2.stripped.elf", 0x21018c),
    ] {
        let mut binary = common::fixture(format!("metrics/{file}"));
        let code = binary.decompile(address, None).unwrap();
        let definition = format!("\nint32_t sub_{address:x}(uint32_t ");
        assert!(code.contains(&definition), "{file}:\n{code}");
    }
    let source = |tested: &str, read: &str| {
        format!(
            "__asm__(\".text\\n.type f,%function\\nf: cbz {tested}, 1f\\n mov w0, #7\\n1: ret\\n.size f,.-f\\n\
             .globl g\\n.type g,%function\\ng: stp x29, x30, [sp, #-32]!\\n str x19, [sp, #16]\\n mov x19, x1\\n bl f\\n \
             str {read}, [x19]\\n ldr x19, [sp, #16]\\n ldp x29, x30, [sp], #32\\n ret\\n.size g,.-g\\n\");"
        )
    };
    for (tested, read, word) in [("w0", "w0", true), ("w0", "x0", false), ("x0", "w0", false)] {
        let Some(mut binary) = common::compiler::object(
            "returned-as-it-came",
            &["-target", "aarch64-linux-gnu", "-O2"],
            &source(tested, read),
        ) else {
            return;
        };
        let address = binary.find("f").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert_eq!(
            code.contains("int32_t f("),
            word,
            "{tested} {read}:\n{code}"
        );
    }
}

/// Unoptimized code leaves the last float it worked with in the register that returns one.
#[test]
fn a_float_left_for_no_caller_is_no_result() {
    let source = "double kept;\n\
         void both(float a, float b) { if (a < b) kept = a; }\n\
         double add(double a) { return kept += a; }\n\
         int third(int n) { both(1.0f, 2.0f); return n; }\n\
         double twice(int n) { return add(n) * 2; }\n";
    for target in ["x86_64-linux-gnu", "powerpc64le-linux-gnu"] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O0"];
        let Some(mut binary) = common::compiler::object("float-left", &flags, source) else {
            continue;
        };
        for (name, result) in [("both", "void both("), ("add", "double add(")] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(result), "{target}: {code}");
        }
    }
}

/// A library function's arguments are passed in the order it declares them, whichever
/// registers hold them.
#[test]
fn a_library_call_passes_a_float_before_an_integer() {
    for (target, options) in TARGETS {
        let mut flags = vec!["-ffp-contract=off", "-fno-builtin"];
        flags.extend(options);
        crate::pairs32::printed_functions_run(
            "float-before-integer",
            target,
            &flags,
            "double ldexp(double, int);\n\
             double grow(int k, double x) { return ldexp(x * 3, k + 5) + 1; }\n",
            &["grow"],
            "grow(-3, 1.5) == 19.0 && grow(1, -0.5) == -95.0",
        );
    }
}

/// A compiler stores what a register happens to hold where the source leaves a value unset.
/// The calls tell such a register from one that passes an argument.
#[test]
fn a_register_every_caller_leaves_unset_is_no_parameter() {
    let body = "movq (%rsi), %rdx; movq %rdx, (%rdi); movb %r9b, 8(%rdi); \
                movups %xmm0, 16(%rdi); ret";
    let mut source = "void tzset(void);\n\
         void unset(long *, long *);\n\
         void set(long *, long *, long, long, long, long, double);\n\
         void calls(long *p, long *q, double x) {\n\
             tzset(); unset(p, q); tzset(); set(p, q, 1, 2, 3, 4, x);\n\
         }\n"
    .to_owned();
    for name in ["unset", "set"] {
        source += &format!(
            "__asm__(\".text; .globl {name}; .type {name},@function; {name}: {body}; \
             .size {name}, .-{name}\");\n"
        );
    }
    let flags = ["--target=x86_64-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("unset-registers", &flags, &source) else {
        return;
    };
    for (name, parameters) in [("unset", 2), ("set", 7)] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let start = code.find(&format!(" {name}(")).unwrap();
        let declared = code[start..].lines().next().unwrap();
        assert_eq!(declared.matches(',').count() + 1, parameters, "{code}");
    }
}

/// What a function adds to the address of its own table is an index in its callers too.
#[test]
fn an_index_into_a_table_is_no_pointer_in_the_caller() {
    let source = "const unsigned char table[64] = {1, 2, 3, 4, 5, 6, 7, 8};\n\
         int pick(long i) { return table[i]; }\n\
         int ask(long i) { return pick(i) + 1; }\n";
    for (target, options) in TARGETS {
        let target_flag = format!("--target={target}");
        let flags = [
            &[target_flag.as_str(), "-O2", "-fno-inline", "-fno-pic"],
            options,
        ]
        .concat();
        let Some(mut binary) = common::compiler::object("table-index", &flags, source) else {
            continue;
        };
        for name in ["pick", "ask"] {
            let code = common::printed(&mut binary, name);
            let line = code.lines().find(|line| line.ends_with(" {"));
            assert!(
                line.is_some_and(|line| !line.contains('*')),
                "{target}: {code}"
            );
        }
    }
}

/// Every path to a call sets its arguments. What a load took its address from is none after a
/// register that an earlier call left changed on one path; what is set for the call alone is.
#[test]
fn no_argument_follows_a_register_that_a_call_left_changed() {
    let source = r#"
#define CALLS(name, last)                                                      \
    __asm__(".text\n.globl " #name "\n.type " #name ",@function\n" #name ":\n" \
            "    pushq %rbx\n    pushq %r12\n    subq $8, %rsp\n"              \
            "    movq %rdi, %rbx\n    movq %rsi, %r12\n"                       \
            "    testl %edx, %edx\n    je 1f\n"                                \
            "    movl $1, %edi\n    movl $2, %esi\n    callq *%r12\n"          \
            "    jmp 2f\n"                                                     \
            "1:  movsbl (%rbx), %eax\n    cltd\n    movl $3, %ecx\n"           \
            "    idivl %ecx\n    movb %al, (%rbx)\n"                           \
            "2:  movq %rbx, %rcx\n    movsbl (" last "), %esi\n"               \
            "    movl $5, %edi\n    callq *%r12\n"                             \
            "    addq $8, %rsp\n    popq %r12\n    popq %rbx\n    retq\n"      \
            ".size " #name ", .-" #name "\n");
CALLS(addressed, "%rcx")
CALLS(passed, "%rbx")
"#;
    let mut binary = functions("x86_64-linux-gnu", "left-changed", &[], source);
    for (name, count, noted) in [("addressed", 2, false), ("passed", 4, false)] {
        let code = printed(&mut binary, name);
        let mut lines = code.lines();
        let line = lines.find(|line| line.contains("a1)(5, "));
        let (arguments, note) = printed_call(line.expect("the second call"), "a1)").unwrap();
        assert_eq!((arguments.len(), note), (count, noted), "{name}\n{code}");
    }
}

/// Calls that pass a parameter of their function on without setting it, to imports that
/// nothing declares, and what each target prints as their arguments.
const PASSED_ON: &str = "double three(double, int, double); int trio(int, double, int);
float little(float, int, float);
#define FUNCTION __attribute__((noinline))
FUNCTION double constant(double x, int k) { return three(x, k, 3.14159) + 1; }
FUNCTION double handed(double x, int k) { return three(x, k, 2.0) + 1; }
FUNCTION int padded(int a, double x) { return trio(a, x, 5) + 1; }
FUNCTION float single(float a, int b) { return little(a * 3, b, 2) + 1; }
double use(double x, int k) {
    return constant(x * 2, k + 1) + handed(x * 3, k + 2) + padded(k + 3, x * 4) + single(k * 5, k + 4);
}
";

fn arguments_of(
    target: &str,
    options: &[&str],
    source: &str,
    caller: &str,
    callee: &str,
) -> (Vec<String>, bool, String) {
    let mut binary = functions(target, "passed-on", options, source);
    let code = printed(&mut binary, caller);
    let (arguments, noted) =
        printed_call(&code, callee).unwrap_or_else(|| panic!("{target}: {code}"));
    (arguments, noted, code)
}

/// The first part of the address of a constant is no argument. A float takes the place of an
/// integer register in 64-bit PowerPC code, so an integer keeps its place among floats there.
#[test]
fn an_address_a_constant_is_loaded_from_is_no_argument() {
    for (target, options) in [
        ("powerpc-linux-gnu", &[][..]),
        ("powerpc64le-linux-gnu", &[]),
        ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
    ] {
        let (arguments, _, code) = arguments_of(target, options, PASSED_ON, "constant", "three");
        assert_eq!(arguments[2], "3.14159e0", "{target}: {code}");
        assert_eq!(arguments.len(), 3, "{target}: {code}");
    }
}

/// A register that a call may hand on is a parameter of the function, which its callers set.
#[test]
fn a_register_arm_code_hands_on_is_its_parameter() {
    let target = "armv7-linux-gnueabihf";
    let (arguments, _, code) = arguments_of(target, &[], PASSED_ON, "handed", "three");
    assert_eq!(arguments, ["a0", "a1", "2.0"], "{code}");
    assert!(
        code.contains("double handed(int32_t a0, double a1)"),
        "{code}"
    );
    let (arguments, _, code) = arguments_of(target, &[], PASSED_ON, "use", "handed");
    assert!(arguments[0].contains("+ 2"), "{code}");
    assert_eq!(arguments.len(), 2, "{code}");
}

/// A function that hands on the address of an argument on the stack may read any number of them
/// there. Its calls list what they store, and one that takes the address of a parameter gets no
/// `...`.
#[test]
fn arguments_a_function_reaches_by_their_address_are_passed() {
    let source = "#define FUNCTION __attribute__((noinline)) int
int take(int *); int list(__builtin_va_list);
FUNCTION last(int a, int b, int c, int d, int e, int f, int g, int h, int i) {
    return take(&i) + a + b + c + d + e + f + g + h;
}
FUNCTION further(int a, int b, int c, int d, int e, int f, int g, int h, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, h);
    int found = list(args) + a + b + c + d + e + f + g + h;
    __builtin_va_end(args);
    return found;
}
int one(int x) { return last(101, 102, 103, 104, 105, 106, 107, 108, x) + 1; }
int two(int x) { return further(101, 102, 103, 104, 105, 106, 107, 108, x, 110) + 1; }
int three(int x) { return further(101, 102, 103, 104, 105, 106, 107, 108, x, 110, 111) + 1; }
";
    for (target, options) in [
        ("armv7-linux-gnueabihf", &[][..]),
        ("mips-linux-gnu", &[]),
        ("mipsel-linux-gnu", &[]),
        ("powerpc-linux-gnu", &[]),
        ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"]),
        ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
    ] {
        let mut binary = functions(target, "reached", options, source);
        for (caller, callee, after) in [
            ("one", "last", &[][..]),
            ("two", "further", &["110"]),
            ("three", "further", &["110", "111"]),
        ] {
            let code = printed(&mut binary, caller);
            assert!(
                code.contains(callee) && !code.contains("unknown"),
                "{target}: {code}"
            );
            // A name called with more than it declares is cast.
            let (_, passed) = code.split_once("(101, ").expect("the call");
            let (passed, _) = passed.split_once(") + 1").expect("the end of the call");
            let passed: Vec<&str> = passed.split(", ").collect();
            assert_eq!(passed.len(), 8 + after.len(), "{target}: {code}");
            assert_eq!(passed[6], "108", "{target}: {code}");
            assert!(passed[7].contains("a0"), "{target}: {code}");
            assert_eq!(passed[8..], *after, "{target}: {code}");
        }
        let code = printed(&mut binary, "last");
        let declared = code.lines().find(|line| line.starts_with("int32_t last("));
        assert!(
            !declared.expect("its head").contains("..."),
            "{target}: {code}"
        );
    }
}

/// The words of 32 bits that `values`, constants and parameters of `code`, fill, the low one
/// first.
fn words(code: &str, values: &[String]) -> Vec<String> {
    let mut words = Vec::new();
    for value in values {
        let number = match value.strip_prefix("0x") {
            Some(digits) => u64::from_str_radix(digits, 16),
            None => value.parse(),
        };
        if let Ok(number) = number {
            words.push(format!("{:#x}", number & 0xffff_ffff));
            words.extend((number >> 32 != 0).then(|| format!("{:#x}", number >> 32)));
        } else if code.contains(&format!("uint64_t {value}")) {
            words.extend([value.clone(), format!("{value} >> 32")]);
        } else {
            let word = value.trim_start_matches("(uint32_t)");
            words.push(word.trim_matches(['(', ')']).to_owned());
        }
    }
    words
}

/// An argument on the stack comes after those in all the registers. One of them only aligns the
/// double after it, the last in `handed` and the second in `padded`, which a comment leaves
/// open: the code is the same where another word is passed in it.
#[test]
fn an_argument_on_the_stack_follows_every_register() {
    let target = "armv7-linux-gnueabi";
    let (arguments, noted, code) = arguments_of(target, &[], PASSED_ON, "handed", "three");
    assert!(noted, "{code}");
    // Compilers differ in what they leave in the register before the double.
    let passed = words(&code, &arguments);
    let (head, _) = code.split_once(") {").expect("the head of the function");
    let (_, parameters) = head.rsplit_once('(').expect("its parameters");
    let parameters: Vec<String> = parameters
        .split(", ")
        .filter_map(|parameter| parameter.rsplit(' ').next())
        .map(str::to_owned)
        .collect();
    assert_eq!(passed.len(), 6, "{code}");
    assert_eq!(passed[..3], words(&code, &parameters)[..3], "{code}");
    assert_eq!(passed[4..], ["0x0", "0x40000000"], "{code}");
    let (arguments, noted, code) = arguments_of(target, &[], PASSED_ON, "padded", "trio");
    assert!(noted, "{code}");
    assert_eq!(arguments.len(), 5, "{code}");
    assert_eq!(arguments[4], "5", "{code}");
}

/// Under o32 a single takes one word, which the integer after it shows.
#[test]
fn a_leading_single_of_o32_is_passed_as_one() {
    for target in ["mips-linux-gnu", "mipsel-linux-gnu"] {
        let (arguments, noted, code) = arguments_of(target, &[], PASSED_ON, "single", "little");
        assert!(!noted, "{target}: {code}");
        assert_eq!(
            arguments,
            ["a0 * 3.0f", "a1", "0x40000000"],
            "{target}: {code}"
        );
    }
}

/// Floats and integers that count apart leave open whether a call that sets only a float
/// passes the first integer register on as well.
#[test]
fn a_call_that_sets_a_float_may_hand_an_integer_on() {
    let source = "double three(double, int, double);
double alone(double x, int k) { return three(x, k, 2.0) + 1; }
";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "powerpc64le-linux-gnu",
    ] {
        let (_, noted, code) = arguments_of(target, &[], source, "alone", "three");
        assert!(noted, "{target}: {code}");
    }
}

/// Integers count from the first, so what comes before one that the code reads are parameters
/// too, which a call may hand on.
#[test]
fn a_parameter_before_one_that_is_read_is_handed_on() {
    let source = "int note(int);
__attribute__((noinline)) int ignores(int a, int unused, int b) { return note(a) + b; }
int caller(int x, int y) { return ignores(x, y * 3, 7) + 1; }
";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let (arguments, noted, code) = arguments_of(target, &[], source, "ignores", "note");
        assert!(noted, "{target}: {code}");
        assert_eq!(arguments[0], "a0", "{target}: {code}");
        let (arguments, _, code) = arguments_of(target, &[], source, "caller", "ignores");
        assert_eq!(arguments[0], "a0", "{target}: {code}");
        assert_eq!(arguments[2], "7", "{target}: {code}");
    }
}

/// Under `ELFv2` a float uses up the integer register of its position, but the float registers
/// are taken in order: what lies between two floats shows in the integer register read.
#[test]
fn an_integer_between_two_floats_keeps_its_position() {
    let source = "#define FUNCTION __attribute__((noinline))
double outside(double, int, double);
FUNCTION double three(double x, int k, double y) { return x * k + y; }
FUNCTION int mixed(int a, double x, int b) { return a - b * (int)x; }
__attribute__((weak)) double last(double x, int unread, int k) { return x + k; }
FUNCTION double handed(double x, int k) { return outside(x, k, 2.0); }
double call_three(double x) { return three(x, 7, 2.0) + 1; }
int call_mixed(int a, double x) { return mixed(a, x, 5) + 1; }
double call_last(double x) { return last(x, 8, 9) + 1; }
double call_handed(double x) { return handed(x, 9) + 1; }
";
    for target in ["powerpc64le-linux-gnu", "powerpc64-linux-musl"] {
        for (callee, expected) in [
            ("three", &["a0", "7", "2.0"][..]),
            ("mixed", &["a0", "a1", "5"]),
            ("last", &["a0", "8", "9"]),
        ] {
            let caller = format!("call_{callee}");
            let (arguments, noted, code) = arguments_of(target, &[], source, &caller, callee);
            assert!(!noted, "{target}: {code}");
            assert_eq!(arguments, expected, "{target}: {code}");
        }
        // Whether the import takes it is open, not that its caller has it.
        let (arguments, noted, code) = arguments_of(target, &[], source, "handed", "outside");
        assert!(noted, "{target}: {code}");
        assert!(arguments.contains(&"a1".to_owned()), "{target}: {code}");
        let (arguments, _, code) = arguments_of(target, &[], source, "call_handed", "handed");
        assert_eq!(arguments, ["a0", "9"], "{target}: {code}");
        let mut binary = functions(target, "between", &[], source);
        let code = printed(&mut binary, "three");
        assert!(code.contains("(double a0, "), "{target}: {code}");
        assert!(code.contains(", double a2)"), "{target}: {code}");
    }
}

/// The callee extends the word it returns by its sign, and a caller reads the whole register.
#[test]
fn a_word_result_read_whole_is_extended_by_its_sign() {
    for (target, flags) in [
        ("riscv64-linux-gnu", &["-march=rv64gc"][..]),
        ("powerpc64le-linux-gnu", &[]),
        ("mips64el-linux-gnuabi64", &["-mcpu=mips64r2"]),
    ] {
        crate::pairs32::printed_functions_run(
            "word-result",
            target,
            flags,
            "int less(int a) { return a - 7; }\n\
             long scaled(long a, int b) { return less(b) * a; }\n",
            &["less", "scaled"],
            "(int64_t)scaled(5, 3) == -20",
        );
    }
}

/// A word of the frame that passes a float to one call and the address of a local to another.
#[test]
fn a_local_passed_where_another_call_takes_a_float_is_named() {
    crate::pairs32::printed_functions_run(
        "address-as-float",
        "i386-linux-gnu",
        &["-O0"],
        "struct s { int a[8]; };\n\
         int whole(int a, float f) { return f > 1.5f ? a : 1; }\n\
         int filled(int a, struct s *q) { return a + q->a[3]; }\n\
         int both(int a, float f) { int r = 0;\n\
             for (int i = 0; i < 3; i++) { struct s o = {{0}}; o.a[3] = i;\n\
                 r += whole(a, f + i); r += filled(a, &o); }\n\
             return r; }\n",
        &["whole", "filled", "both"],
        "both(7, 0.25f) == 33",
    );
}

#[test]
fn a_local_function_takes_arguments_in_registers_outside_the_convention() {
    let text = "extern double sink; extern int g;
__attribute__((noinline)) static void keep(float a, double b, int n) { sink = a * b; g = n; }
void calls(float a, double b, int n) { keep(a + 1, b * 2, n + 3); keep(b, a, 7); }
__attribute__((noinline)) static int many(int a, int b, int c, int d, int e, int f) {
    return a * b - c * d + e % (f + 1);
}
int words(int a, int b) { return many(a, b, a + b, a - b, a ^ b, 5) + many(1, 2, 3, 4, 5, a); }
";
    for (target, options) in [
        ("i386-linux-gnu", &["-msse2", "-mfpmath=sse"][..]),
        ("mipsel-linux-gnu", &["-march=mips32r2", "-mno-abicalls"]),
        ("mips64el-linux-gnuabi64", &["-march=mips64r2"]),
    ] {
        let mut binary = functions(target, "outside-arguments", options, text);
        for (function, count) in [("keep", 3), ("many", 6)] {
            let code = printed(&mut binary, function);
            let header = code.lines().find(|line| line.ends_with('{')).unwrap();
            assert_eq!(header.matches(", ").count() + 1, count, "{target}: {code}");
        }
        let code = printed(&mut binary, "calls");
        for bits in ["}).bits,", "}).bits)"] {
            assert!(!code.contains(bits), "{target}: {code}");
        }
        let body = code.split("/* end vlk prelude */").last().unwrap();
        assert_eq!(body.matches("keep(").count(), 2, "{target}: {code}");
        let code = printed(&mut binary, "words");
        assert!(code.contains("many(1, 2, 3, 4, 5, "), "{target}: {code}");
    }
}

#[test]
fn an_argument_of_one_word_is_not_passed_as_two() {
    let text = "unsigned part(unsigned (*p)(unsigned, unsigned), unsigned a, unsigned b) {
    return p(1, (unsigned long long)a * b >> 9);
}
";
    for target in [
        "armv7a-linux-gnueabihf",
        "i386-linux-gnu",
        "mipsel-linux-gnu",
        "powerpc-linux-gnu",
    ] {
        let mut binary = functions(target, "word-argument", &["-fno-pic"], text);
        let code = printed(&mut binary, "part");
        assert!(code.contains("(1, (uint32_t)("), "{target}: {code}");
    }
}

/// A block of a size computed as the function runs is taken from the stack page by page, and
/// what lies there is written back as it is: the registers saved above it stay saved.
#[test]
fn registers_saved_above_a_probed_block_are_kept() {
    let source = r#"
        __asm__(".text; .globl probed; .type probed, @function; probed: pushq %rbp;"
                "movq %rsp, %rbp; pushq %r15; pushq %rbx; subq $24, %rsp; movq %rdi, %r15;"
                "leaq 23(%rdi), %rcx; andq $-16, %rcx; subq %rcx, %rsp;"
                "testq %rcx, %rcx; je 1f; orq $0, -8(%rsp,%rcx);"
                "1: leaq 15(%rsp), %rdi; andq $-16, %rdi; movq %r15, %rsi; call fill;"
                "leaq -16(%rbp), %rsp; popq %rbx; popq %r15; popq %rbp; ret;"
                ".size probed, .-probed");
        long probed(long);
        long holds(long a, long b) { probed(a); return a + 2 * b; }
    "#;
    let mut binary = functions("x86_64-linux-gnu", "probed-block", &[], source);
    let code = printed(&mut binary, "holds");
    assert!(code.contains("holds(int64_t a0, int64_t a1)"), "{code}");
    assert!(!code.contains("undefined"), "{code}");
}

/// Without it the definition would compile to a function that takes its arguments elsewhere
/// than its declaration, and its callers, say.
#[test]
fn a_definition_names_the_convention_of_its_declaration() {
    let source = "#define OTHER __attribute__((CONVENTION, noinline))\n\
                  struct three { int a, b, c; };\n\
                  void take(void *);\n\
                  int OTHER less(int a, int b) { return a - b; }\n\
                  struct three plain(int a) { struct three t = { a, a + 1, a + 2 }; return t; }\n\
                  int calls(int x) { return less(x, 3) + plain(x).c; }\n\
                  void gives(void) { take((void *)less); take((void *)plain); }\n";
    for (target, convention) in [
        ("x86_64-linux-gnu", "ms_abi"),
        ("x86_64-pc-windows-gnu", "sysv_abi"),
        ("i386-linux-gnu", "fastcall"),
        ("i386-linux-gnu", "stdcall"),
        ("i686-pc-windows-gnu", "fastcall"),
        ("i686-pc-windows-gnu", "stdcall"),
    ] {
        let target_flag = format!("--target={target}");
        let define = format!("-DCONVENTION={convention}");
        let flags = [target_flag.as_str(), "-O2", "-g", define.as_str()];
        let Some(mut binary) = common::compiler::object("named-definition", &flags, source) else {
            continue;
        };
        let attribute = format!("__attribute__(({convention})) ");
        for name in ["less", "calls", "gives", "plain"] {
            let address = binary.find(name).expect("a function").addr;
            let code = binary.decompile(address, None).expect("decompiled");
            let named = |function: &str| {
                let of_function = format!("{function}(");
                let mut lines = code.lines().filter(|line| !line.starts_with([' ', '/']));
                let declared = lines.find(|line| line.contains(&of_function));
                declared.map(|line| line.starts_with(&attribute))
            };
            let less = (name != "plain").then_some(true);
            assert_eq!(named("less"), less, "{target} {convention}\n{code}");
            assert_ne!(named("plain"), Some(true), "{target} {convention}\n{code}");
        }
    }
}

/// Nothing calls these functions. The report of a changed guard after the two loads reads
/// neither register.
#[test]
fn two_words_loaded_before_the_check_of_the_guard_are_both_returned() {
    let source = "struct pair { long first, second; };\n\
         void fill(struct pair *);\n\
         struct pair both(void) { struct pair made; fill(&made); return made; }\n\
         long one(void) { struct pair made; fill(&made); return made.first; }\n\
         void none(void) { struct pair made; fill(&made); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            let target_flag = format!("--target={target}");
            let flags = [target_flag.as_str(), level, "-fstack-protector-all"];
            let Some(mut binary) = common::compiler::object("guarded-pair", &flags, source) else {
                continue;
            };
            for (name, two) in [("both", true), ("one", false), ("none", false)] {
                let code = common::printed(&mut binary, name);
                assert_eq!(
                    code.contains(&format!("struct vlk_results2 {name}(void) {{")),
                    two,
                    "{target} {level}: {code}"
                );
            }
        }
    }
}

/// A word that was stored is left in the second register, and one that was tested in the first.
#[test]
fn a_function_that_returns_nothing_keeps_what_two_registers_are_left_with() {
    for (target, body) in [
        (
            "x86_64-linux-gnu",
            "movzbl 152(%rcx), %eax\\n movb $78, 8(%rsi)\\n movq %rax, (%rsi)\\n movq %rax, %rdx\\n \
             leaq watched(%rip), %rax\\n movl (%rax), %eax\\n testl %eax, %eax\\n jne 1f\\n ret\\n \
             1: movq %rcx, %rdi\\n jmp free",
        ),
        (
            "aarch64-linux-gnu",
            "ldrb w8, [x3, #152]\\n mov w9, #78\\n strb w9, [x1, #8]\\n str x8, [x1]\\n mov x1, x8\\n \
             adrp x0, watched\\n ldr w0, [x0, :lo12:watched]\\n cbnz w0, 1f\\n ret\\n 1: mov x0, x3\\n b free",
        ),
    ] {
        let source = format!(
            "int watched;\n\
             __asm__(\".text\\n .globl left\\n .type left,%function\\n left: {body}\\n .size left, .-left\");\n"
        );
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-fno-pic"];
        let Some(mut binary) = common::compiler::object("left-registers", &flags, &source) else {
            continue;
        };
        let code = common::printed(&mut binary, "left");
        assert!(code.contains("\nvoid left("), "{target}: {code}");
    }
}

/// Code for Apple's processors keeps a float across a call by copying its whole register.
#[test]
fn a_float_kept_in_another_register_is_a_float() {
    let source = "float ext(float);
float kept(float x, float y) { return ext(x) * y; }
float looped(float x, float y, int n) {
    float sum = 0;
    while (n--) sum += ext(sum) * y;
    return sum + x;
}
double wide(float x, double y) { return ext(x) * y; }
double returned(float x, double y) { ext(x); return y; }
";
    let flags = ["--target=arm64-apple-macos13", "-O2"];
    let Some(mut binary) = common::compiler::object("kept-float", &flags, source) else {
        return;
    };
    for (function, declared) in [
        ("_kept", "(double a0, float a1)"),
        ("_looped", "float a1, float a2)"),
        ("_wide", "(double a0, double a1)"),
        ("_returned", "(double a0, double a1)"),
    ] {
        let address = binary.find(function).expect("the function").addr;
        let code = binary.decompile(address, None).expect("pseudo-C");
        assert!(code.contains(declared), "{function}: {code}");
    }
}
