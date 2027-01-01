use crate::common;

use std::fmt::Write as _;
use vlk_arch::arch::RegisterIndex;

use vlk::service::Binary;

/// A function that sums a list: the type of its elements, of its sum and
/// result, the value it starts from, and the arguments it is called with.
struct List {
    element: &'static str,
    result: &'static str,
    initial: &'static str,
    arguments: &'static [&'static str],
}

const INTEGERS: List = List {
    element: "int",
    result: "int",
    initial: "0",
    arguments: &[
        "(char)-7, (short)12, -21, 33, -45, 57, -69, 81, -93, 105, -117, 129",
        "2147483647, 1, 2147483647, 1, -1, -1, 2147483647, 1, 1, 1, 1, 1",
    ],
};
const WIDE: List = List {
    element: "long long",
    result: "long long",
    initial: "0",
    arguments: &[
        "-0x123456789LL, 0x234567890LL, -3LL, 4LL, -5LL, 6LL, -7LL, 8LL, -9LL, 10LL, -11LL, 0x345678901LL",
    ],
};
const DOUBLES: List = List {
    element: "double",
    result: "double",
    initial: "0",
    arguments: &[
        "(float)1.25, -2.5, 3.75, -4.0, 5.25, -6.5, 7.75, -8.0, 9.25, -10.5, 11.75, -12.0",
    ],
};

impl List {
    fn source(&self) -> String {
        let Self {
            element,
            result,
            initial,
            ..
        } = self;
        format!(
            "{result} sum(int count, ...) {{
    __builtin_va_list args;
    __builtin_va_start(args, count);
    {element} total = {initial};
    for (int i = 0; i < count; ++i) total += __builtin_va_arg(args, {element});
    __builtin_va_end(args);
    return total;
}}
"
        )
    }

    /// The printed function is a variadic one that reads its list with
    /// `va_arg` and returns what the source does.
    fn recompiles(&self, target: &str, flags: &[&str]) {
        let source = self.source();
        let target_flag = format!("--target={target}");
        let mut all = vec![target_flag.as_str(), "-g"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("variadic-list", &all, &source) else {
            return;
        };
        let address = binary
            .find("sum")
            .or_else(|_| binary.find("_sum"))
            .expect("the compiled fixture must contain the requested function")
            .addr;
        let summary = binary
            .summary(address, None)
            .expect("variadic function summary");
        let signature = &common::json(&summary)["signature"];
        assert_eq!(signature["variadic"], true, "{target}: {signature}");
        assert_eq!(signature["parameterCount"], 1, "{target}: {signature}");
        let code = binary
            .decompile(address, None)
            .expect("the compiled fixture must support decompilation");
        let read = format!("va_arg(varargs, {})", self.element);
        for text in ["va_start(", &read, "va_end("] {
            assert!(code.contains(text), "{target}: {code}");
        }
        assert!(
            !code.contains("vlk_entry_stack_pointer"),
            "{target}: {code}"
        );
        let mut calls = String::new();
        for arguments in self.arguments {
            writeln!(
                calls,
                "if (sum(count, {arguments}) != expected(count, {arguments})) return 1;"
            )
            .expect("writing to a String");
        }
        common::compiler::run_c(
            "variadic-list",
            &format!(
                "#include <stdint.h>\n#include <stdbool.h>\n{code}\n#define sum expected\n{source}#undef sum\n\
                 int main(void) {{\nfor (int count = -1; count <= 12; ++count) {{\n{calls}}}\nreturn 0;\n}}\n"
            ),
        );
    }
}

#[test]
fn lists_recompile_across_target_abis() {
    for target in [
        "x86_64-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "arm64-apple-macos11",
    ] {
        for list in [&INTEGERS, &WIDE, &DOUBLES] {
            list.recompiles(target, &["-O0"]);
        }
    }
    INTEGERS.recompiles("aarch64-unknown-linux-gnu", &["-O2"]);
}

/// The list starts past the floats a function names, also where it names nothing else.
#[test]
fn lists_past_named_floats_recompile() {
    let source = "double scaled(float by, int count, double from, ...) {
    __builtin_va_list l; __builtin_va_start(l, from); double all = from;
    for (int i = 0; i < count; i++) all += by * __builtin_va_arg(l, double) + __builtin_va_arg(l, int);
    __builtin_va_end(l); return all; }
double summed(double first, ...) {
    __builtin_va_list l; __builtin_va_start(l, first); double all = first, next;
    while ((next = __builtin_va_arg(l, double)) != 0) all = all * 2 + next;
    __builtin_va_end(l); return all; }
";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            for debug in ["-g0", "-g"] {
                let target = format!("--target={target}");
                let flags = [target.as_str(), level, debug];
                let Some(mut binary) = common::compiler::object("named-floats", &flags, source)
                else {
                    return;
                };
                let mut code = String::new();
                for name in ["scaled", "summed"] {
                    code += &common::printed(&mut binary, name);
                }
                assert!(
                    code.matches("...) {").count() == 2 && code.matches("va_start(").count() == 2,
                    "{flags:?}\n{code}"
                );
                // The integer comes first where no debug information gives the order.
                let scaled = if debug == "-g" {
                    "2.5f, n, 1.5"
                } else {
                    "n, 2.5f, 1.5"
                };
                common::compiler::run_c(
                    "named-floats",
                    &format!(
                        "#include <stdint.h>\n#include <stdbool.h>\n#include <math.h>\n{code}
#define scaled expected_scaled\n#define summed expected_summed\n{source}#undef scaled\n#undef summed
#define LIST 1.0, 2, 3.0, 4, 5.0, 6, 7.0, 8, 9.0, 10, 11.0, 12, 13.0, 14, 15.0, 16, 17.0, 18
int main(void) {{
    for (int n = 0; n < 10; n++)
        if (scaled({scaled}, LIST) != expected_scaled(2.5f, n, 1.5, LIST)) return 1;
    return summed(1.0, 2.0, 0.0) != expected_summed(1.0, 2.0, 0.0)
        || summed(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 0.0)
            != expected_summed(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 0.0);
}}
"
                    ),
                );
            }
        }
    }
}

/// An argument the code uses as an address is read as the pointer it is declared as.
#[test]
fn a_pointer_argument_is_read_as_one() {
    let source = "int set(int count, ...) {
    __builtin_va_list l; __builtin_va_start(l, count);
    while (count--) { int *at = __builtin_va_arg(l, int *); at[0] = at[1] + count; }
    __builtin_va_end(l); return 0; }
";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabi",
    ] {
        let flags = [&format!("--target={target}"), "-O1", "-g0"];
        let Some(mut binary) = common::compiler::object("pointer-argument", &flags, source) else {
            return;
        };
        let code = common::printed(&mut binary, "set");
        assert!(
            code.contains("va_arg(varargs, struct S_set_s1 *)"),
            "{target}: {code}"
        );
        common::compiler::compiles("pointer-argument", &code);
    }
}

/// The count a list starts with tells the named arguments, though the code also reads an
/// argument in its register and the first one on the stack from its place.
#[test]
fn a_list_read_in_several_ways_leaves_no_parameter_past_the_named_ones() {
    let source = "extern int use(void *, void *, long); extern long hold[];
int many(void *a, int op, ...) {
    __builtin_va_list l; int r = 0; if (!a) return -1; __builtin_va_start(l, op);
    switch (op) {
    case 0: r = use(a, __builtin_va_arg(l, void *), 0); break;
    case 1: { void *p = __builtin_va_arg(l, void *); r = use(a, p, __builtin_va_arg(l, long)); break; }
    case 2: { int i = 0; while ((hold[i] = __builtin_va_arg(l, long))) i++; r = i; break; }
    case 3: *__builtin_va_arg(l, int *) = hold[3]; break;
    case 4: r = use(0, 0, 4); break;
    case 5: { __builtin_va_list m; __builtin_va_copy(m, l); r = use(a, m, 1); break; }
    default: r = -1; }
    __builtin_va_end(l); return r; }
";
    let flags = ["--target=x86_64-linux-gnu", "-O2", "-mno-sse", "-g0"];
    let Some(mut binary) = common::compiler::object("several-ways", &flags, source) else {
        return;
    };
    let code = common::printed(&mut binary, "many");
    assert!(
        code.contains("many(int64_t a0, int32_t a1, ...) {"),
        "{code}"
    );
}

/// Code that takes its few arguments right after `va_start` knows where each is, and sets the
/// list up only where it takes one.
#[test]
fn arguments_taken_right_away_recompile() {
    let source = "long long wrapped(long long path, int flags, ...) {
    int mode = 0;
    if (flags & 64) {
        __builtin_va_list l; __builtin_va_start(l, flags);
        mode = __builtin_va_arg(l, int); __builtin_va_end(l); }
    return path * 31 + flags * 7 + mode; }
long long added(int first, ...) {
    __builtin_va_list l; __builtin_va_start(l, first);
    long long all = __builtin_va_arg(l, long long) * 3 + __builtin_va_arg(l, int);
    __builtin_va_end(l); return all + first; }
double mixed(double by, ...) {
    __builtin_va_list l; __builtin_va_start(l, by);
    double one = __builtin_va_arg(l, double); long long two = __builtin_va_arg(l, long long);
    double three = __builtin_va_arg(l, double); int four = __builtin_va_arg(l, int);
    __builtin_va_end(l); return (one * by - three) * 5 + two * 3 + four; }
";
    let names = ["wrapped", "added", "mixed"];
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for level in ["-O1", "-O2"] {
            let flags = [&format!("--target={target}"), level, "-g0"];
            let Some(mut binary) = common::compiler::object("right-away", &flags, source) else {
                return;
            };
            let mut code = String::new();
            for name in names {
                code += &common::printed(&mut binary, name);
            }
            assert!(
                code.matches("...) {").count() == 3
                    && code.matches("va_arg(").count() == 7
                    && !code.contains("on entry"),
                "{flags:?}\n{code}"
            );
            let renamed = |by: &str| -> String {
                let define = |name| format!("#define {name} {by}{name}\n");
                names.map(define).concat()
            };
            let undefined = names.map(|name| format!("#undef {name}\n")).concat();
            common::compiler::run_c(
                "right-away",
                &format!(
                    "#include <stdint.h>\n#include <stdbool.h>\n#include <math.h>\n{}{code}\n{undefined}{}{source}
{undefined}int main(void) {{
    return shown_wrapped(5, 64, -9) != expected_wrapped(5, 64, -9)
        || shown_wrapped(5, 2, 77) != expected_wrapped(5, 2, 77)
        || shown_added(4, 1LL << 40, -6) != expected_added(4, 1LL << 40, -6)
        || shown_mixed(1.5, 2.5, 1LL << 33, 4.5, -7) != expected_mixed(1.5, 2.5, 1LL << 33, 4.5, -7);
}}
",
                    renamed("shown_"),
                    renamed("expected_"),
                ),
            );
        }
    }
}

/// A function that takes an argument of the type each character of its format
/// names reads its list in the cases of a switch.
#[test]
fn a_list_read_in_the_cases_of_a_switch_recompiles() {
    let source = "int format(const char *text, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, text);
    int total = 0;
    for (; *text; ++text) {
        switch (*text) {
        case 'c': total += 1; break;
        case 'd': total += __builtin_va_arg(args, int); break;
        case 'e': total -= 3; break;
        case 'f': total += (int)__builtin_va_arg(args, double); break;
        case 'g': total ^= 0x55; break;
        case 'h': total *= 3; break;
        case 'i': total -= __builtin_va_arg(args, int); break;
        default: total += 7; break;
        }
    }
    __builtin_va_end(args);
    return total;
}
";
    for target in [
        "x86_64-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "arm64-apple-macos11",
        "x86_64-pc-windows-msvc",
        "riscv64-unknown-linux-gnu",
    ] {
        for level in ["-O0", "-O2"] {
            for tables in [&[][..], &["-fno-jump-tables"]] {
                let target_flag = format!("--target={target}");
                let mut flags = vec![target_flag.as_str(), level, "-g"];
                flags.extend(tables);
                let Some(mut binary) = common::compiler::object("variadic-switch", &flags, source)
                else {
                    continue;
                };
                let address = binary
                    .find("format")
                    .or_else(|_| binary.find("_format"))
                    .expect("the function of the fixture")
                    .addr;
                let code = binary.decompile(address, None).expect("decompiled");
                for text in ["va_arg(varargs, int)", "va_arg(varargs, double)"] {
                    assert!(code.contains(text), "{flags:?}: {code}");
                }
                common::compiler::run_c(
                    "variadic-switch",
                    &format!(
                        "#include <stdint.h>\n#include <stdbool.h>\n{code}\n#define format expected\n{source}#undef format\n\
                         #define CHECK(...) if (format(__VA_ARGS__) != expected(__VA_ARGS__)) return 1;\n\
                         int main(void) {{\nCHECK(\"\") CHECK(\"cehg?\")\n\
                         CHECK(\"dfdfidchfd\", 5, 2.5, -7, 9.0, 11, 13, -4.5, 1 << 20)\n\
                         CHECK(\"ffffffffffdddddd\", 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 1, 2, 3, 4, 5, 6)\n\
                         return 0;\n}}\n"
                    ),
                );
            }
        }
    }
}

#[test]
fn powerpc_lists_recompile() {
    // An object leaves the 64-bit constant pool unrelocated; a zero computed
    // from the count needs none.
    let doubles = List {
        initial: "count - count",
        ..DOUBLES
    };
    for target in ["powerpc-unknown-linux-gnu", "powerpc64le-unknown-linux-gnu"] {
        INTEGERS.recompiles(target, &["-O0"]);
        doubles.recompiles(target, &["-O0"]);
    }
    WIDE.recompiles("powerpc64le-unknown-linux-gnu", &["-O0"]);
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
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("va_arg("), "{fixture}: {code}");
    }
}

#[test]
fn uncertain_integer_layouts_keep_the_original_accesses() {
    use vlk::ir::{BinOp, Expr, Stmt, StmtKind};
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
                for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let StmtKind::Brif {
                        rhs: Expr::Const(limit, _),
                        ..
                    } = &mut stmt.kind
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
                for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let StmtKind::Store {
                        value:
                            Expr::Bin {
                                op: BinOp::Add,
                                rhs,
                                ..
                            },
                        width: 8,
                        ..
                    } = &mut stmt.kind
                        && matches!(rhs.as_ref(), Expr::Const(8, _))
                    {
                        **rhs = Expr::number(16);
                        changed = true;
                    }
                }
                assert!(changed);
            }
            4 => {
                let mut changed = false;
                for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let StmtKind::Store {
                        value: Expr::Const(offset, _),
                        width: 4,
                        ..
                    } = &mut stmt.kind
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
                for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let StmtKind::Br { target, .. } = &mut stmt.kind {
                        *target = u64::MAX;
                        changed = true;
                        break;
                    }
                }
                assert!(changed);
            }
            6 => {
                let mut changed = false;
                for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    if let StmtKind::Brif {
                        lhs: Expr::Reg { width, .. },
                        rhs: Expr::Const(40, _),
                        ..
                    } = &mut stmt.kind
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
                let Some(Stmt {
                    kind: StmtKind::Ret { value, .. },
                    ..
                }) = ir
                    .code
                    .blocks
                    .last_mut()
                    .and_then(|block| block.stmts.last_mut())
                else {
                    panic!("return statement");
                };
                *value = Expr::reg(RegisterIndex::MAX, 64);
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
    let source = r#"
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
"#;
    for (name, target, optimization) in [
        ("sysv", "x86_64-unknown-linux-gnu", "-O0"),
        ("aapcs", "aarch64-unknown-linux-gnu", "-O0"),
        ("aapcs-o2", "aarch64-unknown-linux-gnu", "-O2"),
        ("apple", "arm64-apple-macos11", "-O0"),
    ] {
        let Some(mut binary) = common::compiler::object(
            "variadic-layouts",
            &[&format!("--target={target}"), optimization, "-g"],
            source,
        ) else {
            continue;
        };
        if optimization == "-O2" {
            let widened = binary
                .find("widened_values")
                .or_else(|_| binary.find("_widened_values"))
                .unwrap()
                .addr;
            let code = binary.decompile(widened, None).unwrap();
            assert!(
                code.contains("va_arg(varargs, unsigned int)"),
                "{name}: {code}"
            );
            widened_values_recompile(&code);
        }
        let address = binary
            .find("aligned_values")
            .or_else(|_| binary.find("_aligned_values"))
            .unwrap()
            .addr;
        let code = binary.decompile(address, None).unwrap();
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
fn widened_values_recompile(code: &str) {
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
    common::compiler::run_c("variadic-widened", &driver);
}

#[test]
fn apple_lists_start_after_all_named_parameters() {
    let Some(mut binary) = common::compiler::object(
        "apple-lists-start",
        &["--target=arm64-apple-macos11", "-O2", "-g"],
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
    ) else {
        return;
    };
    let address = binary.find("_skipped").unwrap().addr;
    let ir = binary.analysis(address, None).unwrap().ir.clone();
    let symbols = vlk::render::callee_names(binary.program());
    assert_eq!(symbols.variadic_functions.get(&address), Some(&2));
    // The debug information names the parameter the code never reads, so
    // a list may only start past it.
    assert_eq!(ir.declaration.params.len(), 2);
    let code = binary.decompile(address, None).unwrap();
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
fn optimized_integer_loops_require_exact_offset_and_stack_updates() {
    use vlk::ir::{BinOp, Cond, Expr, StmtKind};
    let mut binary =
        Binary::open(&common::fixtures_dir().join("metrics/calls.aarch64.O2.debug.elf")).unwrap();
    let address = binary.find("sum_varargs").unwrap().addr;
    let original = binary.analysis(address, None).unwrap().ir.clone();
    let symbols = vlk::render::callee_names(binary.program());
    assert!(vlk::render::render(&original, &[], &symbols, &[]).contains("va_arg("));
    let sp = vlk::arch::stack_pointer(original.isa);
    let field = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    // The list keeps the next stack argument in its first word and the offset of the next
    // register, negative until they are used up, 24 bytes later.
    let (stack_field, offset_field) = (field(-32), field(-8));
    let loaded = |field: &Expr| {
        original
            .code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Assign {
                    dest,
                    value: Expr::Load { addr, .. },
                } if **addr == *field => Some(dest.index),
                _ => None,
            })
            .expect("a field of the list is loaded")
    };
    let (stack, offset) = (loaded(&stack_field), loaded(&offset_field));
    let end = original
        .code
        .blocks
        .last()
        .expect("a returning block")
        .start;
    let reads = |value: &Expr, register: RegisterIndex| {
        let mut found = rustc_hash::FxHashSet::default();
        vlk::ir::visit::collect_reads(value, &mut found);
        found.contains(&register)
    };
    let copies = |value: &Expr, register: RegisterIndex| matches!(value, Expr::Reg { index, .. } if *index == register);
    let steps = |value: &Expr, register: RegisterIndex| {
        matches!(value, Expr::Bin { op: BinOp::Add, rhs, .. } if **rhs == Expr::number(8))
            && reads(value, register)
    };
    for change in [
        "offset width",
        "stack copy",
        "sign test",
        "exhausted offset",
        "offset step",
        "register limit",
        "stack step",
        "stack edge",
        "argument use",
    ] {
        let mut ir = original.clone();
        let mut changed = 0;
        for block in &mut ir.code.blocks {
            let stores_stack = block.stmts.iter().any(|stmt| {
                matches!(&stmt.kind, StmtKind::Store { addr, value: Expr::Reg { index, .. }, .. }
                    if *addr == stack_field && *index != sp)
            });
            for stmt in &mut block.stmts {
                let replaced = match (change, &mut stmt.kind) {
                    (
                        "offset width",
                        StmtKind::Assign {
                            value: Expr::Load { addr, width, .. },
                            ..
                        },
                    ) if **addr == offset_field => {
                        *width = 8;
                        true
                    }
                    ("stack copy", StmtKind::Assign { value, .. }) if copies(value, stack) => {
                        *value = Expr::number(0);
                        true
                    }
                    ("exhausted offset", StmtKind::Assign { value, .. })
                        if copies(value, offset) =>
                    {
                        *value = Expr::number(8);
                        true
                    }
                    ("offset step", StmtKind::Assign { value, .. }) if steps(value, offset) => {
                        *value = Expr::bin(BinOp::Add, value.clone(), Expr::number(8));
                        true
                    }
                    ("stack step", StmtKind::Assign { value, .. }) if steps(value, stack) => {
                        *value = Expr::bin(BinOp::Add, value.clone(), Expr::number(8));
                        true
                    }
                    ("sign test", StmtKind::Brif { lhs, rhs, .. })
                        if reads(lhs, offset) && *rhs == Expr::number(0) =>
                    {
                        *rhs = Expr::number(1);
                        true
                    }
                    ("register limit", StmtKind::Brif { lhs, rhs, .. })
                        if reads(lhs, offset) && *rhs == Expr::number(0xffff_fff8) =>
                    {
                        *rhs = Expr::number(0xffff_fff0);
                        true
                    }
                    ("stack edge", StmtKind::Br { target, .. }) if stores_stack => {
                        *target = end;
                        true
                    }
                    ("argument use", StmtKind::Assign { value, .. })
                        if reads(value, stack) && vlk::ir::visit::reads_memory(value) =>
                    {
                        *value = Expr::choice(
                            Cond::Eq,
                            Expr::number(0),
                            Expr::number(1),
                            value.clone(),
                            Expr::number(0),
                        );
                        true
                    }
                    _ => false,
                };
                changed += usize::from(replaced);
            }
        }
        assert_eq!(changed, 1, "{change}");
        let code = vlk::render::render(&ir, &[], &symbols, &[]);
        assert!(!code.contains("va_arg("), "{change}: {code}");
        assert!(!code.contains("va_start("), "{change}: {code}");
        assert!(code.contains("vlk_entry_stack_pointer"), "{change}: {code}");
    }
}

/// A 64-bit integer that a 32-bit machine passes in an aligned pair of
/// registers or words is left to the original accesses.
fn wide_pairs_keep_their_accesses(target: &str) {
    let Some(mut binary) = common::compiler::object(
        "wide-pairs-keep",
        &[&format!("--target={target}"), "-O0", "-g"],
        &WIDE.source(),
    ) else {
        return;
    };
    let address = binary
        .find("sum")
        .expect("the compiled fixture must contain the requested function")
        .addr;
    let code = binary
        .decompile(address, None)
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
        let code = binary.decompile(address, None).unwrap();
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
    use vlk::ir::{BinOp, Expr, Stmt, StmtKind};
    fn shifts(expr: &mut Expr, found: &mut bool) {
        match expr {
            Expr::Bin { op, lhs, rhs, .. } => {
                if *op == BinOp::Shl && **rhs == Expr::number(2) {
                    **rhs = Expr::number(3);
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
    let frame = |offset: i64| Expr::bin(BinOp::Add, Expr::reg(sp, 64), Expr::number(offset as u64));
    for mutation in 0..9 {
        let mut ir = original.clone();
        let mut changed = false;
        for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            match (mutation, stmt) {
                (
                    0,
                    Stmt {
                        kind:
                            StmtKind::Store {
                                value: Expr::Const(count @ 1, _),
                                width: 1,
                                ..
                            },
                        ..
                    },
                )
                | (
                    1,
                    Stmt {
                        kind:
                            StmtKind::Store {
                                value: Expr::Const(count @ 0, _),
                                width: 1,
                                ..
                            },
                        ..
                    },
                )
                | (
                    5,
                    Stmt {
                        kind:
                            StmtKind::Store {
                                value: Expr::Const(count @ 8, _),
                                width: 1,
                                ..
                            },
                        ..
                    },
                ) => {
                    *count = if *count == 8 { 7 } else { *count + 1 };
                    changed = true;
                }
                (
                    2,
                    Stmt {
                        kind:
                            StmtKind::Store {
                                value, width: 4, ..
                            },
                        ..
                    },
                ) if *value == frame(8) => {
                    *value = frame(12);
                    changed = true;
                }
                (
                    3,
                    Stmt {
                        kind: StmtKind::Brif { rhs, .. },
                        ..
                    },
                ) if *rhs == Expr::number(7) => {
                    *rhs = Expr::number(6);
                    changed = true;
                }
                (4, stmt) => {
                    for operand in stmt.operands_mut() {
                        shifts(operand, &mut changed);
                    }
                }
                (
                    6,
                    Stmt {
                        kind:
                            StmtKind::Store {
                                value:
                                    Expr::Bin {
                                        op: BinOp::Add,
                                        rhs,
                                        ..
                                    },
                                width: 4,
                                ..
                            },
                        ..
                    },
                ) if **rhs == Expr::number(4) => {
                    **rhs = Expr::number(8);
                    changed = true;
                }
                (
                    7,
                    Stmt {
                        kind:
                            StmtKind::Store {
                                value, width: 4, ..
                            },
                        ..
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

/// Targets whose list is a pointer to the arguments in memory.
const POINTER_TARGETS: [&str; 9] = [
    "x86_64-pc-windows-msvc",
    "mips64el-unknown-linux-gnuabi64",
    "mips64-unknown-linux-gnuabi64",
    "riscv64-unknown-linux-gnu",
    "riscv32-unknown-linux-gnu",
    "mipsel-unknown-linux-gnu",
    "mips-unknown-linux-gnu",
    "armv7-unknown-linux-gnueabihf",
    "thumbv7-unknown-linux-gnueabi",
];

/// Optimized, with each argument read on its own.
const SCALAR: [&str; 3] = ["-O2", "-fno-vectorize", "-fno-slp-vectorize"];

/// A list that is a pointer to the arguments in memory is passed to a function nothing
/// declares, though the list is kept in the frame too.
#[test]
fn a_pointer_list_given_to_an_unknown_function_is_passed() {
    let source = "typedef __builtin_va_list list;
long taken(int count, list args);
int logged(int level, const char *format, list args);
long gives(int count, ...) {
    list args;
    __builtin_va_start(args, count);
    long sum = taken(count, args);
    __builtin_va_end(args);
    return sum + 1;
}
int logs(int level, const char *format, ...) {
    if (level > 3) return 0;
    list args;
    __builtin_va_start(args, format);
    int written = logged(level, format, args);
    __builtin_va_end(args);
    return written;
}
";
    for level in ["-O0", "-O2"] {
        let flags = ["--target=x86_64-pc-windows-msvc", level, "-g"];
        let Some(mut binary) = common::compiler::object("pointer-list", &flags, source) else {
            return;
        };
        for (function, call, arguments) in [("gives", "taken(", 2), ("logs", "logged(", 3)] {
            let address = binary.find(function).expect("the compiled function").addr;
            let code = binary.decompile(address, None).expect("pseudo-C");
            assert!(code.contains("va_start(varargs"), "{level}: {code}");
            assert!(!code.contains("unknown call arguments"), "{level}: {code}");
            let call = code.rsplit_once(call).expect("the call").1;
            let (passed, _) = call.split_once(';').expect("the end of the call");
            assert_eq!(passed.split(", ").count(), arguments, "{level}: {code}");
            assert!(passed.contains("varargs"), "{level}: {code}");
        }
    }
    // Without a declaration the kept list may be an argument on the stack.
    let flags = ["--target=x86_64-pc-windows-msvc", "-O2"];
    let mut binary = common::compiler::object("pointer-list", &flags, source).expect("an object");
    let address = binary.find("gives").expect("the compiled function").addr;
    let code = binary.decompile(address, None).expect("pseudo-C");
    assert!(code.contains("unknown call arguments"), "{code}");
}

/// A loop that reads several arguments of a list at once goes through the list, a pointer
/// in the Windows conventions, and sums what the source does.
#[test]
fn vectorized_pointer_lists_recompile() {
    // The code runs with a list that is a pointer: that of the host, or of the Windows
    // convention on x86-64.
    let pointer_list = if cfg!(target_arch = "x86_64") {
        "#include <stdarg.h>
#undef va_start
#undef va_end
#define va_list __builtin_ms_va_list
#define va_start(list, last) __builtin_ms_va_start(list, last)
#define va_end(list) __builtin_ms_va_end(list)
#define sum __attribute__((ms_abi)) sum
"
    } else if cfg!(target_vendor = "apple") {
        ""
    } else {
        return;
    };
    let arguments: Vec<String> = (1..=40i64)
        .map(|at| format!("{}LL", if at % 2 == 0 { -at } else { at }))
        .collect();
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        for list in [&INTEGERS, &WIDE] {
            let source = list.source();
            let target_flag = format!("--target={target}");
            let flags = [target_flag.as_str(), "-O2", "-g"];
            let Some(mut binary) = common::compiler::object("vectorized-list", &flags, &source)
            else {
                continue;
            };
            let address = binary
                .find("sum")
                .expect("the function of the fixture")
                .addr;
            let code = binary.decompile(address, None).expect("decompiled");
            for text in ["va_start(", "va_end("] {
                assert!(code.contains(text), "{target}: {code}");
            }
            assert!(
                !code.contains("vlk_entry_stack_pointer"),
                "{target}: {code}"
            );
            let given: Vec<String> = arguments
                .iter()
                .map(|argument| format!("({}){argument}", list.element))
                .collect();
            let given = given.join(", ");
            common::compiler::run_c(
                "vectorized-list",
                &format!(
                    "#include <stdint.h>\n#include <stdbool.h>\n{pointer_list}{code}\n#undef sum\n\
                     #define sum expected\n{source}#undef sum\n\
                     int main(void) {{\nfor (int count = -1; count <= 40; ++count)\n\
                     if (sum(count, {given}) != expected(count, {given})) return 1;\nreturn 0;\n}}\n"
                ),
            );
        }
    }
}

/// A function declared to follow the convention of Windows has the list of Windows on every
/// system, under the names compilers have for it there.
#[test]
fn the_list_of_a_function_declared_ms_abi_recompiles() {
    let source = "#define OTHER __attribute__((ms_abi))
long long OTHER sum(int count, ...) {
    __builtin_ms_va_list list, again;
    __builtin_ms_va_start(list, count);
    __builtin_ms_va_copy(again, list);
    long long sum = 0;
    for (int at = 0; at < count; at++) sum = sum * 3 + __builtin_va_arg(list, long long);
    if (count > 0) sum ^= __builtin_va_arg(again, long long);
    __builtin_ms_va_end(again);
    __builtin_ms_va_end(list);
    return sum;
}
";
    for target in ["x86_64-unknown-linux-gnu", "x86_64-apple-macos11"] {
        let target_flag = format!("--target={target}");
        for level in ["-O0", "-O2"] {
            let mut flags = vec![target_flag.as_str(), "-g"];
            flags.extend([level, "-fno-vectorize", "-fno-unroll-loops"]);
            let Some(mut binary) = common::compiler::object("ms-list", &flags, source) else {
                continue;
            };
            let address = (binary.find("sum").or_else(|_| binary.find("_sum")))
                .expect("the compiled function")
                .addr;
            let code = binary.decompile(address, None).expect("pseudo-C");
            for text in ["__builtin_ms_va_start(", "__builtin_ms_va_end("] {
                assert!(code.contains(text), "{target}{level}: {code}");
            }
            common::compiler::run_c_with(
                "ms-list",
                vlk_base::x86_64_flags(),
                &format!(
                    "{code}\n#define sum expected\n{source}#undef sum\n\
                     int main(void) {{\nfor (int count = 0; count <= 6; ++count)\n\
                     if (sum(count, 1LL, -2LL, 3LL, 1LL << 40, 5LL, 6LL)\n\
                     != expected(count, 1LL, -2LL, 3LL, 1LL << 40, 5LL, 6LL)) return 1;\n\
                     return 0;\n}}\n"
                ),
            );
        }
    }
}

/// Functions that read their arguments more than once.
const SEVERAL: &str = "typedef __builtin_va_list va_list;
#define va_start __builtin_va_start
#define va_arg __builtin_va_arg
#define va_copy __builtin_va_copy
#define va_end __builtin_va_end
int copied(int count, ...) {
    va_list a, b;
    va_start(a, count);
    va_copy(b, a);
    int sum = 0, product = 1;
    for (int i = 0; i < count; i++) sum += va_arg(a, int);
    for (int i = 0; i < count; i++) product *= va_arg(b, int);
    va_end(b);
    va_end(a);
    return sum ^ product;
}
int copied_late(int count, ...) {
    va_list a, b;
    va_start(a, count);
    int sum = va_arg(a, int), product = 1;
    va_copy(b, a);
    for (int i = 1; i < count; i++) sum += va_arg(a, int);
    for (int i = 1; i < count; i++) product *= va_arg(b, int);
    va_end(b);
    va_end(a);
    return sum ^ product;
}
int in_branch(int count, ...) {
    va_list a, b;
    int sum = 0;
    va_start(a, count);
    if (count > 3) {
        va_copy(b, a);
        for (int i = 0; i < count; i++) sum ^= va_arg(b, int);
        va_end(b);
    }
    for (int i = 0; i < count; i++) sum += va_arg(a, int);
    va_end(a);
    return sum;
}
int twice(int count, ...) {
    va_list a;
    int sum = 0, product = 1;
    va_start(a, count);
    for (int i = 0; i < count; i++) sum += va_arg(a, int);
    va_end(a);
    va_start(a, count);
    for (int i = 0; i < count; i++) product *= va_arg(a, int);
    va_end(a);
    return sum ^ product;
}
int two_lists(int count, ...) {
    va_list a, b;
    int sum = 0;
    va_start(a, count);
    va_start(b, count);
    for (int i = 0; i < count; i++) sum += va_arg(a, int) * va_arg(b, int);
    va_end(a);
    va_end(b);
    return sum;
}
int peeked(int count, ...) {
    va_list a, b;
    int sum = 0;
    va_start(a, count);
    for (int i = 0; i < count; i++) {
        va_copy(b, a);
        sum ^= va_arg(b, int);
        va_end(b);
        sum += va_arg(a, int);
    }
    va_end(a);
    return sum;
}
";

/// Where a list is a structure that points to the saved registers, each of several is
/// recovered, however the compiler copies it, and the function runs as its source does.
#[test]
fn several_lists_recompile() {
    let functions = [
        ("copied", "va_arg(varargs_2, int)"),
        ("copied_late", "va_copy(varargs_2, varargs)"),
        ("in_branch", "va_arg(varargs_2, int)"),
        ("twice", "va_end(varargs);"),
        ("two_lists", "va_arg(varargs_2, int)"),
        ("peeked", "va_copy(varargs_2, varargs)"),
    ];
    for target in [
        "x86_64-unknown-linux-gnu",
        "x86_64-apple-macos11",
        "aarch64-unknown-linux-gnu",
        "powerpc-unknown-linux-gnu",
    ] {
        for level in ["-O0", "-O2"] {
            let flag = format!("--target={target}");
            let flags = [
                flag.as_str(),
                level,
                "-fno-vectorize",
                "-fno-unroll-loops",
                "-g",
            ];
            let Some(mut binary) = common::compiler::object("several-lists", &flags, SEVERAL)
            else {
                continue;
            };
            for (function, read) in functions {
                let address = binary
                    .find(function)
                    .or_else(|_| binary.find(&format!("_{function}")))
                    .expect("the compiled function")
                    .addr;
                let code = binary.decompile(address, None).expect("pseudo-C");
                let tag = format!("{target}{level}-{function}");
                assert!(code.contains(read), "{tag}: {code}");
                assert!(!code.contains("vlk_entry_stack_pointer"), "{tag}: {code}");
                let starts = code.matches("va_start(").count() + code.matches("va_copy(").count();
                assert!(starts >= 2, "{tag}: {code}");
                let source = SEVERAL.replace(&format!("int {function}("), "int expected(");
                common::compiler::run_c(
                    "several-lists",
                    &format!(
                        "#include <stdint.h>\n#include <stdbool.h>\n#include <stdarg.h>\n{code}\n\
                         #undef va_start\n#undef va_arg\n#undef va_copy\n#undef va_end\n\
                         #define va_list source_list\n{source}\n\
                         int main(void) {{\nfor (int count = 1; count <= 12; ++count)\n\
                         if ({function}(count, {ARGUMENTS}) != expected(count, {ARGUMENTS})) return 1;\n\
                         return 0;\n}}\n",
                        ARGUMENTS = INTEGERS.arguments[0],
                    ),
                );
            }
        }
    }
}

/// A variadic function that returns two registers returns both, whether it reads them from its
/// list or gets them from a call.
#[test]
fn variadic_functions_return_two_registers() {
    let source = "struct words { long long first, second; };
struct words words(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    struct words read = { __builtin_va_arg(args, long long), count };
    for (int i = 1; i < count; ++i) read.second += __builtin_va_arg(args, long long);
    __builtin_va_end(args);
    return read;
}
struct mixed { long long first; double second; };
struct mixed mixed(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    struct mixed read = { __builtin_va_arg(args, long long), 0.5 };
    for (int i = 1; i < count; ++i) read.second += __builtin_va_arg(args, long long);
    __builtin_va_end(args);
    return read;
}
struct words (*made)(int, long long);
struct words handed(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    struct words read = made(count, __builtin_va_arg(args, long long));
    __builtin_va_end(args);
    return read;
}
";
    for target in ["x86_64", "aarch64"] {
        let flag = format!("--target={target}-unknown-linux-gnu");
        for debug in ["-g0", "-g"] {
            let flags = [flag.as_str(), "-O2", "-fno-vectorize", debug];
            let Some(mut binary) = common::compiler::object("two-results", &flags, source) else {
                continue;
            };
            let mut code = |function| {
                let address = binary.find(function).expect("the compiled function").addr;
                binary.decompile(address, None).expect("pseudo-C")
            };
            let handed = code("handed");
            common::compiler::compiles("two-results-handed", &handed);
            let declared = debug == "-g";
            assert!(
                !declared || handed.contains("struct words handed(int count, ...) {"),
                "{target}{debug}: {handed}"
            );
            for name in ["words", "mixed"] {
                let code = code(name);
                assert!(code.contains("va_end("), "{target}{debug}: {code}");
                let heading = format!("struct {name} {name}(int count, ...) {{");
                assert_eq!(code.contains(&heading), declared, "{target}{debug}: {code}");
                common::compiler::run_c(
                    "two-results",
                    &format!(
                        "#include <stdint.h>\n#include <stdbool.h>\n#include <stdarg.h>\n{code}\n\
                         #define words expected_words\n#define mixed expected_mixed\n{source}\
                         #undef words\n#undef mixed\n\
                         int main(void) {{\nfor (int count = 1; count <= 4; ++count) {{\n\
                         __auto_type got = {name}(count, 7LL, -2LL, 0x123456789LL, 5LL);\n\
                         __auto_type wanted = expected_{name}(count, 7LL, -2LL, 0x123456789LL, 5LL);\n\
                         _Static_assert(sizeof got == sizeof wanted, \"both words\");\n\
                         if (__builtin_memcmp(&got, &wanted, sizeof got)) return 1;\n}}\nreturn 0;\n}}\n"
                    ),
                );
            }
        }
    }
}

/// Registers that a function saves for a list of its own hold nothing it could pass on in place.
#[test]
fn a_list_of_the_caller_adds_no_argument_to_a_call() {
    let source = "__attribute__((noinline)) int sum(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int total = 0;
    while (count--) total += __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return total;
}
int relay(int at, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, at);
    int one = at == 1 ? __builtin_va_arg(args, int) : 0;
    __builtin_va_end(args);
    return sum(1, one) + 1;
}
int given(int first, int second, int third) { return sum(first, second) + third; }
";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let target = format!("--target={target}");
        let flags = [target.as_str(), "-O2", "-fno-pic"];
        let Some(mut binary) = common::compiler::object("own-list", &flags, source) else {
            continue;
        };
        for (function, passed, open) in [("relay", 2, false), ("given", 3, true)] {
            let code = common::printed(&mut binary, function);
            let call = code.rsplit_once("sum(").expect("the call").1;
            let (arguments, _) = call.split_once(')').expect("the end of the call");
            assert_eq!(arguments.split(", ").count(), passed, "{target}: {code}");
            let noted = code.contains("/* unknown call arguments */");
            assert_eq!(noted, open, "{target}: {code}");
        }
    }
}

/// Two registers or two words of the stack pass one value of 64 bits, and the register left out
/// before them none. Where that may hold a value as well, the call says so.
#[test]
fn calls_of_a_variadic_function_pass_and_return_values_of_two_words() {
    let source = "void outside(void);
int state;
__attribute__((noinline)) void other(void) { outside(); state = 1; }
__attribute__((noinline)) long long sum(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    long long total = 0;
    while (count--) total += __builtin_va_arg(args, long long);
    __builtin_va_end(args);
    return total;
}
long long loaded(long long *from) { other(); return sum(1, *from); }
long long last(int *from, long long *wide) { other(); return sum(from[0], from[1], from[2], *wide); }
void kept(long long *to) { other(); *to = sum(1, to[1]) + 1; }
long long given(long long value) { return sum(1, value); }
long long behind(int count, long long value) { return sum(count, count, value); }
int outside_sum(int count, ...);
int handed(long long *from) { other(); return outside_sum(1, *from); }
int stored(int *from, long long *wide) {
    other();
    return outside_sum(from[0], from[1], from[2], *wide);
}
";
    for target in [
        "armv7-unknown-linux-gnueabihf",
        "mipsel-unknown-linux-gnu",
        "powerpc-unknown-linux-gnu",
        "riscv32-unknown-linux-gnu",
        "i686-unknown-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-g", "-fno-pic"];
        let Some(mut binary) = common::compiler::object("two-words", &flags, source) else {
            continue;
        };
        let stacked = target.starts_with("i686");
        for (function, arguments) in [
            ("loaded", 2),
            ("last", 4),
            ("kept", 2),
            ("given", 2),
            ("handed", 2),
            ("stored", 4),
        ] {
            let address = binary.find(function).expect("the compiled function").addr;
            let code = binary.decompile(address, None).expect("pseudo-C");
            assert!(
                !code.contains("also returned by the call"),
                "{target}: {code}"
            );
            let open = code.contains("/* unknown call arguments */");
            let outside = matches!(function, "handed" | "stored");
            // Only a variadic function aligns two words for RISC-V, and this one may not be. The
            // calls set different registers, which for PowerPC leaves open what each passes.
            let either =
                outside && (target.starts_with("riscv32") || target.starts_with("powerpc"));
            let expected = (function == "given" || either) && !stacked;
            assert_eq!(open, expected, "{target}: {code}");
            if open && !(outside && target.starts_with("powerpc")) || stacked {
                continue;
            }
            assert!(!code.contains("undefined"), "{target}: {code}");
            let call = code.rsplit_once("sum(").expect("the call").1;
            let (passed, _) = call.split_once(';').expect("the end of the call");
            assert_eq!(passed.split(", ").count(), arguments, "{target}: {code}");
        }
        let behind = binary.find("behind").expect("the compiled function").addr;
        let code = binary.decompile(behind, None).expect("pseudo-C");
        let call = code.rsplit_once("sum(").expect("the call").1;
        let open = code.contains("/* unknown call arguments */");
        assert!(open || call.contains("value"), "{target}: {code}");
    }
}

/// The two words of a value that the code computes are one argument, and a register left out
/// before them none. Two constants and two words from memory may be two arguments.
#[test]
fn the_words_of_a_computed_value_are_one_argument_of_a_variadic_function() {
    let source = "long long give(void);
#define FUNCTION __attribute__((noinline)) long long
FUNCTION sum(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    long long total = 0;
    while (count--) total += __builtin_va_arg(args, long long);
    __builtin_va_end(args);
    return total;
}
long long passes(long long value) { return sum(1, value); }
long long adds(long long value, int more) { return sum(1, value + more) + 1; }
long long extends(int more) { return sum(3, 1LL, 2LL, (long long)more) + 1; }
long long after(int kept, long long value) { return sum(kept, 7, value) + 1; }
long long constants(void) { return sum(2, 1LL, 0x500000003LL) + 1; }
long long copies(long long *from) { return sum(1, *from) + 1; }
";
    for target in [
        "armv7-unknown-linux-gnueabihf",
        "mipsel-unknown-linux-gnu",
        "mips-unknown-linux-gnu",
        "powerpc-unknown-linux-gnu",
        "riscv32-unknown-linux-gnu",
        "i686-unknown-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-g", "-fno-pic", "-mno-sse"];
        let flags = &flags[..if target.starts_with("i686") { 5 } else { 4 }];
        let Some(mut binary) = common::compiler::object("one-value", flags, source) else {
            continue;
        };
        let high_first = matches!(target.split('-').next(), Some("mips" | "powerpc"));
        let words = |low: &str, high: &str| match high_first {
            true => format!("{high}, {low}"),
            false => format!("{low}, {high}"),
        };
        // The code adds them in either order.
        let sum = match target.split('-').next() {
            Some("riscv32" | "i686") => "more + value",
            _ => "value + more",
        };
        for (function, last) in [
            ("passes", "1, value".to_owned()),
            ("adds", format!("1, (int64_t)((uint64_t){sum}")),
            ("extends", "(int64_t)more".to_owned()),
            ("after", "7, value".to_owned()),
            ("constants", words("3", "5")),
        ] {
            let code = common::printed(&mut binary, function);
            let call = code.rsplit_once("sum(").expect("the call").1;
            let (passed, _) = call.split_once(';').expect("the end of the call");
            let passed = passed.trim_end_matches(" + 1").trim_end_matches(')');
            // What the function was entered with and leaves in place may be passed or not, and
            // so may a low word that is read once more, for the carry.
            let unsure = function == "after" || function == "adds" && target.starts_with("mips-");
            let open = unsure && code.contains("/* unknown call arguments */");
            assert!(open || passed.ends_with(&last), "{target}: {code}");
        }
        let code = common::printed(&mut binary, "copies");
        let call = code.rsplit_once("sum(").expect("the call").1;
        assert!(call.matches(", ").count() >= 2, "{target}: {code}");
    }
}

/// One instruction may store the words of several arguments, which it does not show to be of 64
/// bits.
#[test]
fn constants_that_i386_code_stores_together_are_arguments_of_their_own() {
    let source = "int outside();
int printf(const char *, ...);
__attribute__((noinline)) int sum(int count, long long first, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, first);
    int total = first;
    while (count--) total += __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return total;
}
__attribute__((noinline)) int product(int a, int b, int c, int d) { return a * b + c * d; }
int unknown(void) { return outside(1, 2, 3, 4) + 1; }
int further(void) { return sum(1, 2, 3, 4) + 1; }
int named(void) { return product(1, 2, 3, 4) + 1; }
int formatted(void) { return printf(\"%d %d %d %d\", 1, 2, 3, 4) + 1; }
int wide(void) { return printf(\"%lld %d %d\", 1LL << 32 | 2, 3, 4) + 1; }
";
    for target in ["i686-unknown-linux-gnu", "i686-pc-windows-msvc"] {
        for debug in ["-g", "-g0"] {
            let flag = format!("--target={target}");
            let flags = [flag.as_str(), "-O2", "-msse2", "-fno-pic", debug];
            let Some(mut binary) = common::compiler::object("together", &flags, source) else {
                continue;
            };
            for (function, arguments) in [
                ("unknown", "(1, 2, 3, 4)"),
                // Without its declaration, no more is known of `first` than its words.
                (
                    "further",
                    if debug == "-g" {
                        "(1, 2, 3, 4)"
                    } else {
                        "(1, 2, 0, 3, 4)"
                    },
                ),
                ("named", "(1, 2, 3, 4)"),
                ("formatted", "%d\", 1, 2, 3, 4)"),
                ("wide", ", 3, 4)"),
            ] {
                let code = common::printed(&mut binary, function);
                assert!(code.contains(arguments), "{target}: {code}");
                assert!(!code.contains("local_"), "{target}: {code}");
            }
        }
    }
}

/// A parameter that the code only stores for a call, as a further argument past the registers,
/// is one also where the function returns a value of two words.
#[test]
fn parameters_handed_on_over_the_stack_alone_are_declared() {
    let source = "__attribute__((noinline)) long long sum(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    long long total = 0;
    while (count--) total += __builtin_va_arg(args, long long);
    __builtin_va_end(args);
    return total;
}
long long both(long long first, long long second) { return sum(2, first, second) + 1; }
long long first(long long first) { return sum(1, first) + 1; }
";
    for target in [
        "armv7-unknown-linux-gnueabihf",
        "mipsel-unknown-linux-gnu",
        "mips-unknown-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-g0", "-fno-pic"];
        let Some(mut binary) = common::compiler::object("over-the-stack", &flags, source) else {
            continue;
        };
        for (function, words) in [("both", 4), ("first", 2)] {
            let address = binary.find(function).expect("the compiled function").addr;
            let code = binary.decompile(address, None).expect("pseudo-C");
            let head = format!("{function}(");
            let parameters = code
                .lines()
                .filter(|line| line.ends_with('{'))
                .find_map(|line| line.split_once(&head))
                .expect("the definition")
                .1;
            let declared = parameters.split(", ").count();
            assert_eq!(declared, words, "{target}: {code}");
            let call = code.rsplit_once("sum)(").or(code.rsplit_once("sum("));
            let (passed, _) = (call.expect("the call").1)
                .split_once(';')
                .expect("the end of the call");
            for word in 0..words {
                assert!(passed.contains(&format!("a{word}")), "{target}: {code}");
            }
        }
    }
}

/// The named parameters may fill the registers, so that the function saves none, or leave one
/// out before a value of two. Each call still lists each of them once and what it passes past
/// them.
#[test]
fn further_arguments_follow_the_named_ones_of_a_declaration() {
    let body = |last: &str, named: &str| {
        format!(
            "{{
    __builtin_va_list args;
    __builtin_va_start(args, {last});
    int total = {named};
    while (a--) total += __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return total;
}}
"
        )
    };
    let source = format!(
        "struct three {{ int x, y, z; }};
#define FUNCTION __attribute__((noinline)) int
FUNCTION full(int a, int b, int c, int d, int e, int f, int g, int h, ...) {}
FUNCTION wide(int a, int b, int c, int d, int e, long long f, ...) {}
FUNCTION apart(int a, long long b, ...) {}
FUNCTION structure(int a, struct three b, int c, int d, int e, ...) {}
FUNCTION unread(int a, ...) {{ return a * 3; }}
FUNCTION past(int a, ...) {{ return a * 5; }}
int calls_full(int value, long long all) {{ return full(3, 12, 13, 14, 15, 16, 17, 18, value, 19, (int)all) + 1; }}
int calls_wide(int value, long long all) {{ return wide(3, 12, 13, 14, 15, 16, value, 19, (int)all) + 1; }}
int calls_apart(int value, long long all) {{ return apart(3, 12, value, 19, (int)all) + 1; }}
int calls_unread(long long all, int value) {{ return unread(12, value, 19, (int)all) + 1; }}
int calls_past(long long all, int value) {{ return past(9000000, value, 19, (int)all) + 1; }}
int calls_structure(int value, long long all) {{
    struct three b = {{21, 22, 23}};
    return structure(3, b, 13, 14, 15, value, 19, (int)all) + 1;
}}
",
        body("h", "b + c + d + e + f + g + h"),
        body("f", "b + c + d + e + f"),
        body("b", "b"),
        body("e", "b.x + b.y + b.z + c + d + e"),
    );
    for target in [
        "armv7-unknown-linux-gnueabihf",
        "mipsel-unknown-linux-gnu",
        "powerpc-unknown-linux-gnu",
        "riscv32-unknown-linux-gnu",
        "riscv64-unknown-linux-gnu",
        "x86_64-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "arm64-apple-macos",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-g", "-fno-pic"];
        let Some(mut binary) = common::compiler::object("named-first", &flags, &source) else {
            continue;
        };
        for (callee, last) in [
            ("full", &["18"][..]),
            // The constant may be stored as two words.
            ("wide", &["15, 16", "15, local_0"]),
            ("apart", &["12"]),
            ("structure", &["15"]),
            ("unread", &["12"]),
            // No text lies there that may be read as a format.
            ("past", &["9000000"]),
        ] {
            let code = common::printed(&mut binary, &format!("calls_{callee}"));
            let call = code.rsplit_once(&format!("{callee}(")).expect("the call").1;
            let (passed, _) = call.split_once(';').expect("the end of the call");
            let mut parts = passed.rsplitn(4, ", ");
            let mut further: Vec<&str> = parts.by_ref().take(3).collect();
            further.reverse();
            let named = parts.next().unwrap_or_else(|| panic!("{target}: {code}"));
            let ends = last.iter().any(|last| named.ends_with(last));
            assert!(ends, "{target}: {code}");
            assert!(further[0].contains("value"), "{target}: {code}");
            assert_eq!(further[1], "19", "{target}: {code}");
            // Without a cast it takes two words of 32 bits.
            let cast = target.contains("64") || further[2].starts_with("(uint32_t)");
            assert!(cast && further[2].contains("all"), "{target}: {code}");
        }
    }
}

/// A function that gives its list to one nothing declares passes no saved register with it.
/// It gives the address where it goes on with the list.
/// Sections of an object file start at address 0, where a text may lie at a small number that a
/// call passes for the last named parameter. It asks for no arguments.
#[test]
fn a_number_is_no_format_where_a_text_lies_at_it() {
    for (target, named) in [
        ("aarch64-unknown-linux-gnu", 8),
        ("x86_64-unknown-linux-gnu", 6),
    ] {
        let parameters: String = (1..named).map(|at| format!("int n{at}, ")).collect();
        let numbers: String = (1..named).map(|at| format!("{at}, ")).collect();
        let source = format!(
            "__asm__(\".text\\n.ascii \\\"texttexttext\\\\0\\\\0\\\\0\\\\0\\\"\");
int sink(__builtin_va_list);
int further({parameters}int last, ...) {{
    __builtin_va_list args;
    __builtin_va_start(args, last);
    int found = sink(args) + last;
    __builtin_va_end(args);
    return found;
}}
int calls(int x) {{ return further({numbers}8, x) + 1; }}
"
        );
        let flag = format!("--target={target}");
        let Some(mut binary) = common::compiler::object("number", &[&flag, "-O0"], &source) else {
            continue;
        };
        let address = binary.find("calls").expect("the compiled function").addr;
        let code = binary.decompile(address, None).expect("pseudo-C");
        let (_, passed) = code
            .split_once(&format!("further({numbers}8, "))
            .unwrap_or_else(|| panic!("{target}: {code}"));
        let (passed, _) = passed.split_once(" + 1").expect("the end of the call");
        assert!(passed.contains("a0"), "{target}: {code}");
    }
}

/// Nor does a text that the bytes of the code look like, at a number that a function passes
/// before a parameter of its own: it takes that parameter, and its callers pass it.
#[test]
fn a_parameter_is_handed_on_after_a_number_that_code_lies_at() {
    let source = "#include <stdarg.h>
extern volatile int sink;
__attribute__((noinline)) int note(int count, ...) {
    va_list args;
    va_start(args, count);
    int sum = 0;
    if (count) sum = va_arg(args, int);
    if (count > 1) sum += va_arg(args, int);
    va_end(args);
    return sink = sum;
}
__attribute__((noinline)) int own(int a, int b) { return note(7, b) + 1; }
int calls(int x) { return own(1, x) + own(2, 5); }
";
    for mode in ["-marm", "-mthumb"] {
        let options = [
            "--target=armv7-linux-gnueabihf",
            mode,
            "-O2",
            "-ffreestanding",
        ];
        let Some(mut binary) = common::compiler::object("handed-on", &options, source) else {
            continue;
        };
        let mut printed = |name: &str| {
            let address = binary.find(name).expect("the compiled function").addr;
            binary.decompile(address, None).expect("pseudo-C")
        };
        let own = printed("own");
        assert!(own.contains("(7, a1)"), "{mode}: {own}");
        let calls = printed("calls");
        assert!(
            calls.contains(", a0)") && calls.contains(", 5)"),
            "{mode}: {calls}"
        );
    }
}

/// A pointer that the code only loads through may still be in a register past those a format
/// asks for. A text that asks for nothing does not tell that it is not passed.
#[test]
fn a_format_tells_that_a_pointer_loaded_through_is_not_passed() {
    let source = r#"#include <stdarg.h>
int written(const char *, va_list);
int state;
__attribute__((noinline)) int told(int number, int code, const char *format, ...) {
    va_list list;
    va_start(list, format);
    int all = written(format, list) + number + code;
    va_end(list);
    return all;
}
__attribute__((noinline)) int opened(const char *name, ...) {
    va_list list;
    va_start(list, name);
    int all = written(name, list);
    va_end(list);
    return all;
}
__asm__(".section .rodata; asked: .asciz \"%s: %s\"; plain: .asciz \"name of it\"; .text\n"
".globl asks; .type asks, @function; asks: subq $8, %rsp; movq %rdi, %r9; movq (%r9), %rcx;"
"movq 8(%r9), %r8; leaq asked(%rip), %rdx; movl $-1, %esi; xorl %edi, %edi; xorl %eax, %eax;"
"call told; addq $8, %rsp; ret; .size asks, .-asks\n"
".globl names; .type names, @function; names: subq $8, %rsp; movq %rdi, %rsi; movl (%rsi), %ecx;"
"movl %ecx, state(%rip); leaq plain(%rip), %rdi; xorl %eax, %eax; call opened;"
"addq $8, %rsp; ret; .size names, .-names\n");
"#;
    let flags = [
        "--target=x86_64-linux-gnu",
        "-O2",
        "-fPIC",
        "-fvisibility=hidden",
    ];
    let Some(mut binary) = common::compiler::object("loaded-through", &flags, source) else {
        return;
    };
    for (function, passed) in [
        ("asks", r#""%s: %s", a0->f_0, a0->f_8)"#),
        ("names", r#""name of it", a0)"#),
    ] {
        let address = binary.find(function).expect("the function").addr;
        let code = binary.decompile(address, None).expect("pseudo-C");
        assert!(
            code.contains(passed) && !code.contains("/* unknown"),
            "{code}"
        );
    }
}

/// A register left out before a value of two words passes nothing, whatever the code wrote to it,
/// also where the value is on the stack.
#[test]
fn a_register_skipped_before_a_value_on_the_stack_passes_nothing() {
    let callee = "#include <stdarg.h>
__attribute__((noinline)) int told(const char *format, ...) {
    va_list list;
    va_start(list, format);
    int all = 0;
    for (int left = *format; left; left--) all += va_arg(list, int);
    va_end(list);
    return all;
}
int some(int x) { return told(\"%d\", x) + 1; }
";
    let arm = r#"__asm__(".section .rodata; asked: .asciz \"%d: %d: %lld\"; .text; .p2align 2; .arm\n"
".globl asks; .type asks, %function; asks: push {r4, lr}; sub sp, sp, #8; str r2, [sp];"
"str r3, [sp, #4]; add r3, r3, #1; mov r2, r1; mov r1, r0; ldr r0, =asked; bl told;"
"add sp, sp, #8; pop {r4, pc}; .ltorg; .size asks, .-asks\n");
"#;
    let riscv = r#"__asm__(".section .rodata; asked: .asciz \"%d: %d: %d: %d: %d: %d: %lld\"; .text\n"
".p2align 2; .globl asks; .type asks, @function; asks: addi sp, sp, -16; sw ra, 12(sp);"
"sw a2, 0(sp); sw a3, 4(sp); addi a7, a3, 1; mv a2, a1; mv a1, a0; li a3, 3; li a4, 4;"
"li a5, 5; li a6, 6; lui a0, %hi(asked); addi a0, a0, %lo(asked); call told; lw ra, 12(sp);"
"addi sp, sp, 16; ret; .size asks, .-asks\n");
"#;
    for (target, caller, named) in [
        ("armv7-linux-gnueabihf", arm, "a0, a1, "),
        ("riscv32-linux-gnu", riscv, "a0, a1, 3, 4, 5, 6, "),
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-ffreestanding"];
        let source = format!("{callee}{caller}");
        let Some(mut binary) = common::compiler::object("skipped-last", &flags, &source) else {
            continue;
        };
        let address = binary.find("asks").expect("the function").addr;
        let code = binary.decompile(address, None).expect("pseudo-C");
        let (_, after) = code.split_once("%lld\", ").expect("the format");
        let wide = after.strip_prefix(named).expect("the named words");
        let (wide, _) = wide.split_once(";").expect("the end of the call");
        assert!(
            wide.contains("a2") && wide.contains("a3 << 32"),
            "{target}: {code}"
        );
        assert!(
            !wide.contains(", ") && !code.contains("/* unknown"),
            "{target}: {code}"
        );
    }
}

/// Where every further argument goes on the stack, the registers hold the named ones, whether or
/// not the callee is declared.
#[test]
fn an_undeclared_function_gets_its_further_arguments_from_the_stack() {
    let source = "int ext(int, ...);
int one(int a, long b) { return ext(a, b) + 1; }
int two(int a, long b, long c) { return ext(a, b, c) + 2; }
int wide(int a, int b, double c) { return ext(a, 7L, c) + 3; }
int twice(int a) { return ext(a, 2) + ext(a, 3, 4); }
";
    for level in ["-O0", "-O2"] {
        let flags = ["--target=arm64-apple-macos13", level];
        let Some(mut binary) = common::compiler::object("further-on-stack", &flags, source) else {
            return;
        };
        for (function, calls) in [
            ("_one", &["ext(a0, a1)"][..]),
            ("_two", &["ext(a0, a1, a2)"]),
            ("_wide", &["ext(a0, 7, "]),
            ("_twice", &["ext(a0, 2)", "ext(a0, 3, 4)"]),
        ] {
            let address = binary.find(function).expect("the function").addr;
            let code = binary.decompile(address, None).expect("pseudo-C");
            let code = code.replace("(uint32_t)", "");
            for call in calls {
                assert!(code.contains(call), "{level}: {code}");
            }
            assert!(code.contains("ext(uint64_t, ...);"), "{level}: {code}");
            assert!(!code.contains("/* unknown"), "{level}: {code}");
        }
    }
}

#[test]
fn a_list_given_to_an_unknown_function_is_its_only_argument() {
    let source = "int sink(__builtin_va_list *args);
int gives(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int sum = sink(&args);
    __builtin_va_end(args);
    return sum + count;
}
int goes_on(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int sum = sink(&args);
    sum ^= __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return sum;
}
";
    for (target, word) in [
        ("x86_64-unknown-linux-gnu", 64),
        ("x86_64-apple-macos11", 64),
        ("aarch64-unknown-linux-gnu", 64),
        ("powerpc-unknown-linux-gnu", 32),
    ] {
        let flag = format!("--target={target}");
        for level in ["-O0", "-O2"] {
            let Some(mut binary) =
                common::compiler::object("given-list", &[&flag, level, "-g"], source)
            else {
                continue;
            };
            for function in ["gives", "goes_on"] {
                // The address of the list is read back from the frame after the call, which may
                // have written there.
                if (target, level, function) == ("powerpc-unknown-linux-gnu", "-O0", "goes_on") {
                    continue;
                }
                let address = binary
                    .find(function)
                    .or_else(|_| binary.find(&format!("_{function}")))
                    .expect("the compiled function")
                    .addr;
                let code = binary.decompile(address, None).expect("pseudo-C");
                let by_address = format!("sink((uint{word}_t)&varargs)");
                // An array passes its own address.
                let whole = format!("sink((uint{word}_t)varargs)");
                assert!(
                    code.contains(&by_address) || function == "gives" && code.contains(&whole),
                    "{target}{level}: {code}"
                );
                assert_eq!(
                    code.contains("va_arg(varargs, int)"),
                    function == "goes_on",
                    "{target}{level}: {code}"
                );
            }
        }
    }
}

#[test]
fn pointer_lists_recompile() {
    let doubles = List {
        initial: "count - count",
        ..DOUBLES
    };
    for target in POINTER_TARGETS {
        INTEGERS.recompiles(target, &["-O0"]);
        if target.starts_with("arm") || target.starts_with("thumb") {
            // A double returned on 32-bit Arm is not followed; one read and
            // converted is. Compilers differ in whether code for the
            // soft-float convention uses float instructions; this case reads
            // the doubles with them.
            let fpu: &[&str] = if target.ends_with("gnueabi") {
                &["-O0", "-mfloat-abi=softfp", "-mfpu=vfpv3-d16"]
            } else {
                &["-O0"]
            };
            List {
                result: "int",
                ..doubles
            }
            .recompiles(target, fpu);
        } else {
            // Optimized, the list is walked with a pointer the loop keeps,
            // which becomes a count of the arguments taken.
            INTEGERS.recompiles(target, &SCALAR);
            doubles.recompiles(target, &["-O0"]);
        }
        if target.contains("64") {
            // A 64-bit machine takes each double and long long from one slot,
            // also in an optimized loop.
            WIDE.recompiles(target, &["-O0"]);
            WIDE.recompiles(target, &SCALAR);
            doubles.recompiles(target, &["-O2"]);
        } else {
            wide_pairs_keep_their_accesses(target);
        }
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
        let code = binary.decompile(address, None).unwrap();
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
    use vlk::ir::{BinOp, Expr, Stmt, StmtKind};
    /// Moves `expr`, a constant distance from the frame when `frame` holds or
    /// from another register otherwise, from `from` to `to`.
    fn moved(expr: &mut Expr, sp: RegisterIndex, frame: bool, from: u64, to: u64) -> bool {
        let Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } = expr
        else {
            return false;
        };
        let based = matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp);
        if based != frame || **rhs != Expr::number(from) {
            return false;
        }
        **rhs = Expr::number(to);
        true
    }
    /// Reads every four bytes loaded from outside the frame one byte on.
    fn misread(expr: &mut Expr, sp: RegisterIndex) -> bool {
        match expr {
            Expr::Load { addr, width: 4, .. }
                if !matches!(addr.as_ref(), Expr::Bin { lhs, .. }
                    if matches!(lhs.as_ref(), Expr::Reg { index, .. } if *index == sp)) =>
            {
                **addr = Expr::bin(BinOp::Add, *addr.clone(), Expr::number(1));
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
            for stmt in ir.code.blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                changed |= match (mutation, stmt) {
                    (
                        0,
                        Stmt {
                            kind: StmtKind::Store { value, .. },
                            ..
                        },
                    ) => moved(value, sp, true, start, start.wrapping_add(word)),
                    (
                        1,
                        Stmt {
                            kind: StmtKind::Store { value, .. },
                            ..
                        },
                    ) => moved(value, sp, false, word, 2 * word),
                    (2, stmt) => stmt
                        .operands_mut()
                        .into_iter()
                        .fold(false, |found, operand| misread(operand, sp) | found),
                    (
                        3,
                        Stmt {
                            kind: StmtKind::Store { addr, .. },
                            ..
                        },
                    ) => moved(addr, sp, true, last, last.wrapping_add(word)),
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
                    ir.declaration.variadic = false;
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
    "elfv2-O2-keep_all",
];

#[test]
fn single_and_wide_reads_recompile() {
    let program = common::Program::default();
    for (name, target) in [
        ("powerpc", "powerpc-unknown-linux-gnu"),
        ("sysv", "x86_64-unknown-linux-gnu"),
        ("aapcs", "aarch64-unknown-linux-gnu"),
        ("apple", "arm64-apple-macos11"),
        ("riscv64", "riscv64-unknown-linux-gnu"),
        ("elfv2", "powerpc64le-unknown-linux-gnu"),
    ] {
        let functions: Vec<&str> = READS.iter().map(|case| case.1).collect();
        let source = functions.join("\n");
        for level in ["-O0", "-O2"] {
            let Some(mut binary) = common::compiler::object(
                "variadic-reads",
                &[&format!("--target={target}"), level, "-g", "-fno-inline"],
                &source,
            ) else {
                continue;
            };
            let mut codes = String::new();
            let mut sources = String::new();
            let mut checks = String::new();
            for &(function_name, function, call) in READS {
                let address = binary.find(function_name).unwrap().addr;
                let code = program.decompile(&mut binary, address, None).unwrap();
                let tag = format!("{name}{level}-{function_name}");
                if UNRECOVERED.contains(&tag.as_str()) {
                    assert!(!code.contains("va_arg("), "{tag}: {code}");
                    continue;
                }
                assert!(code.contains("va_arg("), "{tag}: {code}");
                assert!(!code.contains("vlk_entry_stack_pointer"), "{tag}: {code}");
                // Only a value that reads an argument is kept over `va_end`.
                for line in code
                    .lines()
                    .filter(|line| line.contains("variadic_result ="))
                {
                    assert!(line.contains("va_arg("), "{tag}: {code}");
                }
                // A pointer of a 32-bit target cannot hold one of the host's.
                if name == "powerpc" && function.contains("int *kept") {
                    continue;
                }
                codes.push_str(&code);
                writeln!(
                    sources,
                    "#define {function_name} expected_{function_name}\n{function}\n#undef {function_name}"
                )
                .unwrap();
                writeln!(
                    checks,
                    "if ({call} != ({})) {{ puts(\"{tag}\"); failed = 1; }}",
                    call.replacen(function_name, &format!("expected_{function_name}"), 1)
                )
                .unwrap();
            }
            let code = program.joined(&codes);
            common::compiler::run_c(
                "variadic-reads",
                &format!(
                    "#include <stdint.h>\n#include <stdbool.h>\n#include <stdio.h>\n{code}\n{sources}\n\
                     int main(void) {{\n int kept[8] = {{0}};\n int failed = 0;\n\
                     for (int count = 0; count <= 6; ++count) {{\n{checks}}}\n return failed;\n}}\n"
                ),
            );
        }
    }
}

#[test]
fn a_long_double_passed_to_a_format_function_is_built_from_its_words() {
    let text = "int printf(const char *, ...);\n\
                int constant(void) { return printf(\"%Lf %d\\n\", 1.5L, 7); }\n\
                int passed(int a, long double x, const char *s) { return printf(\"%d %Lf %s\\n\", a, x, s); }\n";
    // The words of 1.5 in the order memory holds them: binary128 on RISC-V
    // and MIPS, two doubles on PowerPC. For x86-64 some compilers push the x87
    // format from a constant the image holds, which prints as one, and some
    // store its words.
    for (target, words) in [
        ("riscv64-linux-gnu", Some("0, 0x3fff800000000000")),
        ("mips64-linux-gnuabi64", Some("0x3fff800000000000, 0")),
        ("powerpc64le-linux-gnu", Some("0x3ff8000000000000, 0")),
        ("x86_64-linux-gnu", None),
        ("i386-linux-gnu", None),
    ] {
        let Some(mut binary) = common::compiler::object(
            "long-double-passed",
            &[&format!("--target={target}"), "-O2"],
            text,
        ) else {
            continue;
        };
        let union = "(union { uint64_t words[2]; long double value; }){ { ";
        let mut call = |name: &str| {
            let address = binary.find(name).expect("the fixture's function").addr;
            let code = binary.decompile(address, None).expect("decompiled");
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
            let words = format!("{union}0xc000000000000000, 0x3fff }} }}.value, 7);");
            assert!(
                constant.ends_with(", 1.5L, 7);") || constant.ends_with(&words),
                "{target}: {constant}"
            );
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
fn a_format_tells_of_a_word_that_is_popped_into_the_result_register() {
    let text = "__asm__(\".text\\n.globl pops\\n.type pops, @function\\npops: push %rbx\\n\"\n\
                \"mov %rdi, %rbx\\n sub $8, %rsp\\n mov %rcx, %r9\\n mov %rdx, %r8\\n\"\n\
                \"mov %rsi, %rcx\\n push %rbx\\n lea text(%rip), %rdx\\n mov $1, %esi\\n\"\n\
                \"mov $3, %edi\\n xor %eax, %eax\\n call __syslog_chk@PLT\\n pop %rax\\n\"\n\
                \"pop %rdx\\n pop %rbx\\n ret\\n.size pops, . - pops\\n\"\n\
                \".section .rodata.str1.1,\\\"aMS\\\",@progbits,1\\n\"\n\
                \"text: .string \\\"%s %s %s %s\\\"\\n\");\n";
    let Some(mut binary) =
        common::compiler::object("popped-word", &["--target=x86_64-linux-gnu"], text)
    else {
        return;
    };
    let address = binary.find("pops").expect("the fixture's function").addr;
    let code = binary.decompile(address, None).expect("decompiled");
    assert!(
        code.contains(r#"__syslog_chk(3, 1, "%s %s %s %s", a1, a2, a3, a0);"#),
        "{code}"
    );
}

#[test]
fn a_word_dropped_after_a_call_is_its_argument_where_no_caller_reads_the_result() {
    let text = "__asm__(\".text\\n.globl drops\\n.type drops, @function\\ndrops: push %rbx\\n\"\n\
                \"mov %rdi, %rbx\\n sub $8, %rsp\\n mov %rcx, %r9\\n mov %rdx, %r8\\n\"\n\
                \"mov %rsi, %rcx\\n push %rbx\\n mov $2, %edx\\n mov $1, %esi\\n\"\n\
                \"mov $3, %edi\\n xor %eax, %eax\\n call unknown@PLT\\n pop %rax\\n\"\n\
                \"pop %rdx\\n pop %rbx\\n ret\\n.size drops, . - drops\\n\");\n";
    let Some(mut binary) =
        common::compiler::object("dropped-word", &["--target=x86_64-linux-gnu"], text)
    else {
        return;
    };
    let address = binary.find("drops").expect("the fixture's function").addr;
    let code = binary.decompile(address, None).expect("decompiled");
    assert!(code.contains("unknown(3, 1, 2, a1, a2, a3, a0);"), "{code}");
}

/// Where one way to a call pushes a register that the call before left, as code does to keep the
/// stack aligned, and another way a value, the value is an argument. Where every way does, there
/// is none.
#[test]
fn a_word_that_only_keeps_the_stack_aligned_on_one_way_to_a_call_is_its_argument() {
    let set = "mov $6, %r9d\n mov $5, %r8d\n mov $4, %ecx\n mov $3, %edx\n mov $2, %esi\n \
               mov $1, %edi\n xor %eax, %eax\n";
    for (name, pushed, arguments) in [("one-way", "%rbx", 7), ("every-way", "%rcx", 6)] {
        let assembly = format!(
            ".text\n.globl f\n.type f, @function\nf:\n push %rbx\n mov %rdi, %rbx\n \
             call other@PLT\n test %eax, %eax\n je 1f\n sub $8, %rsp\n push {pushed}\n jmp 2f\n\
             1: sub $8, %rsp\n push %rcx\n2: {set} call unknown@PLT\n add $16, %rsp\n pop %rbx\n \
             ret\n.size f, .-f\n.section .note.GNU-stack,\"\",@progbits\n"
        );
        let mut binary = common::compiler::assembled(name, "x86_64-linux-gnu", &assembly);
        let address = binary.find("f").expect("the fixture's function").addr;
        let code = binary.decompile(address, None).expect("decompiled");
        let (_, passed) = code.split_once("return unknown(").expect("the call");
        assert_eq!(passed.split(", ").count(), arguments, "{name}\n{code}");
    }
}

/// What `calls` print when `code` is compiled for this host.
fn printed_text(code: &str, calls: &str) -> String {
    common::compiler::run_c(
        "variadic-printed-text",
        &format!(
            "#include <stdint.h>\n#include <stdio.h>\n{code}\nint main(void) {{ {calls} return 0; }}\n"
        ),
    )
}

#[test]
fn doubles_passed_to_a_format_function_print_as_the_machine_code_prints_them() {
    let text = "int printf(const char *, ...);\n\
                int shown(int a, double x, const char *s) { return printf(\"%d %.3f %s\\n\", a, x, s); }\n\
                int many(double a, double b, double c, double d, double e, double f, double g, double h, double i, int k) \
                { return printf(\"%g %g %g %g %g %g %g %g %g %d\\n\", a, b, c, d, e, f, g, h, i, k); }\n";
    let expected = printed_text(
        text,
        "shown(7, 2.5, \"text\"); many(1, 2, 3, 4, 5, 6, 7, 8, 9.5, -3);",
    );
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "arm64-apple-macos11",
    ] {
        let Some(mut binary) = common::compiler::object(
            "doubles-passed-format",
            &[&format!("--target={target}"), "-O2"],
            text,
        ) else {
            continue;
        };
        let mut code = String::new();
        for name in ["shown", "many"] {
            let address = binary.find(name).expect("the fixture's function").addr;
            let decompiled = binary.decompile(address, None).expect("decompiled");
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
        assert_eq!(printed_text(&code, calls), expected, "{target}\n{code}");
    }
}

#[test]
fn an_x87_long_double_parameter_is_declared_and_passed_on_as_one() {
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
        let Some(mut binary) = common::compiler::object(
            "x87-long-double",
            &[&format!("--target={target}"), "-O2"],
            text,
        ) else {
            continue;
        };
        let mut code = String::new();
        for (name, declared) in ["passed", "last"].into_iter().zip(declared) {
            let address = binary.find(name).expect("the fixture's function").addr;
            let decompiled = binary.decompile(address, None).expect("decompiled");
            assert!(decompiled.contains(declared), "{target}\n{decompiled}");
            code.push_str(
                decompiled
                    .split("/* end vlk prelude */")
                    .last()
                    .expect("a body"),
            );
        }
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) && target.starts_with("x86_64") {
            let expected = printed_text(
                text,
                "passed(7, 2.25L, \"text\"); last(1, 2, 3, 4, 5, 6, -0.5L);",
            );
            let decompiled = printed_text(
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
        let functions: Vec<&str> = WRAPPERS.iter().map(|case| case.1).collect();
        let source = format!("{prelude}{}", functions.join("\n"));
        for level in ["-O0", "-O2"] {
            let Some(mut binary) = common::compiler::object(
                "variadic-wrappers",
                &[
                    &format!("--target={target}"),
                    level,
                    "-g",
                    "-fno-builtin",
                    "-fno-stack-protector",
                ],
                &source,
            ) else {
                continue;
            };
            for (function_name, function) in WRAPPERS {
                let tag = format!("{name}{level}-{function_name}");
                let address = binary.find(function_name).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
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
                common::compiler::run_c("variadic-wrappers", &driver);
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
        let functions: Vec<&str> = RECEIVERS.iter().map(|case| case.1).collect();
        let source = format!("{prelude}{}", functions.join("\n"));
        for (level, debug) in [("-O0", "-g"), ("-O0", "-g0"), ("-O2", "-g"), ("-O2", "-g0")] {
            let Some(mut binary) = common::compiler::object(
                "variadic-receivers",
                &[&format!("--target={target}"), level, debug, "-fno-builtin"],
                &source,
            ) else {
                continue;
            };
            for (function_name, _) in RECEIVERS {
                let tag = format!("{name}{level}{debug}-{function_name}");
                let address = binary.find(function_name).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
                assert!(code.contains("vsnprintf"), "{tag}: {code}");
                // The code of a 32-bit target keeps addresses in 32 bits,
                // which cannot hold the host's.
                if !target.contains("64") {
                    assert!(!code.contains(" va_list "), "{tag}: {code}");
                    continue;
                }
                common::compiler::compiles(&tag, &code);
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
        // Where a list is a structure, a caller that names one needs a
        // callee declared to take it.
        let structure = matches!(*name, "aapcs" | "arm" | "thumb");
        for (level, debug) in [("-O0", "-g"), ("-O0", "-g0"), ("-O2", "-g"), ("-O2", "-g0")] {
            let Some(mut binary) = common::compiler::object(
                "variadic-program",
                &[&format!("--target={target}"), level, debug],
                text,
            ) else {
                continue;
            };
            for function in ["hands_on", "hands_on_the_rest"] {
                let address = binary.find(function).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
                let tag = format!("{name}{level}{debug}-{function}");
                // Without debug information nothing says that a function whose
                // arguments are in slots that every function has takes more
                // than its named ones, or that the first word on the stack, read
                // for itself, is not a parameter past eight unread ones.
                let shows = match *name {
                    "sysv" | "sysv-macho" | "powerpc" | "i386" => true,
                    "apple" => (level, function) != ("-O2", "hands_on_the_rest"),
                    _ => false,
                };
                if debug == "-g" || shows {
                    assert_eq!(code.contains(")varargs)"), !structure, "{tag}: {code}");
                    assert!(
                        structure || !code.contains("vlk_entry_stack_pointer"),
                        "{tag}: {code}"
                    );
                }
                if !target.contains("64") {
                    continue;
                }
                common::compiler::compiles(&tag, &code);
            }
        }
    }
}

#[test]
fn integers_read_from_the_stack_of_i386_print_as_va_arg() {
    let target = "i386-unknown-linux-gnu";
    let text = "int sum(int count, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, count);
    int sum = 0;
    while (count--) sum += __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return sum;
}
";
    for level in ["-O0", "-O2"] {
        let Some(mut binary) = common::compiler::object(
            "variadic-i386",
            &[&format!("--target={target}"), level, "-g", "-fno-vectorize"],
            text,
        ) else {
            continue;
        };
        let address = binary.find("sum").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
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
        for level in ["-O0", "-O2"] {
            let Some(mut binary) = common::compiler::object(
                "variadic-imports",
                &[&format!("--target={target}"), level],
                text,
            ) else {
                continue;
            };
            for (function, callee, count) in [("nine", "logger(", 11), ("five", "plain(", 5)] {
                let address = binary.find(function).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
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

#[test]
fn a_variadic_function_of_i386_names_a_parameter_of_two_words() {
    let text = "double wide(long long n, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, n);
    double total = n * n;
    for (int i = 0; i < n; i++) total = total * 2 + __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return total;
}
double real(double x, int n, ...) {
    __builtin_va_list args;
    __builtin_va_start(args, n);
    for (int i = 0; i < n; i++) x = x * 2 + __builtin_va_arg(args, int);
    __builtin_va_end(args);
    return x;
}
double calls(long long n, double x, int k) { return wide(n, k, 5) + real(x, 2, k, 7); }
";
    let flags = ["--target=i386-unknown-linux-gnu", "-O0", "-msse2"];
    let Some(mut binary) = common::compiler::object("variadic-wide", &flags, text) else {
        return;
    };
    let mut printed = |name| {
        let address = binary.find(name).unwrap().addr;
        binary.decompile(address, None).unwrap()
    };
    let code = printed("wide");
    assert!(code.contains("wide(uint64_t a0, ...) {"), "{code}");
    let code = printed("real");
    assert!(
        code.contains("real(double a0, int32_t a1, ...) {"),
        "{code}"
    );
    let code = printed("calls");
    let count = |callee: &str| {
        let call = code.rsplit(callee).next().unwrap().split(';').next();
        call.unwrap().matches(", ").count() + 1
    };
    assert_eq!(count("wide("), 3, "{code}");
    assert_eq!(count("real("), 4, "{code}");
}

/// A variadic function is known as one however it saves the arguments it takes: only the one it
/// reads, on the stack alone where the named ones fill the registers, or below a frame made page
/// by page.
#[test]
fn a_variadic_function_is_known_by_the_registers_it_saves() {
    let vectors: String = (0..8)
        .map(|register| format!("movaps %xmm{register}, {}(%rsp)\n", 0x30 + 16 * register))
        .collect();
    let high: String = (0..8)
        .map(|register| format!("movaps %xmm{register}, {}(%rsp)\n", 0x8060 + 16 * register))
        .collect();
    let one = "taker:\nsubq $88, %rsp\nmovq %rdx, 48(%rsp)\nxorl %edx, %edx\n\
        testb $64, %sil\njne 1f\n2: call wanted\naddq $88, %rsp\nret\n\
        1: leaq 96(%rsp), %rax\nmovl $16, 8(%rsp)\nmovq %rax, 16(%rsp)\n\
        leaq 32(%rsp), %rax\nmovq %rax, 24(%rsp)\nmovl 48(%rsp), %edx\njmp 2b\n";
    let filled = format!(
        "taker:\nsubq $216, %rsp\ntestb %al, %al\nje 1f\n{vectors}\
        1: leaq 232(%rsp), %rax\nmovl $48, (%rsp)\nmovl $48, 4(%rsp)\nmovq %rax, 8(%rsp)\n\
        leaq (%rsp), %rax\nmovq %rax, 16(%rsp)\npushq %rax\npushq 232(%rsp)\ncall wanted\n\
        addq $232, %rsp\nret\n"
    );
    let probed = format!(
        "taker:\npushq %rbx\nleaq -32768(%rsp), %r11\n1: subq $4096, %rsp\norq $0, (%rsp)\n\
        cmpq %r11, %rsp\njne 1b\nsubq $224, %rsp\nmovq %rdx, 0x8040(%rsp)\nmovq %rsi, %rbx\n\
        movq %rcx, 0x8048(%rsp)\nmovq %r8, 0x8050(%rsp)\nmovq %r9, 0x8058(%rsp)\n\
        testb %al, %al\nje 1f\n{high}1: leaq 0x80f0(%rsp), %rax\nmovl $16, 8(%rsp)\n\
        movl $48, 12(%rsp)\nmovq %rax, 16(%rsp)\nleaq 0x8030(%rsp), %rax\nmovq %rax, 24(%rsp)\n\
        leaq 8(%rsp), %rdx\nmovq %rbx, %rsi\nleaq 32(%rsp), %rdi\ncall wanted\n\
        addq $0x80e0, %rsp\npopq %rbx\nret\n"
    );
    // The register past the named ones holds what the function was entered with, which it may
    // hand on.
    let caller = "caller:\npushq %rbx\nmovq %rdx, %rbx\nmovl $2, %esi\nmovl $5, %edi\n\
        xorl %eax, %eax\ncall taker\naddq %rbx, %rax\npopq %rbx\nret\n";
    let stacked = "caller:\nsubq $8, %rsp\nmovl $1, %edi\nmovl $2, %esi\nmovl $3, %edx\n\
        movl $4, %ecx\nmovl $5, %r8d\nmovl $6, %r9d\nxorl %eax, %eax\npushq $8\npushq $7\n\
        call taker\npopq %rcx\npopq %rsi\naddq $8, %rsp\nret\n";
    let open = "/* unknown call arguments */ taker(5, 2, a2)";
    for (name, taker, caller, call) in [
        ("one", one, caller, open),
        ("filled", &filled, stacked, "taker(1, 2, 3, 4, 5, 6, 7, 8)"),
        ("probed", &probed, caller, open),
    ] {
        let mut assembly = format!(
            ".text\n.globl taker\n.type taker,@function\n{taker}.size taker,.-taker\n\
             .globl caller\n.type caller,@function\n{caller}.size caller,.-caller\n"
        );
        assembly.push_str(".section .note.GNU-stack,\"\",@progbits\n");
        let mut binary =
            common::compiler::assembled("variadic-saves", "x86_64-linux-gnu", &assembly);
        let address = binary.find("caller").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(call), "{name}: {call}\n{code}");
    }
}

/// The registers of the further arguments are saved after the loop that makes a large frame.
#[test]
fn a_variadic_function_with_a_large_frame_is_known_as_one() {
    let source = "typedef __builtin_va_list va_list;
        int vsnprintf(char *, __SIZE_TYPE__, const char *, va_list);
        long long keep(char *);
        __attribute__((noinline)) long long report(const char *format, ...) {
            char text[40000]; va_list l;
            __builtin_va_start(l, format);
            vsnprintf(text, sizeof text, format, l);
            __builtin_va_end(l);
            return keep(text);
        }
        long long use(void) { return report(\"%d %d\", 5, 6); }";
    for target in ["x86_64-linux-gnu", "i386-linux-gnu", "aarch64-linux-gnu"] {
        for optimization in ["-O0", "-O2"] {
            let flags = [
                &format!("--target={target}"),
                optimization,
                "-fno-stack-protector",
                "-fstack-clash-protection",
            ];
            let Some(mut binary) = common::compiler::object("probed", &flags, source) else {
                return;
            };
            let address = binary.find("report").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let name = format!("{target} {optimization}");
            assert!(
                code.contains(" a0, ...)") || code.contains(" *a0, ...)"),
                "{name}\n{code}"
            );
            assert!(!code.contains("while"), "{name}\n{code}");
            let address = binary.find("use").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains("\"%d %d\", 5, 6)"), "{name}\n{code}");
        }
    }
}

/// The named argument is not saved, and the list is kept where it would have been.
#[test]
fn a_list_right_below_the_registers_saved_for_it_is_one() {
    let source = "__attribute__((noinline)) int told(const char *f, ...) {
            __builtin_va_list l; __builtin_va_start(l, f); int all = 0;
            for (; *f; f++) if (*f == 37) all += __builtin_va_arg(l, int);
            __builtin_va_end(l); return all; }";
    for mode in ["-marm", "-mthumb"] {
        let flags = ["--target=armv7-unknown-linux-gnueabihf", "-O2", mode];
        let Some(mut binary) = common::compiler::object("list-below", &flags, source) else {
            return;
        };
        let address = binary.find("told").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("told(const char *a0, ...)"), "{mode}\n{code}");
        assert!(code.contains("va_arg("), "{mode}\n{code}");
    }
}

/// A function that gives its list to one of the program saves its registers as one that takes a
/// structure does, which goes on where the caller put it on the stack.
#[test]
fn a_call_that_fills_the_registers_alone_tells_a_list_from_a_structure() {
    let source = "struct large { int words[20]; };
        int keep(const int *);
        __attribute__((noinline)) int all(int n, const char *f, __builtin_va_list l) {
            return keep(__builtin_va_arg(l, const int *)) + n + *f; }
        __attribute__((noinline)) int listed(int n, const char *f, ...) {
            __builtin_va_list l; __builtin_va_start(l, f);
            int result = all(n, f, l); __builtin_va_end(l); return result + 1; }
        __attribute__((noinline)) int whole(int n, int m, struct large s) {
            return keep(s.words) + n + m; }
        int use(int *p, struct large *s) { return listed(1, \"ab\", p, 7) + whole(3, 4, *s); }";
    for mode in ["-marm", "-mthumb"] {
        let flags = ["--target=armv7-unknown-linux-gnueabihf", "-O2", mode];
        let Some(mut binary) = common::compiler::object("list-or-structure", &flags, source) else {
            return;
        };
        for (name, variadic) in [("listed", true), ("whole", false)] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert_eq!(code.contains(", ...)"), variadic, "{mode}\n{code}");
            assert_eq!(code.contains("va_start("), variadic, "{mode}\n{code}");
        }
    }
}

/// Code that reads its arguments where they were saved, or in the registers they came in, sets
/// the list up all the same and never moves it.
#[test]
fn arguments_taken_without_moving_the_list_are_read_from_it() {
    let set_up = "subq $88, %rsp\nleaq 96(%rsp), %rax\nmovq %rsi, 40(%rsp)\n\
        movq %rax, 16(%rsp)\nleaq 32(%rsp), %rax\nmovl $8, 8(%rsp)\nmovq %rax, 24(%rsp)\n";
    let whole = format!("{set_up}call *handler(%rip)\naddq $88, %rsp\nret\n");
    let on_one_way = format!(
        "{set_up}movl $1, %eax\ncmpl $3, %edi\njle 0f\nmovq 24(%rsp), %rax\n\
         movl 8(%rax), %esi\ncall *handler(%rip)\naddl $1, %eax\n0: addq $88, %rsp\nret\n"
    );
    let before_the_setup_ends = "pushq %rbp\npushq %rbx\nsubq $88, %rsp\nmovq %rsi, 40(%rsp)\n\
        leaq 112(%rsp), %rax\nmovl 40(%rsp), %ebp\nmovq %rax, 16(%rsp)\n\
        leaq 32(%rsp), %rax\nmovl %ebp, %esi\nmovl $8, 8(%rsp)\nmovq %rax, 24(%rsp)\n\
        call *handler(%rip)\nmovl %ebp, %edi\nmovl %eax, %ebx\nmovl %eax, %esi\n\
        call *handler(%rip)\naddq $88, %rsp\naddl %ebx, %eax\npopq %rbx\npopq %rbp\nret\n";
    let counted = format!(
        "{set_up}xorl %esi, %esi\ncall *handler(%rip)\nmovl 8(%rsp), %ecx\ncmpl $47, %ecx\n\
         ja 1f\naddq 24(%rsp), %rcx\n0: addl (%rcx), %eax\naddq $88, %rsp\nret\n\
         1: movq 16(%rsp), %rcx\njmp 0b\n"
    );
    let set_up_on_one_way = "subq $88, %rsp\nmovq %rdx, 48(%rsp)\nxorl %edx, %edx\n\
        testb $64, %sil\njne 1f\n0: xorl %eax, %eax\ncall *handler(%rip)\naddq $88, %rsp\n\
        ret\n1: leaq 96(%rsp), %rax\nmovl $16, (%rsp)\nmovl 48(%rsp), %edx\n\
        movq %rax, 8(%rsp)\nleaq 32(%rsp), %rax\nmovq %rax, 16(%rsp)\njmp 0b\n";
    for (name, code, last, wanted) in [
        (
            "whole",
            whole.as_str(),
            "a0",
            "(a0, va_arg(varargs, long long))",
        ),
        (
            "one-way",
            &on_one_way,
            "a0",
            "(a0, va_arg(varargs, unsigned int))",
        ),
        (
            "early",
            before_the_setup_ends,
            "a0",
            " = va_arg(varargs, int);",
        ),
        ("counted", &counted, "a0", "va_arg(varargs, int)"),
        (
            "late",
            set_up_on_one_way,
            "a1",
            "va_arg(varargs, unsigned int)",
        ),
    ] {
        let assembly = format!(
            ".text\n.globl taker\n.type taker,@function\ntaker:\n{code}.size taker,.-taker\n\
             .section .note.GNU-stack,\"\",@progbits\n.bss\n.align 8\nhandler: .zero 8\n"
        );
        let mut binary = common::compiler::assembled(name, "x86_64-linux-gnu", &assembly);
        let address = binary.find("taker").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        for wanted in [
            &format!("{last}, ...)"),
            &format!("va_start(varargs, {last})"),
            wanted,
            "va_end(varargs)",
        ] {
            assert!(code.contains(wanted), "{name}: {wanted}\n{code}");
        }
        assert!(!code.contains("on entry"), "{name}\n{code}");
    }
}

/// A variadic function may be entered with every argument register set, so what it leaves in
/// them for a callee nothing is known of is listed or told, whatever its callers set.
#[test]
fn a_variadic_function_hands_on_what_it_was_entered_with() {
    let some = "subq $88, %rsp\nleaq 96(%rsp), %rax\nmovq %rsi, 40(%rsp)\nmovq %rax, 16(%rsp)\n\
        leaq 32(%rsp), %rax\nmovl $8, 8(%rsp)\nmovq %rax, 24(%rsp)\ncall *handler(%rip)\n\
        addq $88, %rsp\nret\n";
    let every = "subq $88, %rsp\nleaq 96(%rsp), %rax\nmovq %rsi, 40(%rsp)\nmovq %rdx, 48(%rsp)\n\
        movq %rcx, 56(%rsp)\nmovq %r8, 64(%rsp)\nmovq %r9, 72(%rsp)\nmovq %rax, 16(%rsp)\n\
        leaq 32(%rsp), %rax\nmovl $8, 8(%rsp)\nmovq %rax, 24(%rsp)\ncall *handler(%rip)\n\
        movl %eax, %edi\nleaq 8(%rsp), %rsi\ncall *other(%rip)\naddq $88, %rsp\nret\n";
    let caller = ".globl caller\n.type caller,@function\ncaller:\npushq %rbx\nmovq %rdx, %rbx\n\
        movl $2, %esi\nmovl $5, %edi\nxorl %eax, %eax\ncall taker\naddq %rbx, %rax\n\
        popq %rbx\nret\n.size caller,.-caller\n";
    let one_set = some.replace("call *", "movl $7, %edi\ncall *");
    for (name, code, wanted) in [
        ("some", some, ")(a0, va_arg(varargs, long long))"),
        ("every", every, ")(a0)"),
        ("one-set", &one_set, ")(7, va_arg(varargs, long long))"),
    ] {
        for (known, caller) in [("called", caller), ("alone", "")] {
            let assembly = format!(
                ".text\n.globl taker\n.type taker,@function\ntaker:\n{code}.size taker,.-taker\n\
                 {caller}.section .note.GNU-stack,\"\",@progbits\n.bss\n.align 8\n\
                 handler: .zero 8\nother: .zero 8\n"
            );
            let object = format!("{name}-{known}");
            let mut binary = common::compiler::assembled(&object, "x86_64-linux-gnu", &assembly);
            let address = binary.find("taker").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            for wanted in [
                "taker(int64_t a0, ...)",
                "/* unknown call arguments */",
                wanted,
            ] {
                assert!(code.contains(wanted), "{object}: {wanted}\n{code}");
            }
        }
    }
}
