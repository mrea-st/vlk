use crate::common;

use common::printed;

/// Position-independent code calls an outside function through its
/// global offset table entry; a call to a function that reads a format
/// still passes what the format asks for, a pair of words for `%lld`.
/// The caller's own parameters follow the o32 rule: the `long long` it
/// passes on unchanged takes the even pair a2:a3 and the string the stack
/// word after it, at either level, and the format's conversions type them.
#[test]
fn calls_through_the_table_pass_what_the_format_asks_for() {
    let source = "int printf(const char *, ...);\n\
         int show(int a, long long b, const char *s) { return printf(\"%d %lld %s\\n\", a, b, s); }\n";
    for level in ["-O0", "-O2"] {
        let Some(mut binary) = common::compiler::object(
            "mips-table-formats",
            &["--target=mipsel-linux-gnu", level, "-fPIC"],
            source,
        ) else {
            return;
        };
        let code = printed(&mut binary, "show");
        for expected in [
            "show(int a0, long long a1, const char *a2)",
            r#"printf("%d %lld %s\n", a0, a1, a2)"#,
        ] {
            assert!(code.contains(expected), "{level}\n{code}");
        }
    }
}

/// A function that reads its further arguments itself takes them after any text; one
/// that hands their list to another takes what the text asks for as a format.
#[test]
fn calls_pass_further_arguments_after_a_text_that_is_no_format() {
    let source = "#include <stdarg.h>\n\
         int vprintf(const char *, va_list);\n\
         __attribute__((noinline)) int total(const char *name, ...) {\n\
           va_list list; int sum = name[0], value; va_start(list, name);\n\
           while ((value = va_arg(list, int))) sum += value;\n\
           va_end(list); return sum; }\n\
         __attribute__((noinline)) int report(const char *format, ...) {\n\
           va_list list; va_start(list, format); int count = vprintf(format, list);\n\
           va_end(list); return count + 1; }\n\
         int add(int x, int y) { return total(\"sum\", x, y, 0) + 1; }\n\
         int tell(int x, int y) { return report(\"done\") + x + y; }\n";
    for target in [
        "--target=mipsel-linux-gnu",
        "--target=mips64el-linux-gnuabi64",
    ] {
        for level in ["-O0", "-O2"] {
            let Some(mut binary) =
                common::compiler::object("mips-further", &[target, level, "-fPIC"], source)
            else {
                return;
            };
            let mut arguments = |caller: &str, callee: &str| {
                let code = printed(&mut binary, caller);
                let code = common::called_directly(&code, callee);
                let call = code
                    .lines()
                    // Past the declaration of the callee.
                    .filter(|line| line.starts_with(' '))
                    .find_map(|line| Some(line.split_once(&format!("{callee}("))?.1.to_owned()))
                    .unwrap_or_else(|| panic!("{target} {level}\n{code}"));
                (call.matches(", ").count(), code)
            };
            let (further, code) = arguments("add", "total");
            assert!(further >= 3, "{target} {level}\n{code}");
            let (further, code) = arguments("tell", "report");
            assert_eq!(further, 0, "{target} {level}\n{code}");
        }
    }
}

/// The PC-relative relocations of release 6 place a load's data, a compact
/// call within the object, and a compact call or jump to a symbol another
/// module defines.
#[test]
fn release_6_pc_relative_relocations_are_applied() {
    let source = "\t.text\n\t.globl f\n\t.type f, @function\nf:\n\tlwpc $2, value\n\
                  \tbeqzc $4, 1f\n\tbalc g\n\tbalc local\n1:\n\tjrc $31\n\
                  \t.type local, @function\nlocal:\n\tjrc $31\n\
                  \t.globl h\n\t.type h, @function\nh:\n\tbc g\n\
                  \t.globl k\n\t.type k, @function\nk:\n\
                  \tauipc $3, %pcrel_hi(value)\n\taddiu $3, $3, %pcrel_lo(value+4)\n\
                  \tlw $2, 0($3)\n\tjrc $31\n\
                  \t.data\nvalue:\n\t.word 42\n";
    for target in [
        "--target=mipsisa32r6el-linux-gnu",
        "--target=mipsisa32r6-linux-gnu",
        "--target=mipsisa64r6el-linux-gnuabi64",
        "--target=mipsisa64r6-linux-gnuabi64",
    ] {
        let Some(mut binary) =
            common::compiler::object("mips-r6-relocations", &[target, "-xassembler"], source)
        else {
            continue;
        };
        let functions = binary.functions();
        assert_eq!(functions.len(), 4, "{target}: {functions:?}");
        let f = printed(&mut binary, "f");
        assert!(
            f.contains("g()") && f.contains("local()") && !f.contains("vlk_jump_target"),
            "{target}: {f}"
        );
        let reference = f
            .split("/* ref: ")
            .nth(1)
            .and_then(|rest| rest.split_whitespace().next())
            .unwrap_or_else(|| panic!("{target}: {f}"));
        let k = printed(&mut binary, "k");
        assert!(k.contains(reference), "{target}: {reference} in {k}");
        let h = printed(&mut binary, "h");
        // What h was entered with may be an argument of g.
        assert!(
            h.contains("return /* unknown call arguments */ g();"),
            "{target}: {h}"
        );
    }
}

/// The global pointer each function saves and sets is the same in the cases of a switch, though
/// the way to them is known only once their table is found.
#[test]
fn the_cases_of_a_switch_call_through_the_table_after_functions_that_save_its_address() {
    let source = "extern long h; void f(int, int);\n\
         __attribute__((noinline)) void through(int a, int b) { f(a, b); f(b, a); }\n\
         void cases(long a, int b) {\n\
             through(b, 1); through(b, 2);\n\
             switch (a & 3) { case 0: break; case 1: through(h, 3); break;\n\
                 case 2: f(b, h); break; default: through(b + 1, h + 1); }\n\
             through(b, 7); }\n";
    let flags = ["--target=mips64el-linux-gnuabi64", "-O2"];
    let Some(mut binary) = common::compiler::object("mips-switch-table", &flags, source) else {
        return;
    };
    let code = printed(&mut binary, "cases");
    assert!(code.contains("return through("), "{code}");
    assert!(
        !code.contains("undefined") && !code.contains("(*)("),
        "{code}"
    );
}
