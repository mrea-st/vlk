use crate::common;

use std::collections::BTreeSet;
use std::process::Command;

use vlk::service::Binary;

#[test]
fn mips32_imports_are_named_and_unnamed_code_is_found() {
    let path = common::fixtures_dir().join("mips32/imports.O2.stripped.so");
    let mut binary = Binary::open(&path).unwrap();
    let names: BTreeSet<String> = binary
        .functions()
        .into_iter()
        .filter_map(|function| function.name)
        .collect();
    for name in ["report", "forward", "chain", "copy"] {
        assert!(names.contains(name), "{name}: {names:?}");
    }
    // The two static functions carry no name; calls and the scan find them.
    let unnamed = binary
        .functions()
        .iter()
        .filter(|function| function.name.is_none())
        .count();
    assert_eq!(unnamed, 2);
    // No symbol gives gp here; the register information section does.
    let table = binary
        .image()
        .sections
        .iter()
        .find(|section| section.name == ".got")
        .unwrap()
        .vaddr;
    assert_eq!(binary.image().global_pointer, Some(table + 0x7ff0));
    // An import is called through its entry of the global offset table,
    // read by way of a saved copy of gp.
    let report = binary.find("report").unwrap().addr;
    let code = binary.decompile(report, None, None).unwrap();
    assert!(code.contains("puts("), "{code}");
    assert!(code.contains("strlen("), "{code}");
    let forward = binary.find("forward").unwrap().addr;
    let code = binary.decompile(forward, None, None).unwrap();
    assert!(code.contains("return puts("), "{code}");
    // A variable the image defines is reached through the table too.
    let chain = binary.find("chain").unwrap().addr;
    let code = binary.decompile(chain, None, None).unwrap();
    assert!(code.contains("sub_"), "{code}");
    let all: String = binary
        .functions()
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("sink"), "{all}");
}

/// An object file's code reaches what it names through a table no linker
/// has built yet: the loader builds it.
#[test]
fn mips32_object_files_are_relocated() {
    let mut binary = Binary::open(&common::fixtures_dir().join("mips32/calls.O2.o")).unwrap();
    for (caller, callee) in [
        ("is_odd", "is_even("),
        ("is_even", "is_odd("),
        ("call_sum9", "sum9("),
        ("apply_table", "twice("),
    ] {
        let address = binary.find(caller).unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains(callee), "{code}");
    }
    // What the object does not define is named by its symbol, and a global
    // of its own by its address.
    let mut binary = Binary::open(&common::fixtures_dir().join("mips32/memory.O2.o")).unwrap();
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("strlen(a0)"), "{code}");
    let address = binary.find("fill_bytes").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("memset(a0, "), "{code}");
    let linked =
        Binary::open(&common::fixtures_dir().join("mips32/memory.O2.nodebug.elf")).unwrap();
    assert_eq!(binary.functions().len(), linked.functions().len());
    for function in binary.functions() {
        let code = binary.decompile(function.addr, None, None).unwrap();
        assert!(
            !code.contains("unsupported") && !code.contains("vlk_jump_target"),
            "{code}"
        );
    }
}

#[test]
fn mips32_constant_search_reads_immediates() {
    let path = common::fixtures_dir().join("mips32/control.O2.elf");
    let binary = Binary::open(&path).unwrap();
    // `addiu $at, $zero, 10000`
    let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
    assert!(!found.is_empty());
}

/// Position-independent code calls an outside function through its
/// global offset table entry; a call to a function that reads a format
/// still passes what the format asks for, a pair of words for `%lld`.
/// The caller's own parameters follow the o32 rule: the `long long` it
/// passes on unchanged takes the even pair a2:a3 and the string the stack
/// word after it, at either level, and the format's conversions type them.
/// Skipped without the compiler.
#[test]
fn mips32_calls_through_the_table_pass_what_the_format_asks_for() {
    let scratch = common::root().join("target/mips32-table-formats");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("formats.c");
    std::fs::write(
        &source,
        "int printf(const char *, ...);\n\
         int show(int a, long long b, const char *s) { return printf(\"%d %lld %s\\n\", a, b, s); }\n",
    )
    .unwrap();
    for level in ["-O0", "-O2"] {
        let object = scratch.join(format!("formats{level}.o"));
        let compiled = Command::new("clang")
            .args(["--target=mipsel-linux-gnu", level, "-fPIC", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output();
        if !compiled.is_ok_and(|output| output.status.success()) {
            vlk_base::skip_test("the table format check: no compiler for the target on PATH");
            return;
        }
        let mut binary = Binary::open(&object).unwrap();
        let address = binary.find("show").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        let line = |text: &str| {
            code.lines()
                .find(|line| line.contains(text))
                .unwrap_or_else(|| panic!("{level}\n{code}"))
        };
        let signature = line("show(");
        assert!(
            signature.contains("show(int a0, long long a1, const char *a2)"),
            "{level}\n{code}"
        );
        let call = line("printf(");
        assert!(
            call.contains(r#"printf("%d %lld %s\n", a0, a1, a2)"#),
            "{level}\n{code}"
        );
    }
}

/// A function that reads its further arguments itself takes them after any text; one
/// that hands their list to another takes what the text asks for as a format.
#[test]
fn mips_calls_pass_further_arguments_after_a_text_that_is_no_format() {
    let scratch = common::root().join("target/mips-further");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("further.c");
    std::fs::write(
        &source,
        "#include <stdarg.h>\n\
         int vprintf(const char *, va_list);\n\
         __attribute__((noinline)) int total(const char *name, ...) {\n\
           va_list list; int sum = name[0], value; va_start(list, name);\n\
           while ((value = va_arg(list, int))) sum += value;\n\
           va_end(list); return sum; }\n\
         __attribute__((noinline)) int report(const char *format, ...) {\n\
           va_list list; va_start(list, format); int count = vprintf(format, list);\n\
           va_end(list); return count + 1; }\n\
         int add(int x, int y) { return total(\"sum\", x, y, 0) + 1; }\n\
         int tell(int x, int y) { return report(\"done\") + x + y; }\n",
    )
    .unwrap();
    for target in ["mipsel-linux-gnu", "mips64el-linux-gnuabi64"] {
        for level in ["-O0", "-O2"] {
            let object = scratch.join(format!("{target}{level}.o"));
            let compiled = Command::new("clang")
                .arg(format!("--target={target}"))
                .args([level, "-fPIC", "-c"])
                .arg(&source)
                .arg("-o")
                .arg(&object)
                .output();
            if !compiled.is_ok_and(|output| output.status.success()) {
                vlk_base::skip_test("the further argument check: no compiler for the target");
                return;
            }
            let mut binary = Binary::open(&object).unwrap();
            let mut arguments = |caller: &str, callee: &str| {
                let address = binary.find(caller).unwrap().addr;
                let code = binary.decompile(address, None, None).unwrap();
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
