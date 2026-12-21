mod common;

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

/// Calls between functions of the image that pass and return floats, in
/// code compiled here. Skipped without the compiler or the linker.
#[test]
fn mips32_calls_pass_and_return_floats() {
    let scratch = common::root().join("target/mips32-float-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("calls.c");
    std::fs::write(
        &source,
        "__attribute__((noinline)) double scale(double x, int k) { return x * k; }\n\
         __attribute__((noinline)) float lerp(float a, float b, float t) { return a + (b - a) * t; }\n\
         double use_scale(double v, int n) { return scale(v, n + 1) + 1.0; }\n\
         float use_lerp(float p, float q) { return lerp(q, p, 0.25f) + 1.0f; }\n",
    )
    .unwrap();
    let object = scratch.join("calls.o");
    let compiled = Command::new("clang")
        .args([
            "--target=mipsel-linux-gnu",
            "-march=mips32r2",
            "-mhard-float",
        ])
        .args(["-O2", "-g", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    if !compiled.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the float call check: no compiler for the target on PATH");
        return;
    }
    let linked = Command::new("ld.lld")
        .args(["-m", "elf32ltsmip"])
        .args(["--entry=0", "-o"])
        .arg(scratch.join("calls.elf"))
        .arg(&object)
        .output();
    if !linked.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the float call check: no linker on PATH");
        return;
    }
    let mut binary = Binary::open(&scratch.join("calls.elf")).unwrap();
    let code = |binary: &mut Binary, name: &str| {
        let address = binary.find(name).unwrap().addr;
        binary.decompile(address, None, None).unwrap()
    };
    let scaled = code(&mut binary, "use_scale");
    assert!(scaled.contains("= scale(v, "), "{scaled}");
    assert!(!scaled.contains("also returned by the call"), "{scaled}");
    let mixed = code(&mut binary, "use_lerp");
    assert!(mixed.contains("= lerp(q, p, "), "{mixed}");
    assert!(!mixed.contains("also returned by the call"), "{mixed}");
}

/// A switch whose table holds the addresses of its cases, as code at a
/// fixed address has it, with the index scaled next to the read and in
/// the block that checks the bound. Skipped without the compiler.
#[test]
fn mips32_tables_of_case_addresses_are_recovered() {
    let scratch = common::root().join("target/mips32-case-tables");
    std::fs::create_dir_all(&scratch).unwrap();
    let cases = "c0: jr $ra\n li $2, 10\nc1: jr $ra\n li $2, 21\nc2: jr $ra\n li $2, 32\nc3: jr $ra\n li $2, 43\nlast:\n jr $ra\n li $2, -1\n";
    let table = ".section .rodata\n.balign 4\ntable: .word c0, c1, c2, c3\n";
    for (name, dispatch) in [
        (
            "next",
            " sltiu $3, $4, 4\n beqz $3, last\n nop\n sll $2, $4, 2\n lui $4, %hi(table)\n addiu $4, $4, %lo(table)\n addu $4, $4, $2\n lw $2, 0($4)\n nop\n jr $2\n nop\n",
        ),
        (
            "before",
            " sltiu $3, $4, 4\n sll $4, $4, 2\n beqz $3, last\n nop\n lui $2, %hi(table)\n addiu $2, $2, %lo(table)\n addu $2, $2, $4\n lw $2, 0($2)\n nop\n jr $2\n nop\n",
        ),
    ] {
        let source = scratch.join(format!("{name}.s"));
        std::fs::write(
            &source,
            format!(
                ".set noreorder\n.set noat\n.text\n.globl pick\n.ent pick\n.type pick,%function\npick:\n{dispatch}{cases}.end pick\n.size pick,.-pick\n{table}"
            ),
        )
        .unwrap();
        let executable = scratch.join(format!("{name}.elf"));
        let built = Command::new("clang")
            .args([
                "--target=mipsel-linux-gnu",
                "-march=mips32r2",
                "-fno-pic",
                "-mno-abicalls",
                "-nostdlib",
                "-static",
                "-fuse-ld=lld",
                "-Wl,-e,pick",
            ])
            .arg(&source)
            .arg("-o")
            .arg(&executable)
            .output();
        if !built.is_ok_and(|output| output.status.success()) {
            vlk_base::skip_test("the case table check: no compiler for the target on PATH");
            return;
        }
        let mut binary = Binary::open(&executable).unwrap();
        let address = binary.find("pick").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        for case in ["case 0:", "case 3:", "return 10;", "return 43;"] {
            assert!(code.contains(case), "{name}: {code}");
        }
        assert!(!code.contains("vlk_jump_target"), "{name}: {code}");
    }
}

/// Unoptimized code keeps its locals in the frame. One given a constant
/// once is still not that constant when its address is passed on: the
/// callee may write it. Skipped without the compiler or the linker.
#[test]
fn mips32_a_local_whose_address_is_passed_on_is_read_from_the_frame() {
    let scratch = common::root().join("target/mips32-taken-local");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("taken.c");
    std::fs::write(
        &source,
        "int scan(const char *, int *);\nint g;\n\
         int changed(void) { int x = 5; scan(\"%d\", &x); return x + g; }\n\
         int kept(void) { int x = 5; g += 1; return x + g; }\n",
    )
    .unwrap();
    let object = scratch.join("taken.o");
    let compiled = Command::new("clang")
        .args(["--target=mipsel-linux-gnu", "-march=mips32r2", "-O0", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    if !compiled.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the taken local check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("changed").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(!code.contains("return 5 + g"), "{code}");
    assert!(code.contains("scan("), "{code}");
    let address = binary.find("kept").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("g"), "{code}");
    assert!(!code.contains("vlk_jump_target"), "{code}");
}

/// A call to a variadic function of the program passes what its format asks for: none
/// without conversions, those past the fourth word on the stack, and no word for the
/// gap before a 64-bit value. Skipped without the compiler.
#[test]
fn mips32_calls_pass_what_the_format_of_a_local_function_asks_for() {
    let scratch = common::root().join("target/mips32-further-arguments");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("further.c");
    std::fs::write(
        &source,
        "#include <stdarg.h>\nlong long wide;\n\
         __attribute__((noinline)) int sink(const char *f, va_list ap) { return f[0] + va_arg(ap, int); }\n\
         __attribute__((noinline)) int say(const char *fmt, ...) { va_list ap; va_start(ap, fmt); int r = sink(fmt, ap); va_end(ap); return r; }\n\
         int plain(int x) { return say(\"plain\") + 1; }\n\
         int two(int x, int y) { return say(\"%d and %d\", y, x) + 1; }\n\
         int pair(void) { return say(\"%lld\", wide) + 1; }\n\
         int many(int x) { return say(\"%d %d %d %d %d\", x, x + 1, x + 2, x + 3, x + 4) + 1; }\n\
         int passed(const char *f, int x) { return say(f, x) + 1; }\n\
         int lng(unsigned long v) { return say(\"%lu\", v) + 1; }\n",
    )
    .unwrap();
    let object = scratch.join("further.o");
    let compiled = Command::new("clang")
        .args([
            "--target=mipsel-linux-gnu",
            "-march=mips32r2",
            "-O1",
            "-fno-pic",
            "-mno-abicalls",
            "-G0",
            "-c",
        ])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    if !compiled.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the further arguments check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let mut code = |name: &str| {
        let address = binary.find(name).unwrap().addr;
        binary.decompile(address, None, None).unwrap()
    };
    let plain = code("plain");
    assert!(plain.contains("plain(void)"), "{plain}");
    assert!(plain.contains(r#"say("plain")"#), "{plain}");
    let two = code("two");
    assert!(
        two.contains(r#"say("%d and %d", (uint32_t)a1, (uint32_t)a0)"#),
        "{two}"
    );
    let pair = code("pair");
    assert!(pair.contains("pair(void)"), "{pair}");
    assert!(pair.contains(r#"say("%lld", "#), "{pair}");
    assert!(!pair.contains("a1"), "{pair}");
    let many = code("many");
    assert!(
        many.contains(r#"say("%d %d %d %d %d", a0, a0 + 1, a0 + 2, a0 + 3, a0 + 4)"#),
        "{many}"
    );
    // A long is one word, in the register after the format.
    let lng = code("lng");
    assert!(lng.contains(r#"say("%lu", "#), "{lng}");
    assert!(lng.contains("a0"), "{lng}");
    let passed = code("passed");
    assert!(
        passed.contains("say((uint32_t)a0, (uint32_t)a1, (uint32_t)a2, (uint32_t)a3)"),
        "{passed}"
    );
}

/// Code that is not position-independent calls a function another module
/// defines by a direct jump whose target the linker fills in. In an
/// object file the call is still named. Skipped without the compiler.
#[test]
fn mips32_object_calls_to_outside_functions_are_named() {
    let scratch = common::root().join("target/mips32-outside-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("outside.c");
    std::fs::write(
        &source,
        "int sink(int);\nint other(int);\n\
         int twice(int x) { return sink(x + 1) + other(x + 2); }\n",
    )
    .unwrap();
    let object = scratch.join("outside.o");
    let compiled = Command::new("clang")
        .args([
            "--target=mipsel-linux-gnu",
            "-march=mips32r2",
            "-O1",
            "-fno-pic",
            "-mno-abicalls",
            "-c",
        ])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .output();
    if !compiled.is_ok_and(|output| output.status.success()) {
        vlk_base::skip_test("the outside calls check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("twice").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("sink(a0 + 1)"), "{code}");
    assert!(code.contains("other("), "{code}");
    assert!(!code.contains("sub_"), "{code}");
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
            call.contains(r#"printf("%d %lld %s\n", (uint32_t)a0, a1, a2)"#),
            "{level}\n{code}"
        );
    }
}
