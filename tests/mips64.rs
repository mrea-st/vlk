mod common;

use std::collections::BTreeSet;
use std::process::Command;

use vlk::service::Binary;

/// Both byte orders: the directories of the little- and big-endian fixtures.
const DIRECTORIES: [&str; 2] = ["mips64", "mips64be"];

#[test]
fn mips64_imports_are_named_and_unnamed_code_is_found() {
    for directory in DIRECTORIES {
        let path = common::fixtures_dir().join(format!("{directory}/imports.O2.stripped.so"));
        let mut binary = Binary::open(&path).unwrap();
        let names: BTreeSet<String> = binary
            .functions()
            .into_iter()
            .filter_map(|function| function.name)
            .collect();
        for name in ["report", "forward", "chain", "copy"] {
            assert!(names.contains(name), "{directory} {name}: {names:?}");
        }
        // The two static functions carry no name; calls and the scan find them.
        let unnamed = binary
            .functions()
            .iter()
            .filter(|function| function.name.is_none())
            .count();
        assert_eq!(unnamed, 2, "{directory}");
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
        // The caller sign-extends the int it returns, as the ABI asks.
        assert!(code.contains("puts(s)"), "{code}");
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
}

/// An object file's code reaches what it names through a table no linker
/// has built yet: the loader builds it.
#[test]
fn mips64_object_files_are_relocated() {
    for directory in DIRECTORIES {
        let mut binary =
            Binary::open(&common::fixtures_dir().join(format!("{directory}/calls.O2.o"))).unwrap();
        for (caller, callee) in [
            ("is_odd", "is_even("),
            ("is_even", "is_odd("),
            ("call_sum9", "sum9("),
            ("apply_table", "twice("),
        ] {
            let address = binary.find(caller).unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            assert!(code.contains(callee), "{directory}: {code}");
        }
        // What the object does not define is named by its symbol.
        let mut binary =
            Binary::open(&common::fixtures_dir().join(format!("{directory}/memory.O2.o"))).unwrap();
        let address = binary.find("string_length").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("strlen(s)"), "{directory}: {code}");
        let address = binary.find("fill_bytes").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("memset("), "{directory}: {code}");
        let linked = Binary::open(
            &common::fixtures_dir().join(format!("{directory}/memory.O2.nodebug.elf")),
        )
        .unwrap();
        assert_eq!(binary.functions().len(), linked.functions().len());
        for function in binary.functions() {
            let code = binary.decompile(function.addr, None, None).unwrap();
            assert!(
                !code.contains("unsupported") && !code.contains("vlk_jump_target"),
                "{code}"
            );
        }
    }
}

#[test]
fn mips64_constant_search_reads_immediates() {
    for directory in DIRECTORIES {
        let path = common::fixtures_dir().join(format!("{directory}/control.O2.elf"));
        let binary = Binary::open(&path).unwrap();
        let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
        assert!(!found.is_empty(), "{directory}");
    }
}

#[test]
fn mips64_raw_code_is_read_in_the_order_asked_for() {
    use vlk::loader::{ByteOrder, RawArchitecture, RawOptions};
    use vlk::service::OpenOptions;
    for (directory, order, other) in [
        ("mips64", ByteOrder::Little, ByteOrder::Big),
        ("mips64be", ByteOrder::Big, ByteOrder::Little),
    ] {
        let fixture = common::fixtures_dir().join(format!("{directory}/l0_arith.O2.nodebug.elf"));
        let mut linked = Binary::open(&fixture).unwrap();
        let function = linked.find("add3").unwrap().clone();
        let bytes = linked
            .image()
            .read_vaddr(function.addr, function.size.unwrap())
            .unwrap()
            .to_vec();
        let expected = linked.decompile(function.addr, None, None).unwrap();
        let scratch = common::root().join("target/mips64-raw").join(directory);
        std::fs::create_dir_all(&scratch).unwrap();
        let path = scratch.join("add3.bin");
        std::fs::write(&path, bytes).unwrap();
        let open = |byte_order| {
            Binary::open_input(
                &path,
                None,
                &OpenOptions {
                    cache: None,
                    arch: None,
                    member: None,
                    unpack: None,
                    raw: Some(RawOptions {
                        arch: RawArchitecture::Mips64,
                        base: function.addr,
                        entries: Vec::new(),
                        byte_order,
                    }),
                },
            )
            .unwrap()
        };
        let body = |code: &str| code[code.find('{').unwrap()..].to_owned();
        let mut raw = open(order);
        let code = raw.decompile(function.addr, None, None).unwrap();
        assert_eq!(body(&code), body(&expected), "{code}");
        // Read the other way round the same bytes are other instructions.
        let mut turned = open(other);
        let turned = turned.decompile(function.addr, None, None);
        assert!(turned.map_or(true, |turned| body(&turned) != body(&expected)));
    }
}

/// Compiles C for the little-endian target into `object`; false when no
/// compiler for it is on PATH.
fn compile(source: &std::path::Path, object: &std::path::Path, flags: &[&str]) -> bool {
    Command::new("clang")
        .args([
            "--target=mips64el-linux-gnuabi64",
            "-march=mips64r2",
            "-mabi=64",
            "-mhard-float",
        ])
        .args(flags)
        .arg("-c")
        .arg(source)
        .arg("-o")
        .arg(object)
        .output()
        .is_ok_and(|output| output.status.success())
}

/// Calls between functions of the image that pass and return floats, in
/// code compiled here. Skipped without the compiler or the linker.
#[test]
fn mips64_calls_pass_and_return_floats() {
    let scratch = common::root().join("target/mips64-float-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("calls.c");
    std::fs::write(
        &source,
        "__attribute__((noinline)) double scale(double x, int k) { return x * k; }\n\
         __attribute__((noinline)) float lerp(float a, float b, float t) { return a + (b - a) * t; }\n\
         __attribute__((noinline)) double mixed(int a, double b, int c, float d) { return a * b + c * d; }\n\
         double use_scale(double v, int n) { return scale(v, n + 1) + 1.0; }\n\
         float use_lerp(float p, float q) { return lerp(q, p, 0.25f) + 1.0f; }\n\
         double use_mixed(double v, int n) { return mixed(n, v, n + 2, 0.5f) + 1.0; }\n",
    )
    .unwrap();
    let object = scratch.join("calls.o");
    if !compile(&source, &object, &["-O2", "-g"]) {
        vlk_base::skip_test("the float call check: no compiler for the target on PATH");
        return;
    }
    let linked = Command::new("ld.lld")
        .args(["-m", "elf64ltsmip"])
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
    let lerped = code(&mut binary, "use_lerp");
    assert!(lerped.contains("= lerp(q, p, "), "{lerped}");
    assert!(!lerped.contains("also returned by the call"), "{lerped}");
    // Each argument has its place: an integer in a general register, a
    // float in the float register of the same position.
    let mixed = code(&mut binary, "mixed");
    assert!(
        mixed.contains("double mixed(int a, double b, int c, float d)"),
        "{mixed}"
    );
    let used = code(&mut binary, "use_mixed");
    assert!(
        used.contains("= mixed(n, v, (int32_t)((uint32_t)n + 2), 5e-1f)"),
        "{used}"
    );
}

/// A switch whose table holds the addresses of its cases, as code at a
/// fixed address has it. Skipped without the compiler.
#[test]
fn mips64_tables_of_case_addresses_are_recovered() {
    let scratch = common::root().join("target/mips64-case-tables");
    std::fs::create_dir_all(&scratch).unwrap();
    let cases = "c0: jr $ra\n li $2, 10\nc1: jr $ra\n li $2, 21\nc2: jr $ra\n li $2, 32\nc3: jr $ra\n li $2, 43\nlast:\n jr $ra\n li $2, -1\n";
    let table = ".section .rodata\n.balign 8\ntable: .dword c0, c1, c2, c3\n";
    let dispatch = " sltiu $3, $4, 4\n beqz $3, last\n nop\n dsll $2, $4, 3\n lui $4, %highest(table)\n daddiu $4, $4, %higher(table)\n dsll $4, $4, 16\n daddiu $4, $4, %hi(table)\n dsll $4, $4, 16\n daddiu $4, $4, %lo(table)\n daddu $4, $4, $2\n ld $2, 0($4)\n jr $2\n nop\n";
    let source = scratch.join("pick.s");
    std::fs::write(
        &source,
        format!(
            ".set noreorder\n.set noat\n.text\n.globl pick\n.ent pick\n.type pick,%function\npick:\n{dispatch}{cases}.end pick\n.size pick,.-pick\n{table}"
        ),
    )
    .unwrap();
    let executable = scratch.join("pick.elf");
    let built = Command::new("clang")
        .args([
            "--target=mips64el-linux-gnuabi64",
            "-march=mips64r2",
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
        assert!(code.contains(case), "{code}");
    }
    assert!(!code.contains("vlk_jump_target"), "{code}");
}

/// Unoptimized code keeps its locals in the frame. One given a constant
/// once is still not that constant when its address is passed on: the
/// callee may write it. Skipped without the compiler.
#[test]
fn mips64_a_local_whose_address_is_passed_on_is_read_from_the_frame() {
    let scratch = common::root().join("target/mips64-taken-local");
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
    if !compile(&source, &object, &["-O0"]) {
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

/// A call to a variadic function of the program passes what its format
/// asks for: none without conversions, and one register each for the
/// rest. Skipped without the compiler.
#[test]
fn mips64_calls_pass_what_the_format_of_a_local_function_asks_for() {
    let scratch = common::root().join("target/mips64-further-arguments");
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
         int many(int x) { return say(\"%d %d %d %d %d\", x, x + 1, x + 2, x + 3, x + 4) + 1; }\n",
    )
    .unwrap();
    let object = scratch.join("further.o");
    if !compile(
        &source,
        &object,
        &["-O1", "-fno-pic", "-mno-abicalls", "-G0"],
    ) {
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
    assert!(two.contains(r#"say("%d and %d", a1, a0)"#), "{two}");
    let pair = code("pair");
    assert!(pair.contains("pair(void)"), "{pair}");
    assert!(pair.contains(r#"say("%lld", "#), "{pair}");
    let many = code("many");
    assert!(
        many.contains(r#"say("%d %d %d %d %d", a0, (int32_t)((uint32_t)a0 + 1), "#),
        "{many}"
    );
}

/// Code that is not position-independent calls a function another module
/// defines by a direct jump whose target the linker fills in. In an
/// object file the call is still named. Skipped without the compiler.
#[test]
fn mips64_object_calls_to_outside_functions_are_named() {
    let scratch = common::root().join("target/mips64-outside-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("outside.c");
    std::fs::write(
        &source,
        "int sink(int);\nint other(int);\n\
         int twice(int x) { return sink(x + 1) + other(x + 2); }\n",
    )
    .unwrap();
    let object = scratch.join("outside.o");
    if !compile(&source, &object, &["-O1", "-fno-pic", "-mno-abicalls"]) {
        vlk_base::skip_test("the outside calls check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap();
    let address = binary.find("twice").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("sink("), "{code}");
    assert!(code.contains("other("), "{code}");
    assert!(!code.contains("sub_"), "{code}");
}
