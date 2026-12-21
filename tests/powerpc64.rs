mod common;

use std::collections::BTreeSet;
use std::process::Command;

use vlk::service::Binary;

/// The call stubs the linker puts after the code of a shared object save
/// the TOC pointer and load the entry of an import relative to it; the
/// caller restores the pointer after the call.
#[test]
fn powerpc64_imports_are_named_and_unnamed_code_is_found() {
    let path = common::fixtures_dir().join("powerpc64/imports.O2.stripped.so");
    let mut binary = Binary::open(&path).unwrap();
    let names: BTreeSet<String> = binary
        .functions()
        .into_iter()
        .filter_map(|function| function.name)
        .collect();
    for name in [
        "report", "forward", "chain", "copy", "puts", "strlen", "memcpy",
    ] {
        assert!(names.contains(name), "{name}: {names:?}");
    }
    let report = binary.find("report").unwrap().addr;
    let code = binary.decompile(report, None, None).unwrap();
    assert!(code.contains("puts("), "{code}");
    assert!(code.contains("strlen("), "{code}");
    let forward = binary.find("forward").unwrap().addr;
    let code = binary.decompile(forward, None, None).unwrap();
    assert!(code.contains("return puts(s);"), "{code}");
    let chain = binary.find("chain").unwrap().addr;
    let code = binary.decompile(chain, None, None).unwrap();
    assert!(code.contains("sub_"), "{code}");
    let all: String = binary
        .functions()
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("sink = "), "{all}");
    assert!(!all.contains("vlk_jump_target"), "{all}");
}

/// An object file's code is laid out and relocated before it is read.
#[test]
fn powerpc64_object_files_are_relocated() {
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc64/calls.O2.o")).unwrap();
    for (caller, callee) in [
        ("is_odd", "is_even("),
        ("is_even", "is_odd("),
        ("call_sum9", "sum9("),
        ("apply_table", "twice("),
        ("pick_op", "twice"),
    ] {
        let address = binary.find(caller).unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains(callee), "{code}");
    }
    // What the object does not define is named by its symbol.
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc64/memory.O2.o")).unwrap();
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("strlen(s)"), "{code}");
    let address = binary.find("fill_bytes").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("memset("), "{code}");
    let address = binary.find("grid_get").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("grid"), "{code}");
}

#[test]
fn powerpc64_constant_search_reads_immediates() {
    let path = common::fixtures_dir().join("powerpc64/control.O2.elf");
    let binary = Binary::open(&path).unwrap();
    let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
    assert!(!found.is_empty());
}

/// Raw 64-bit PowerPC code is read in the byte order asked for.
#[test]
fn powerpc64_raw_code_is_read_in_either_byte_order() {
    use vlk::loader::{ByteOrder, RawArchitecture, RawOptions};
    use vlk::service::OpenOptions;
    let fixture = common::fixtures_dir().join("powerpc64/l0_arith.O2.nodebug.elf");
    let mut linked = Binary::open(&fixture).unwrap();
    let function = linked.find("add3").unwrap().clone();
    let bytes = linked
        .image()
        .read_vaddr(function.addr, function.size.unwrap())
        .unwrap()
        .to_vec();
    let expected = linked.decompile(function.addr, None, None).unwrap();
    let scratch = common::root().join("target/powerpc64-raw");
    std::fs::create_dir_all(&scratch).unwrap();
    let body = |code: &str| code[code.find('{').unwrap()..].to_owned();
    for byte_order in [ByteOrder::Big, ByteOrder::Little] {
        let path = scratch.join(format!("add3.{byte_order:?}.bin"));
        let words = bytes.as_chunks::<4>().0.iter();
        let ordered: Vec<u8> = match byte_order {
            ByteOrder::Big => words
                .flat_map(|word| u32::from_le_bytes(*word).to_be_bytes())
                .collect(),
            ByteOrder::Little => bytes.clone(),
        };
        std::fs::write(&path, ordered).unwrap();
        let mut raw = Binary::open_input(
            &path,
            None,
            &OpenOptions {
                cache: None,
                arch: None,
                member: None,
                unpack: None,
                raw: Some(RawOptions {
                    arch: RawArchitecture::PowerPc64,
                    base: function.addr,
                    entries: Vec::new(),
                    byte_order,
                }),
            },
        )
        .unwrap();
        let code = raw.decompile(function.addr, None, None).unwrap();
        assert_eq!(body(&code), body(&expected), "{code}");
    }
}

/// Compiles C for the target into `object`; false when no compiler for it
/// is on PATH.
fn compile(source: &std::path::Path, object: &std::path::Path, flags: &[&str]) -> bool {
    Command::new("clang")
        .args(["--target=powerpc64le-linux-gnu"])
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
fn powerpc64_calls_pass_and_return_floats() {
    let scratch = common::root().join("target/powerpc64-float-calls");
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
    if !compile(&source, &object, &["-O2", "-g", "-fno-pic"]) {
        vlk_base::skip_test("the float call check: no compiler for the target on PATH");
        return;
    }
    let linked = Command::new("ld.lld")
        .args(["-m", "elf64lppc", "--entry=0", "-o"])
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
    assert!(scaled.contains("scale(v, "), "{scaled}");
    assert!(!scaled.contains("also returned by the call"), "{scaled}");
    let lerped = code(&mut binary, "use_lerp");
    assert!(lerped.contains("lerp(q, p, "), "{lerped}");
    assert!(!lerped.contains("also returned by the call"), "{lerped}");
    // Each argument has its place: an integer takes the general register of
    // its place, a float the next float register. A float register holds
    // a float argument as a double.
    let mixed = code(&mut binary, "mixed");
    assert!(
        mixed.contains("double mixed(int a, double b, int c, double d)"),
        "{mixed}"
    );
    let used = code(&mut binary, "use_mixed");
    assert!(
        used.contains("= mixed(n, v, (int32_t)((uint32_t)n + 2), 5e-1);"),
        "{used}"
    );
}

/// A switch whose table holds the addresses of its cases, as code at a
/// fixed address has it. Skipped without the compiler.
#[test]
fn powerpc64_tables_of_case_addresses_are_recovered() {
    let scratch = common::root().join("target/powerpc64-case-tables");
    std::fs::create_dir_all(&scratch).unwrap();
    let cases = "c0: li 3, 10\n blr\nc1: li 3, 21\n blr\nc2: li 3, 32\n blr\nc3: li 3, 43\n blr\nlast: li 3, -1\n blr\n";
    let table = ".section .rodata\n.balign 8\ntable: .quad c0, c1, c2, c3\n";
    let dispatch = " cmpldi 3, 3\n bgt 0, last\n lis 4, table@ha\n addi 4, 4, table@l\n sldi 3, 3, 3\n ldx 3, 4, 3\n mtctr 3\n bctr\n";
    let source = scratch.join("pick.s");
    std::fs::write(
        &source,
        format!(".text\n.globl pick\n.type pick,@function\npick:\n{dispatch}{cases}.size pick,.-pick\n{table}"),
    )
    .unwrap();
    let executable = scratch.join("pick.elf");
    let built = Command::new("clang")
        .args([
            "--target=powerpc64le-linux-gnu",
            "-fno-pic",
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
fn powerpc64_a_local_whose_address_is_passed_on_is_read_from_the_frame() {
    let scratch = common::root().join("target/powerpc64-taken-local");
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

/// A call to a function another module defines is relocated in an object
/// file and named by its symbol. Skipped without the compiler.
#[test]
fn powerpc64_object_calls_to_outside_functions_are_named() {
    let scratch = common::root().join("target/powerpc64-outside-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("outside.c");
    std::fs::write(
        &source,
        "int sink(int);\nint other(int);\n\
         int twice(int x) { return sink(x + 1) + other(x + 2); }\n",
    )
    .unwrap();
    for flags in [["-O1", "-fno-pic"], ["-O1", "-fPIC"]] {
        let object = scratch.join("outside.o");
        if !compile(&source, &object, &flags) {
            vlk_base::skip_test("the outside calls check: no compiler for the target on PATH");
            return;
        }
        let mut binary = Binary::open(&object).unwrap();
        let address = binary.find("twice").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("sink("), "{flags:?}: {code}");
        assert!(code.contains("other("), "{flags:?}: {code}");
        assert!(!code.contains("sub_"), "{flags:?}: {code}");
    }
}
