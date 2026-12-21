mod common;

use std::collections::BTreeSet;
use std::process::Command;

use vlk::service::Binary;

#[test]
fn riscv32_imports_are_named_and_unnamed_code_is_found() {
    let path = common::fixtures_dir().join("riscv32/imports.O2.stripped.so");
    let mut binary = Binary::open(&path).unwrap();
    let names: BTreeSet<String> = binary
        .functions()
        .into_iter()
        .filter_map(|function| function.name)
        .collect();
    for name in [
        "puts", "strlen", "memcpy", "report", "forward", "chain", "copy",
    ] {
        assert!(names.contains(name), "{name}: {names:?}");
    }
    // The two static functions carry no name; calls and the scan find them.
    let unnamed = binary
        .functions()
        .iter()
        .filter(|function| function.name.is_none())
        .count();
    assert_eq!(unnamed, 2);
    let report = binary.find("report").unwrap().addr;
    let code = binary.decompile(report, None, None).unwrap();
    assert!(code.contains("puts("), "{code}");
    assert!(code.contains("strlen("), "{code}");
    // A jump to a stub is a call that returns for this function.
    let forward = binary.find("forward").unwrap().addr;
    let code = binary.decompile(forward, None, None).unwrap();
    assert!(code.contains("return puts("), "{code}");
    let listing = binary.disasm(report, usize::MAX).unwrap();
    let comments: Vec<&str> = listing
        .iter()
        .filter_map(|line| line.comment.as_deref())
        .collect();
    assert!(comments.contains(&"puts"), "{comments:?}");
    assert!(comments.contains(&"strlen"), "{comments:?}");
}

#[test]
fn riscv32_listings_name_the_data_an_address_pair_reaches() {
    let path = common::fixtures_dir().join("riscv32/strings.O2.elf");
    let binary = Binary::open(&path).unwrap();
    let pick = binary.find("pick").unwrap().addr;
    let listing = binary.disasm(pick, usize::MAX).unwrap();
    assert!(
        listing
            .iter()
            .any(|line| line.comment.as_deref() == Some("kName")),
        "{listing:?}"
    );
}

#[test]
fn riscv32_constant_search_joins_the_two_halves_of_a_constant() {
    let path = common::fixtures_dir().join("riscv32/control.O2.elf");
    let binary = Binary::open(&path).unwrap();
    // `lui a1, 0x2` and `addi a1, a1, 0x710` build 10000.
    let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
    assert_eq!(found.len(), 1, "{found:?}");
    let upper = vlk::xrefs::constants::search(binary.image(), 0x2000, None).unwrap();
    assert!(!upper.is_empty());
}

#[test]
fn riscv32_object_files_are_relocated() {
    let path = common::fixtures_dir().join("riscv32/calls.O2.o");
    let mut binary = Binary::open(&path).unwrap();
    for (caller, callee) in [
        ("is_odd", "is_even("),
        ("is_even", "is_odd("),
        ("call_sum9", "sum9("),
    ] {
        let address = binary.find(caller).unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains(callee), "{code}");
    }
    let address = binary.find("factorial").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("do {") || code.contains("while ("), "{code}");
}

/// Calls between functions of the image that pass and return floats, in
/// code compiled here. Skipped without the compiler or the linker.
#[test]
fn riscv32_calls_pass_and_return_floats() {
    let scratch = common::root().join("target/riscv32-float-calls");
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
            "--target=riscv32-unknown-elf",
            "-march=rv32gc",
            "-mabi=ilp32d",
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
        .args(["-m", "elf32lriscv"])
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
