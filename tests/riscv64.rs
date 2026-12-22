use crate::common;

use std::collections::BTreeSet;

use vlk::service::Binary;

#[test]
fn riscv64_imports_are_named_and_unnamed_code_is_found() {
    let path = common::fixtures_dir().join("riscv64/imports.O2.stripped.so");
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
fn riscv64_listings_name_the_data_an_address_pair_reaches() {
    let path = common::fixtures_dir().join("riscv64/strings.O2.elf");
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
fn riscv64_constant_search_joins_the_two_halves_of_a_constant() {
    let path = common::fixtures_dir().join("riscv64/control.O2.elf");
    let binary = Binary::open(&path).unwrap();
    // `lui a1, 0x2` and `addi a1, a1, 0x710` build 10000.
    let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
    assert_eq!(found.len(), 1, "{found:?}");
    let upper = vlk::xrefs::constants::search(binary.image(), 0x2000, None).unwrap();
    assert!(!upper.is_empty());
}

#[test]
fn riscv64_object_files_are_relocated() {
    let path = common::fixtures_dir().join("riscv64/calls.O2.o");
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
