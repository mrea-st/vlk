use crate::common;

use std::collections::BTreeSet;

use vlk::service::Binary;

#[test]
fn mips32be_imports_are_named_and_unnamed_code_is_found() {
    let path = common::fixtures_dir().join("mips32be/imports.O2.stripped.so");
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
fn mips32be_object_files_are_relocated() {
    let mut binary = Binary::open(&common::fixtures_dir().join("mips32be/calls.O2.o")).unwrap();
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
    let mut binary = Binary::open(&common::fixtures_dir().join("mips32be/memory.O2.o")).unwrap();
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("strlen(a0)"), "{code}");
    let address = binary.find("fill_bytes").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("memset(a0, "), "{code}");
    let linked =
        Binary::open(&common::fixtures_dir().join("mips32be/memory.O2.nodebug.elf")).unwrap();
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
fn mips32be_constant_search_reads_immediates() {
    let path = common::fixtures_dir().join("mips32be/control.O2.elf");
    let binary = Binary::open(&path).unwrap();
    // `addiu $at, $zero, 10000`
    let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
    assert!(!found.is_empty());
}

#[test]
fn mips32be_raw_code_is_read_in_the_order_asked_for() {
    use vlk::loader::{ByteOrder, RawArchitecture, RawOptions};
    use vlk::service::OpenOptions;
    let fixture = common::fixtures_dir().join("mips32be/l0_arith.O2.nodebug.elf");
    let mut linked = Binary::open(&fixture).unwrap();
    let function = linked.find("add3").unwrap().clone();
    let bytes = linked
        .image()
        .read_vaddr(function.addr, function.size.unwrap())
        .unwrap()
        .to_vec();
    let expected = linked.decompile(function.addr, None, None).unwrap();
    let scratch = common::root().join("target/mips32be-raw");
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
                    arch: RawArchitecture::Mips32,
                    base: function.addr,
                    entries: Vec::new(),
                    byte_order,
                }),
            },
        )
        .unwrap()
    };
    let body = |code: &str| code[code.find('{').unwrap()..].to_owned();
    let mut big = open(ByteOrder::Big);
    let code = big.decompile(function.addr, None, None).unwrap();
    assert_eq!(body(&code), body(&expected), "{code}");
    // Read the other way round the same bytes are other instructions.
    let mut little = open(ByteOrder::Little);
    let other = little.decompile(function.addr, None, None);
    assert!(other.map_or(true, |other| body(&other) != body(&expected)));
}
