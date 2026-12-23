use crate::common;

use std::collections::BTreeSet;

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
    let code = binary.decompile(report, None).unwrap();
    assert!(code.contains("puts("), "{code}");
    assert!(code.contains("strlen("), "{code}");
    let forward = binary.find("forward").unwrap().addr;
    let code = binary.decompile(forward, None).unwrap();
    assert!(code.contains("return puts(s);"), "{code}");
    let chain = binary.find("chain").unwrap().addr;
    let code = binary.decompile(chain, None).unwrap();
    assert!(code.contains("sub_"), "{code}");
    let all: String = binary
        .functions()
        .iter()
        .map(|function| binary.decompile(function.addr, None).unwrap())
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
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(callee), "{code}");
    }
    // What the object does not define is named by its symbol.
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc64/memory.O2.o")).unwrap();
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("strlen(s)"), "{code}");
    let address = binary.find("fill_bytes").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("memset("), "{code}");
    let address = binary.find("grid_get").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("grid"), "{code}");
}

#[test]
fn powerpc64_constant_search_reads_immediates() {
    let path = common::fixtures_dir().join("powerpc64/control.O2.elf");
    let found = common::script(&format!(
        "vlk.open({path:?}).constants('0x2710').matches.length > 0"
    ));
    assert_eq!(found.trim(), "true");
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
    let expected = linked.decompile(function.addr, None).unwrap();
    let scratch = common::scratch("powerpc64-raw");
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
        let mut raw = Binary::open_with(
            &path,
            &OpenOptions {
                raw: Some(RawOptions {
                    arch: RawArchitecture::PowerPc64,
                    base: function.addr,
                    entries: Vec::new(),
                    byte_order,
                }),
                ..Default::default()
            },
        )
        .unwrap();
        let code = raw.decompile(function.addr, None).unwrap();
        assert_eq!(body(&code), body(&expected), "{code}");
    }
}

/// Zero words fill the space after a function, or begin the table that
/// describes it for a debugger.
#[test]
fn zero_words_between_functions_are_no_functions() {
    let path = common::fixtures_dir().join("powerpc64/imports.O2.stripped.so");
    let starts: BTreeSet<u64> = Binary::open(&path)
        .unwrap()
        .functions()
        .into_iter()
        .map(|function| function.addr)
        .collect();
    for zero in [0x10684, 0x10688, 0x1068c] {
        assert!(!starts.contains(&zero), "{zero:#x}: {starts:x?}");
    }
}

/// ELF v2 keeps a structure of less than a doubleword in the low end of its register, so
/// a big-endian target finds its members there.
#[test]
fn big_endian_short_structures_are_read_at_the_low_end() {
    let source = "struct pair { short a; short b; };\n\
         struct bytes { char v[3]; };\n\
         __attribute__((noinline)) int second(struct pair p) { return p.b; }\n\
         __attribute__((noinline)) struct pair make(short a, short b) { struct pair p = { a, b }; return p; }\n\
         __attribute__((noinline)) int last(struct bytes p) { return p.v[2]; }\n\
         int use(short a) { return make(a, 7).b; }\n";
    let flags = [
        "--target=powerpc64-linux-musl",
        "-O2",
        "-g",
        "-ffreestanding",
    ];
    let Some(mut binary) = common::compiler::object("powerpc64-short", &flags, source) else {
        return;
    };
    let mut code = |name| common::printed(&mut binary, name);
    for (name, expected) in [
        ("second", "return p.b;"),
        ("make", ".b = b;"),
        ("use", "make(a, 7).b"),
    ] {
        let code = code(name);
        assert!(code.contains(expected), "{name}: {code}");
    }
    let last = code("last");
    assert!(last.contains("+ 0x5, &p, 3)"), "{last}");
}
