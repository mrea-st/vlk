//! What the loader finds in a file is the same work on every architecture
//! that has relocations, stubs and constants of its own: names of imports and
//! unnamed functions of a stripped library, references of an object file no
//! linker has placed, and constants in the code.

use crate::common;

use common::printed;
use std::collections::BTreeSet;
use vlk::service::Binary;

struct Target {
    directory: &'static str,
    /// Whether the linker's call stubs are functions named after the import.
    stubs_are_functions: bool,
    /// Whether code reaches data relative to a global pointer, which the
    /// register information section gives where no symbol does.
    global_pointer: bool,
}

/// Code with a global pointer calls through its table and needs no stubs.
const fn target(directory: &'static str, global_pointer: bool) -> Target {
    Target {
        directory,
        stubs_are_functions: !global_pointer,
        global_pointer,
    }
}

const TARGETS: [Target; 13] = [
    target("i386", false),
    target("mips32", true),
    target("mips32be", true),
    target("mips64", true),
    target("mips64be", true),
    target("mips32r6", true),
    target("mips32r6be", true),
    target("mips64r6", true),
    target("mips64r6be", true),
    target("powerpc", false),
    target("powerpc64", false),
    target("riscv32", false),
    target("riscv64", false),
];

#[test]
fn imports_are_named_and_unnamed_code_is_found() {
    for Target {
        directory,
        stubs_are_functions,
        global_pointer,
    } in TARGETS
    {
        let mut binary = common::fixture(format!("{directory}/imports.O2.stripped.so"));
        let functions = binary.functions();
        let names: BTreeSet<&str> = functions
            .iter()
            .filter_map(|function| function.name.as_deref())
            .collect();
        let stubs: &[&str] = if stubs_are_functions {
            &["puts", "strlen", "memcpy"]
        } else {
            &[]
        };
        for name in ["report", "forward", "chain", "copy"].iter().chain(stubs) {
            assert!(names.contains(name), "{directory} {name}: {names:?}");
        }
        // Two static functions carry no name; calls and the scan find them.
        // On 64-bit PowerPC the scan also takes three words between the last
        // function and the stubs for functions.
        let unnamed: Vec<u64> = functions
            .iter()
            .filter(|function| function.name.is_none())
            .map(|function| function.addr)
            .collect();
        let expected = if directory == "powerpc64" { 5 } else { 2 };
        assert_eq!(unnamed.len(), expected, "{directory}: {unnamed:x?}");
        if global_pointer {
            let table = binary
                .image()
                .sections
                .iter()
                .find(|section| section.name == ".got")
                .expect("a global offset table")
                .vaddr;
            assert_eq!(binary.image().global_pointer, Some(table + 0x7ff0));
        }
        let report = printed(&mut binary, "report");
        assert!(
            report.contains("puts(") && report.contains("strlen("),
            "{directory}: {report}"
        );
        // A jump to a stub is a call that returns for this function.
        let forward = printed(&mut binary, "forward");
        assert!(
            forward.contains("puts(") && forward.contains("return "),
            "{directory}: {forward}"
        );
        let chain = printed(&mut binary, "chain");
        assert!(chain.contains("sub_"), "{directory}: {chain}");
        let all: String = functions
            .iter()
            .map(|function| {
                binary
                    .decompile(function.addr, None)
                    .unwrap_or_else(|error| panic!("{directory}: {error}"))
            })
            .collect();
        assert!(!all.contains("vlk_jump_target"), "{directory}: {all}");
        // The variable the library defines, which RISC-V code reaches by an
        // address the stripped file has no name for.
        if !directory.starts_with("riscv") {
            assert!(all.contains("sink = "), "{directory}: {all}");
        }
    }
}

/// An object file's code is laid out, relocated and given the tables it
/// reaches data through before it is read.
#[test]
fn object_files_are_relocated() {
    for Target { directory, .. } in TARGETS {
        let mut binary = common::fixture(format!("{directory}/calls.O2.o"));
        for (caller, callee) in [
            ("is_odd", "is_even("),
            ("is_even", "is_odd("),
            ("call_sum9", "sum9("),
            ("apply_table", "twice("),
        ] {
            let code = printed(&mut binary, caller);
            assert!(code.contains(callee), "{directory}: {code}");
        }
        if directory.starts_with("riscv") {
            // A branch within a function has a relocation there too.
            let code = printed(&mut binary, "factorial");
            assert!(
                code.contains("do {") || code.contains("while ("),
                "{directory}: {code}"
            );
            continue;
        }
        // What the object does not define is named by its symbol, and a
        // variable of its own by its name.
        let mut binary = common::fixture(format!("{directory}/memory.O2.o"));
        for (caller, named) in [
            ("string_length", "strlen("),
            ("fill_bytes", "memset("),
            ("grid_get", "grid"),
        ] {
            let code = printed(&mut binary, caller);
            assert!(code.contains(named), "{directory}: {code}");
        }
        if directory.starts_with("powerpc") {
            continue;
        }
        let linked = common::fixture(format!("{directory}/memory.O2.nodebug.elf"));
        // The stubs an object's calls of other files go through are not its own.
        let own = |binary: &Binary| {
            let functions = binary.image().functions.values();
            functions
                .filter(|function| !function.is_import_stub())
                .count()
        };
        assert_eq!(own(&binary), own(&linked), "{directory}");
        for function in binary.functions() {
            let code = binary
                .decompile(function.addr, None)
                .unwrap_or_else(|error| panic!("{directory}: {error}"));
            assert!(
                !code.contains("unsupported") && !code.contains("vlk_jump_target"),
                "{directory}: {code}"
            );
        }
    }
}

/// 10000 is one immediate on MIPS and PowerPC; on RISC-V `lui` and `addi`
/// build it, and the upper half is found on its own as well.
#[test]
fn constant_search_reads_the_constants_of_code() {
    for Target { directory, .. } in TARGETS {
        let mut binary = common::fixture(format!("{directory}/control.O2.elf"));
        let mut search = |value| common::uses_of_constant(&mut binary, value);
        let found = search(10000);
        assert!(!found.is_empty(), "{directory}");
        if directory.starts_with("riscv") {
            assert_eq!(found.len(), 1, "{directory}: {found:?}");
            assert!(!search(0x2000).is_empty(), "{directory}");
        }
    }
}

#[test]
fn riscv_listings_name_what_a_call_or_an_address_pair_reaches() {
    for directory in ["riscv32", "riscv64"] {
        for (file, function, named) in [
            ("imports.O2.stripped.so", "report", ["puts", "strlen"]),
            ("strings.O2.elf", "pick", ["kName"; 2]),
        ] {
            let binary = common::fixture(format!("{directory}/{file}"));
            let address = binary.find(function).expect(function).addr;
            let listing = binary.disasm(address, usize::MAX).expect("a listing");
            for name in named {
                assert!(
                    listing
                        .iter()
                        .any(|line| line.comment.as_deref() == Some(name)),
                    "{directory} {name}: {listing:?}"
                );
            }
        }
    }
}
