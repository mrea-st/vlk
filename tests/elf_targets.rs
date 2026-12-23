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

/// The places in the file header of the section header table's offset, and of the number of
/// its entries and the one with their names.
fn section_table(bytes: &[u8]) -> [std::ops::Range<usize>; 2] {
    match bytes[4] {
        1 => [32..36, 48..52],
        _ => [40..48, 60..64],
    }
}

fn without_section_table(mut bytes: Vec<u8>) -> Vec<u8> {
    for field in section_table(&bytes) {
        bytes[field].fill(0);
    }
    bytes
}

/// The file as a tool leaves it that removes the symbols of the linker and the debug
/// information.
fn without_symbols(mut bytes: Vec<u8>) -> Vec<u8> {
    use object::read::elf::{FileHeader, SectionHeader};

    fn kinds<Elf: FileHeader<Endian = object::Endianness>>(bytes: &[u8]) -> Vec<usize> {
        let header = Elf::parse(bytes).expect("a file header");
        let endian = header.endian().expect("a byte order");
        let start: u64 = header.e_shoff(endian).into();
        let size = usize::from(header.e_shentsize(endian));
        let sections = header.sections(endian, bytes).expect("a section table");
        sections
            .iter()
            .enumerate()
            .filter(|(_, section)| {
                let name = sections.section_name(endian, section).expect("a name");
                section.sh_type(endian) == object::elf::SHT_SYMTAB || name.starts_with(b".debug_")
            })
            .map(|(index, _)| start as usize + index * size + 4)
            .collect()
    }

    let kinds = if bytes[4] == 1 {
        kinds::<object::elf::FileHeader32<object::Endianness>>(&bytes)
    } else {
        kinds::<object::elf::FileHeader64<object::Endianness>>(&bytes)
    };
    for kind in kinds {
        bytes[kind..kind + 4].fill(0);
    }
    bytes
}

/// Each function's address, name and code. The names of sections in comments are left out.
fn contents(path: &std::path::Path) -> Vec<(u64, Option<String>, String)> {
    let mut binary =
        Binary::open(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let functions: Vec<_> = binary
        .functions()
        .iter()
        .map(|function| (function.addr, function.name.clone()))
        .collect();
    functions
        .into_iter()
        .map(|(address, name)| {
            let code = binary
                .decompile(address, None)
                .unwrap_or_else(|error| panic!("{} {address:#x}: {error}", path.display()));
            let lines = code.lines().map(|line| {
                let reference = line
                    .strip_prefix("/* ref: ")
                    .filter(|_| !line.contains('"'));
                match reference.and_then(|rest| rest.split(' ').next()) {
                    Some(place) => format!("/* ref: {place} */"),
                    None => line.to_owned(),
                }
            });
            (address, name, lines.collect::<Vec<_>>().join("\n"))
        })
        .collect()
}

#[test]
fn a_linked_file_reads_the_same_without_section_headers() {
    let directory = common::scratch("no-section-headers");
    let path = directory.join("file");
    let whole = directory.join("whole");
    let fixtures = TARGETS
        .iter()
        .map(|target| format!("{}/imports.O2.stripped.so", target.directory))
        .chain(
            [
                "arm32/aggregate_abi.arm.O2.elf",
                "arm32be/aggregate_abi.arm.O2.elf",
                "type_library_linux_arm64",
                "type_library_linux_x86_64",
            ]
            .map(str::to_owned),
        );
    for fixture in fixtures {
        let bytes = std::fs::read(common::fixtures_dir().join(&fixture)).unwrap();
        std::fs::write(&whole, without_symbols(bytes.clone())).unwrap();
        std::fs::write(&path, without_section_table(bytes)).unwrap();
        let found = contents(&path);
        let expected = contents(&whole);
        for (found, expected) in found.iter().zip(&expected) {
            assert_eq!(found, expected, "{fixture}");
        }
        assert_eq!(found.len(), expected.len(), "{fixture}");
    }
}

#[test]
fn lengths_in_a_dynamic_table_are_bounded_by_the_file() {
    use object::read::elf::{FileHeader, ProgramHeader};

    fn damaged<Elf: FileHeader<Endian = object::Endianness>>(bytes: &[u8]) -> Vec<Vec<u8>> {
        let header = Elf::parse(bytes).unwrap();
        let endian = header.endian().unwrap();
        let segments = header.program_headers(endian, bytes).unwrap();
        let dynamic = segments
            .iter()
            .find(|segment| segment.p_type(endian) == object::elf::PT_DYNAMIC)
            .unwrap();
        let start: u64 = dynamic.p_offset(endian).into();
        let size: u64 = dynamic.p_filesz(endian).into();
        let width = if header.is_type_64() { 8 } else { 4 };
        (start as usize..(start + size) as usize)
            .step_by(2 * width)
            .map(|entry| {
                let mut bytes = bytes.to_vec();
                bytes[entry + width..entry + 2 * width].fill(0xff);
                bytes
            })
            .collect()
    }

    let directory = common::scratch("damaged-dynamic");
    let path = directory.join("file");
    for target in ["riscv64", "powerpc", "mips32"] {
        let fixture = common::fixtures_dir().join(format!("{target}/imports.O2.stripped.so"));
        let bytes = without_section_table(std::fs::read(fixture).unwrap());
        let files = if bytes[4] == 1 {
            damaged::<object::elf::FileHeader32<object::Endianness>>(&bytes)
        } else {
            damaged::<object::elf::FileHeader64<object::Endianness>>(&bytes)
        };
        for file in files {
            std::fs::write(&path, file).unwrap();
            Binary::open(&path).unwrap_or_else(|error| panic!("{target}: {error}"));
        }
    }
}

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
        let unnamed: Vec<u64> = functions
            .iter()
            .filter(|function| function.name.is_none())
            .map(|function| function.addr)
            .collect();
        assert_eq!(unnamed.len(), 2, "{directory}: {unnamed:x?}");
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
        // The variable the library defines, reached through the table.
        assert!(all.contains("sink = "), "{directory}: {all}");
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
        // The stubs an object's calls of other files go through are not its own,
        // and have no code there.
        let own = |binary: &Binary| -> Vec<u64> {
            let functions = binary.image().functions.values();
            functions
                .filter(|function| !function.is_import_stub())
                .map(|function| function.addr)
                .collect()
        };
        assert_eq!(own(&binary).len(), own(&linked).len(), "{directory}");
        for address in own(&binary) {
            let code = binary
                .decompile(address, None)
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
