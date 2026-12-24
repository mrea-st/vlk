//! An object leaves the targets of its calls and the addresses its code takes to relocations.
//! Each is printed as what its relocation names, or named as unresolved.

use crate::common;

use common::printed;
use object::read::Object;
use object::read::macho::{MachHeader, MachOFile32, Section};
use vlk::loader::Pointer;
use vlk::service::Binary;

/// The function `name` as printed, without what comes before it.
fn body(binary: &mut Binary, name: &str) -> String {
    let code = printed(binary, name);
    code.split_once("vlk pseudo-C")
        .expect("a function")
        .1
        .to_owned()
}

#[test]
fn what_lies_at_an_offset_in_a_section_is_named() {
    for target in [
        "x86_64",
        "i386",
        "aarch64",
        "arm",
        "thumb",
        "riscv32",
        "riscv64",
        "mips",
        "mips.absolute",
        "mips64el",
        "powerpc",
        "powerpc64le",
    ] {
        let mut binary = common::fixture(format!("object_relocations/sections.{target}.o"));
        for (function, named) in [
            ("begins", ["first", "once("]),
            ("calls", ["twice(", "+ 1"]),
            ("leaves", ["twice(", "+ 3"]),
            ("maybe", ["twice(", "5"]),
            ("address", ["twice", "return"]),
            ("through", ["handlers", "return"]),
            ("stores", ["second", "="]),
        ] {
            let code = body(&mut binary, function);
            for text in named {
                assert!(code.contains(text), "{target}: no {text} in\n{code}");
            }
            let wrong = if function == "begins" {
                "twice"
            } else {
                "once"
            };
            assert!(!code.contains(wrong), "{target}: {wrong} in\n{code}");
        }
        let twice = binary.find("twice").expect("the function").addr;
        let image = binary.image();
        let table = image
            .data_symbols
            .iter()
            .find(|(_, name)| *name == "handlers")
            .map(|(address, _)| *address)
            .expect("the table");
        let width = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
        let Some(Pointer::Address(second)) = image.read_pointer(table + width) else {
            panic!("{target}: no address in the table");
        };
        let mode = u64::from(target == "thumb");
        assert_eq!(second, twice + mode, "{target}");
    }
}

const SOURCE: &str = include_str!("cases/object_relocations/references.c");

fn check(name: &str, binary: &mut Binary) {
    let mut holds = |function: &str, expected: &[&str], absent: &[&str]| {
        let code = printed(binary, function);
        let code = code.split_once("vlk pseudo-C").expect("a function").1;
        for text in expected {
            assert!(code.contains(text), "{name}: no {text} in\n{code}");
        }
        for text in absent.iter().chain(&["not applied", "unresolved"]) {
            assert!(!code.contains(text), "{name}: {text} in\n{code}");
        }
    };
    let prefix = if underscored(name) { "_" } else { "" };
    let of = |function: &str| format!("{prefix}{function}");
    holds(&of("calls"), &["outside", "twice("], &["once("]);
    holds(&of("leaves"), &["outside"], &["twice(", "once("]);
    holds(&of("reads"), &["counter", "table", "hidden"], &[]);
    holds(&of("near"), &["once(", "twice("], &["calls("]);
    holds(&of("far"), &["once(", "twice("], &["calls("]);
}

/// Whether the functions of the target go by symbols that begin with an underscore.
fn underscored(target: &str) -> bool {
    target.contains("apple")
}

/// The symbols of a Windows object for i386 are written otherwise than the names in C, and
/// those of the conventions whose callee removes the arguments tell how many it takes.
#[test]
fn functions_of_windows_objects_go_by_their_names_in_c() {
    let source = "__declspec(dllimport) int puts(const char *);\n\
                  int __stdcall both(int, int);\n\
                  int __fastcall quick(int, int, int);\n\
                  int plain(int);\n\
                  extern int table[4];\n\
                  int __stdcall start(int a) {\n\
                  puts(\"x\");\n\
                  return both(a, 1) + quick(a, 2, 3) + plain(4) + table[1];\n}\n";
    let flags = ["--target=i686-pc-windows-msvc", "-O1"];
    let Some(mut binary) = common::compiler::object("windows-names", &flags, source) else {
        return;
    };
    for symbol in ["start", "_start@4"] {
        let code = printed(&mut binary, symbol);
        for text in [
            "start(uint32_t a0)",
            "puts(\"x\")",
            "both(",
            ", 1)",
            "quick(",
            ", 2, 3)",
            "plain(4)",
            "table[1]",
        ] {
            assert!(code.contains(text), "no {text} in\n{code}");
        }
        assert!(
            !code.contains("unknown") && !code.contains("_plt"),
            "{code}"
        );
    }
}

#[test]
fn calls_and_addresses_are_those_of_the_relocations() {
    let targets: [&[&str]; 19] = [
        &["--target=armv7-apple-ios9"],
        &["--target=armv7-apple-ios9", "-static"],
        &["--target=armv7-apple-ios9", "-marm"],
        &["--target=armv7-apple-ios9", "-marm", "-static"],
        &["--target=armv7k-apple-watchos3"],
        &["--target=i386-apple-macosx10.7"],
        &["--target=i386-apple-macosx10.7", "-static"],
        &["--target=arm64-apple-ios12"],
        &["--target=x86_64-apple-macosx10.13"],
        &["--target=thumbv7-pc-windows-msvc"],
        &["--target=aarch64-pc-windows-msvc"],
        &["--target=i686-pc-windows-msvc"],
        &["--target=x86_64-pc-windows-msvc"],
        &["--target=armv7a-linux-gnueabihf"],
        &["--target=thumbv7m-none-eabi"],
        &["--target=aarch64-linux-gnu"],
        &["--target=i386-linux-gnu", "-fno-pic"],
        &["--target=x86_64-linux-gnu"],
        &["--target=powerpc-linux-gnu"],
    ];
    for target in targets {
        let mut flags = target.to_vec();
        flags.extend(["-O1", "-ffreestanding", "-Wno-incompatible-sysroot"]);
        let name = target.join(" ");
        if let Some(mut binary) = common::compiler::object("object-relocations", &flags, SOURCE) {
            check(&name, &mut binary);
        }
    }
}

#[test]
fn objects_of_32_bit_apple_targets_name_what_they_reach() {
    for name in ["armv7.arm", "armv7.thumb", "armv7k"] {
        let mut binary = common::fixture(format!("object_relocations/references.{name}.o"));
        check(&format!("{name} apple"), &mut binary);
    }
}

/// The file with another type in the relocations of its Thumb branches.
fn with_unknown_branches(mut bytes: Vec<u8>) -> Vec<u8> {
    let file = MachOFile32::<object::Endianness>::parse(&*bytes).expect("an object");
    let endian = file.macho_header().endian().expect("a byte order");
    let mut places = Vec::new();
    for section in file.sections() {
        let header = section.macho_section();
        for (index, relocation) in section
            .macho_relocations()
            .expect("relocations")
            .iter()
            .enumerate()
        {
            if relocation.info(endian).r_type == object::macho::ARM_THUMB_RELOC_BR22 {
                places.push(header.reloff(endian) as usize + index * 8 + 7);
            }
        }
    }
    assert!(!places.is_empty());
    for place in places {
        bytes[place] = bytes[place] & 0xf | 0xf0;
    }
    bytes
}

#[test]
fn a_branch_of_an_unknown_type_goes_to_no_function() {
    let path = common::fixtures_dir().join("object_relocations/references.armv7.thumb.o");
    let bytes = std::fs::read(path).expect("the fixture");
    let directory = common::scratch("unknown-branches");
    let changed = directory.join("changed.o");
    std::fs::write(&changed, with_unknown_branches(bytes)).expect("writing the object");
    let mut binary = Binary::open(&changed).expect("the object");
    for name in ["_calls", "_leaves"] {
        let code = printed(&mut binary, name);
        assert!(
            code.contains("not applied") && code.contains("against _outside"),
            "{code}"
        );
        let body = code.split_once("vlk pseudo-C").expect("a function").1;
        for defined in ["once(", "twice(", "far("] {
            assert!(!body.contains(defined), "{code}");
        }
    }
}

#[test]
fn an_instruction_without_its_address_is_named() {
    let source = "extern __thread int own; int thread(void) { return own; }";
    for target in [
        "x86_64-apple-macosx10.13",
        "arm64-apple-ios12",
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let target = format!("--target={target}");
        let flags = [target.as_str(), "-O1", "-Wno-incompatible-sysroot"];
        let Some(mut binary) = common::compiler::object("unresolved-address", &flags, source)
        else {
            continue;
        };
        let code = printed(
            &mut binary,
            if target.contains("apple") {
                "_thread"
            } else {
                "thread"
            },
        );
        assert!(
            code.contains("relocation not applied at")
                && code
                    .split_once("vlk pseudo-C")
                    .is_some_and(|(_, body)| body.contains("unresolved_own")),
            "{target}:\n{code}"
        );
    }
}

/// An object reserves no room for a common symbol: it says how many bytes the linker is to
/// give it, and ELF and Mach-O how they are aligned.
#[test]
fn common_symbols_have_memory_of_their_own() {
    const SOURCE: &str = "int (*table[4])(int); char odd[3]; double wide[5]; int defined = 7;
        int through(int x) { return table[1](x); }
        double reads(int i) { return wide[i] + odd[2] + defined; }";
    for target in [
        "x86_64-linux-gnu",
        "i386-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv64-linux-gnu",
        "mips-linux-gnu",
        "powerpc-linux-gnu",
        "powerpc64le-linux-gnu",
        "x86_64-apple-macosx11",
        "arm64-apple-macosx11",
        "i386-apple-macosx10.7",
        "x86_64-w64-windows-gnu",
        "i686-pc-windows-gnu",
    ] {
        let target_flag = format!("--target={target}");
        let mut flags = vec![&*target_flag, "-O2", "-fcommon", "-ffreestanding"];
        if target == "i386-apple-macosx10.7" {
            // Not through pointers that only the linker fills.
            flags.push("-static");
        }
        let mut binary = common::compiler::object("commons", &flags, SOURCE).expect("an object");
        let prefix = if underscored(target) { "_" } else { "" };
        let image = binary.image();
        let word = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
        let mut places = Vec::new();
        for (name, size, align) in [("table", 4 * word, word), ("odd", 3, 1), ("wide", 40, 8)] {
            let name = format!("{prefix}{name}");
            let place = image.data_symbols.iter().find(|(_, known)| **known == name);
            let (&place, _) = place.unwrap_or_else(|| panic!("{target}: no {name}"));
            // The 32-bit x86 ABI aligns a double to a word.
            let align = if target.starts_with("i386") {
                align.min(4)
            } else {
                align
            };
            assert_eq!(place % align, 0, "{target}: {name}");
            let section = image.section_at(place).expect("a section");
            assert!(
                place + size <= section.vaddr + section.size,
                "{target}: {name}"
            );
            assert_eq!(section.file_size, 0, "{target}: {name}");
            places.push((place, place + size));
        }
        places.sort_unstable();
        assert!(
            places.windows(2).all(|pair| pair[0].1 <= pair[1].0),
            "{target}: {places:x?}"
        );
        let code = body(&mut binary, &format!("{prefix}through"));
        assert!(code.contains("table"), "{target}\n{code}");
        let code = body(&mut binary, &format!("{prefix}reads"));
        for name in ["odd", "wide", "defined"] {
            assert!(code.contains(name), "{target}: no {name} in\n{code}");
        }
    }
}
