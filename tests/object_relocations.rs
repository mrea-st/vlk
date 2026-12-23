//! An object leaves the targets of its calls and the addresses its code takes to relocations.
//! Each is printed as what its relocation names, or named as unresolved.

use crate::common;

use common::printed;
use vlk::loader::Pointer;

/// The function `name` as printed, without what comes before it.
fn body(binary: &mut vlk::service::Binary, name: &str) -> String {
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
