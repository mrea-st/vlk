use crate::common;

use std::process::Command;

use vlk::service::Binary;

/// A direct call in an object file to a function another module defines is named by
/// its relocation's symbol, on each architecture whose calls carry one, and so is a
/// jump to one that ends a function. An architecture
/// the compiler on PATH has no target for is skipped.
#[test]
fn object_calls_to_outside_functions_are_named() {
    let scratch = common::root().join("target/outside-calls");
    std::fs::create_dir_all(&scratch).unwrap();
    let source = scratch.join("outside.c");
    std::fs::write(
        &source,
        "int sink(int);\nint other(int, int);\n\
         int twice(int x) { return sink(x + 1) + other(x, 2); }\n\
         int last(int x) { return other(x, 3); }\n",
    )
    .unwrap();
    let mut checked = 0;
    const MIPS: &[&str] = &["-fno-pic", "-mno-abicalls"];
    for (target, flags) in [
        ("x86_64-linux-gnu", &[][..]),
        ("i386-linux-gnu", &[]),
        ("armv7-linux-gnueabihf", &[]),
        ("aarch64-linux-gnu", &[]),
        ("riscv32-linux-gnu", &[]),
        ("riscv64-linux-gnu", &[]),
        ("mipsel-linux-gnu", MIPS),
        ("mips-linux-gnu", MIPS),
        ("mips64el-linux-gnuabi64", MIPS),
        ("powerpc-linux-gnu", &["-fno-pic"]),
        ("powerpc-linux-gnu", &["-fPIC"]),
        ("powerpc64le-linux-gnu", &["-fno-pic"]),
        ("powerpc64le-linux-gnu", &["-fPIC"]),
    ] {
        let object = scratch.join(format!("outside.{target}{}.o", flags.concat()));
        let compiled = Command::new("clang")
            .arg(format!("--target={target}"))
            .args(["-O1", "-c"])
            .args(flags)
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .output();
        if !compiled.is_ok_and(|output| output.status.success()) {
            vlk_base::skip_test(format!("{target}: no compiler for the target on PATH"));
            continue;
        }
        let mut binary = Binary::open(&object).unwrap();
        let address = binary.find("twice").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        // Each call passes the registers set before it, or on i386 the
        // words stored where the stack pointer is at the call.
        assert!(code.contains(" + 1)"), "{target} {flags:?}:\n{code}");
        assert!(code.contains(", 2)"), "{target} {flags:?}:\n{code}");
        assert!(code.contains("sink"), "{target} {flags:?}:\n{code}");
        assert!(code.contains("other"), "{target} {flags:?}:\n{code}");
        assert!(!code.contains("sub_"), "{target} {flags:?}:\n{code}");
        // A call the function ends with is a jump to the other function.
        let address = binary.find("last").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("other("), "{target} {flags:?}:\n{code}");
        assert!(!code.contains("vlk_dynamic"), "{target} {flags:?}:\n{code}");
        checked += 1;
    }
    eprintln!("checked {checked} objects");
}

/// A reference in an object file to data, the object's own or another module's, is
/// named by its symbol: the address its relocation puts in the instruction, or in a
/// word the instruction loads, is the symbol's place. Position-dependent code holds
/// the address itself; MIPS also reaches small data from gp. Position-independent
/// code reaches the data through the table of addresses a linker builds, or from
/// where the code is.
#[test]
fn object_references_to_data_are_named() {
    let scratch = common::root().join("target/outside-data");
    std::fs::create_dir_all(&scratch).unwrap();
    let mut checked = 0;
    for (defined, declaration) in [(false, "extern int counter;"), (true, "int counter;")] {
        let source = scratch.join(format!("data.{defined}.c"));
        std::fs::write(
            &source,
            format!("{declaration}\nint bump(int x) {{ counter += x; return counter; }}\n"),
        )
        .unwrap();
        for (target, flags, pic) in [
            ("x86_64-linux-gnu", &[][..]),
            ("i386-linux-gnu", &[]),
            ("armv7-linux-gnueabihf", &[]),
            ("armv7-linux-gnueabihf", &["-mthumb"]),
            ("aarch64-linux-gnu", &[]),
            ("riscv32-linux-gnu", &[]),
            ("riscv64-linux-gnu", &[]),
            ("powerpc-linux-gnu", &[]),
            ("powerpc64le-linux-gnu", &[]),
            ("mipsel-linux-gnu", &["-mno-abicalls", "-G", "0"]),
            ("mipsel-linux-gnu", &["-mno-abicalls", "-G", "8"]),
            ("mips64el-linux-gnuabi64", &["-mno-abicalls", "-G", "8"]),
        ]
        .into_iter()
        .flat_map(|(target, flags)| ["-fno-pic", "-fPIC"].map(|pic| (target, flags, pic)))
        {
            // MIPS position-independent code calls through its own table.
            if pic == "-fPIC" && target.starts_with("mips") {
                continue;
            }
            let object = scratch.join(format!("data.{defined}.{target}.{}{pic}.o", flags.join("")));
            let compiled = Command::new("clang")
                .arg(format!("--target={target}"))
                .args(["-O1", pic, "-c"])
                .args(flags)
                .arg(&source)
                .arg("-o")
                .arg(&object)
                .output();
            if !compiled.is_ok_and(|output| output.status.success()) {
                vlk_base::skip_test(format!("{target}: no compiler for the target on PATH"));
                continue;
            }
            let mut binary = Binary::open(&object).unwrap();
            let address = binary.find("bump").unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            let body = &code[code.find("bump(").unwrap()..];
            assert!(
                body.contains("counter = "),
                "{target} {flags:?} {pic}:\n{code}"
            );
            assert!(
                !body.contains("*(uint32_t *)"),
                "{target} {flags:?} {pic}:\n{code}"
            );
            checked += 1;
        }
    }
    eprintln!("checked {checked} objects");
}
