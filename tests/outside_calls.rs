use crate::common;

/// A direct call in an object file to a function another module defines is named by
/// its relocation's symbol, on each architecture whose calls carry one, and so is a
/// jump to one that ends a function. An architecture
/// the compiler on PATH has no target for is skipped.
#[test]
fn object_calls_to_outside_functions_are_named() {
    let source = "int sink(int);\nint other(int, int);\n\
         int twice(int x) { return sink(x + 1) + other(x, 2); }\n\
         int last(int x) { return other(x, 3); }\n";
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
        let target_flag = format!("--target={target}");
        let mut all = vec![target_flag.as_str(), "-O1"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("outside-calls", &all, source) else {
            continue;
        };
        let address = binary.find("twice").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        // Each call passes the registers set before it, or on i386 the
        // words stored where the stack pointer is at the call.
        assert!(code.contains(" + 1)"), "{target} {flags:?}:\n{code}");
        assert!(code.contains(", 2)"), "{target} {flags:?}:\n{code}");
        assert!(code.contains("sink"), "{target} {flags:?}:\n{code}");
        assert!(code.contains("other"), "{target} {flags:?}:\n{code}");
        assert!(!code.contains("sub_"), "{target} {flags:?}:\n{code}");
        // A call the function ends with is a jump to the other function.
        let address = binary.find("last").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("other("), "{target} {flags:?}:\n{code}");
        assert!(!code.contains("vlk_dynamic"), "{target} {flags:?}:\n{code}");
    }
}

/// Without linkage stubs the code loads the address of a function from the table
/// and calls it; the name of the table's entry comes from its relocation. Data
/// reached the same way stays data.
#[test]
fn object_calls_through_the_table_are_named() {
    let source = "long release(long *);\nextern long counter;\n\
         long clean(long *p) { counter += 1; if (*p != 5) { release(p); return 0; } return p[1]; }\n\
         long last(long *p) { return release(p + 1); }\n";
    for (target, optimization) in [
        "x86_64-linux-gnu",
        "i386-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv32-linux-gnu",
        "riscv64-linux-gnu",
    ]
    .into_iter()
    .flat_map(|target| ["-O0", "-O2"].map(|optimization| (target, optimization)))
    {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), optimization, "-fPIC", "-fno-plt"];
        let Some(mut binary) = common::compiler::object("outside-table", &flags, source) else {
            continue;
        };
        for name in ["clean", "last"] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let body = &code[code.find(&format!("{name}(")).unwrap()..];
            assert!(
                body.contains("release("),
                "{target} {optimization}:\n{code}"
            );
            assert!(
                !body.contains("release()"),
                "{target} {optimization}:\n{code}"
            );
            assert!(
                !body.contains("&release"),
                "{target} {optimization}:\n{code}"
            );
            assert!(
                name != "clean" || body.contains("counter"),
                "{target} {optimization}:\n{code}"
            );
        }
    }
}

/// A reference in an object file to data, the object's own or another module's, is
/// named by its symbol: the address its relocation puts in the instruction, or in a
/// word the instruction loads, is the symbol's place. Position-dependent code holds
/// the address itself; MIPS also reaches small data from gp. Position-independent
/// code reaches the data through the table of addresses a linker builds, or from
/// where the code is.
#[test]
fn object_references_to_data_are_named() {
    for declaration in ["extern int counter;", "int counter;"] {
        let source =
            format!("{declaration}\nint bump(int x) {{ counter += x; return counter; }}\n");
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
            let target_flag = format!("--target={target}");
            let mut all = vec![target_flag.as_str(), "-O1", pic];
            all.extend(flags);
            let Some(mut binary) = common::compiler::object("outside-data", &all, &source) else {
                continue;
            };
            let address = binary.find("bump").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let body = &code[code.find("bump(").unwrap()..];
            assert!(
                body.contains("counter = "),
                "{target} {flags:?} {pic}:\n{code}"
            );
            assert!(
                !body.contains("*(uint32_t *)"),
                "{target} {flags:?} {pic}:\n{code}"
            );
        }
    }
}

/// 32-bit ARM code that adds the distance of a symbol's entry to the table's own
/// address reads the entry, not the words the two distances are kept in.
#[test]
fn arm_code_reaches_data_from_the_start_of_the_table() {
    let assembly = ".arm\n.p2align 2\n.globl bump\n.type bump,%function\nbump:\n\
         ldr r3, .Lwords\n.Lhere: add r3, pc, r3\nldr r2, .Lwords+4\n\
         ldr r3, [r3, r2]\nldr r2, [r3]\nadd r0, r2, r0\nstr r0, [r3]\nbx lr\n\
         .Lwords: .word _GLOBAL_OFFSET_TABLE_-(.Lhere+8)\n.word counter(GOT)\n\
         .size bump, .-bump\n";
    let mut binary = common::compiler::assembled("outside-base", "armv7-linux-gnueabihf", assembly);
    let address = binary.find("bump").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    let body = &code[code.find("bump(").unwrap()..];
    assert!(body.contains("counter = "), "{code}");
    assert!(!body.contains("*(uint32_t *)"), "{code}");
}

/// A structure too large for registers comes back through an address `AArch64` passes in a
/// register of its own, which no declaration tells of here.
#[test]
fn the_result_address_of_an_undeclared_function_is_passed() {
    let source = "struct four { long part[4]; };\nstruct four make(int);\n\
         long sum(int x) { return make(x).part[1] + make(x + 1).part[2]; }\n\
         struct four pass(int x) { return make(x + 3); }\n";
    for level in ["-O0", "-O2"] {
        let flags = ["--target=aarch64-linux-gnu", level];
        let Some(mut binary) = common::compiler::object("outside-result", &flags, source) else {
            return;
        };
        for (name, calls) in [("sum", 2), ("pass", 1)] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let passed = code
                .lines()
                .filter(|line| line.contains("make(") && line.contains("result address"))
                .filter(|line| line.contains(", "));
            assert_eq!(passed.count(), calls, "{level}: {code}");
        }
    }
}

/// i386 code pushes a register nothing set only to make room on the stack.
#[test]
fn a_register_pushed_to_make_room_is_no_argument() {
    let source = "int after(int (*f)(void)) { return f() + 1; }\n";
    let flags = ["--target=i386-linux-gnu", "-O0"];
    let Some(mut binary) = common::compiler::object("outside-room", &flags, source) else {
        return;
    };
    let address = binary.find("after").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains(")() + 1;") || code.contains(")();"), "{code}");
}

/// A call through a variable passes what the function takes that the variable holds as the
/// program starts, where the code leaves the arguments in place.
#[test]
fn a_call_through_a_variable_hands_on_what_its_first_function_takes() {
    let path = common::fixtures_dir().join("shared_pointers_x64.so");
    let mut binary = vlk::service::Binary::open(&path).unwrap();
    let address = binary.find("use_ptr").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains(")(a0)"), "{code}");
    assert!(!code.contains("unknown call arguments"), "{code}");
}
