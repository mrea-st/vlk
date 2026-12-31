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

const SWITCH_OVER_CALLS: &str = "int away(int);\n\
     int pick(unsigned n) { switch (n) {\n\
     case 0: return 11; case 1: return away(5); case 2: return 77; case 3: return away(9) + 1;\n\
     case 4: return 2; case 5: return away(15); case 6: return 19; } return -1; }\n";

/// The register a jump through a table went through still holds the address of the case,
/// which no program passes on.
#[test]
fn the_address_of_a_case_is_no_argument() {
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv32-linux-gnu",
        "riscv64-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O1", "-fno-pic"];
        let Some(mut binary) = common::compiler::object("case-calls", &flags, SWITCH_OVER_CALLS)
        else {
            continue;
        };
        let address = binary.find("pick").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        for call in ["away(5)", "away(9)"] {
            assert!(code.contains(call), "{target}: {call}\n{code}");
        }
    }
}

/// Where the stack is in a case is known once the jump through the table is.
#[test]
fn calls_in_a_case_pass_their_words_on_the_stack() {
    for flags in [
        &["--target=i386-linux-gnu", "-O1", "-fno-pic"][..],
        &["--target=i386-linux-gnu", "-O1", "-fpic"],
        &["--target=i386-linux-gnu", "-O0", "-fno-pic"],
    ] {
        let Some(mut binary) = common::compiler::object("case-stack", flags, SWITCH_OVER_CALLS)
        else {
            continue;
        };
        let address = binary.find("pick").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("away(9)"), "{flags:?}:\n{code}");
        assert!(
            !code.contains("unknown call arguments"),
            "{flags:?}:\n{code}"
        );
    }
}

/// The address a pointer is compared with is that of an object also where the machine has
/// no instruction for the comparison and computes its result.
#[test]
fn an_address_in_a_computed_comparison_is_named() {
    let source = "int tab[8];\nint f(void) { return 1; }\n\
         int is(int *p) { return p == &tab[3]; }\n\
         int *unless(int x) { return x ? 0 : &tab[4]; }\n\
         int same(int (*p)(void)) { return p == f; }\n";
    const MIPS: &[&str] = &["-mno-abicalls"];
    for (target, flags) in [
        ("riscv64-linux-gnu", &[][..]),
        ("riscv32-linux-gnu", &[]),
        ("mips64el-linux-gnuabi64", MIPS),
        ("mipsel-linux-gnu", MIPS),
        ("powerpc64le-linux-gnu", &[]),
        ("armv7-linux-gnueabihf", &[]),
    ] {
        let target_flag = format!("--target={target}");
        let mut all = vec![target_flag.as_str(), "-O2", "-fno-pic"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("computed-comparison", &all, source) else {
            continue;
        };
        for (function, expected) in [
            ("is", &["== (uintptr_t)(tab + 12)"][..]),
            ("unless", &["(uintptr_t)(tab + 16)"]),
            ("same", &["== (uintptr_t)f"]),
        ] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            for named in expected {
                assert!(code.contains(named), "{target}: {named}\n{code}");
            }
        }
    }
}

/// Nothing lies at the end of the last object of a section, or something of another section.
#[test]
fn the_end_of_an_array_is_written_by_the_array() {
    let source = "int tab[8];\nint *last(void) { return tab + 8; }\n";
    for target in [
        "x86_64-linux-gnu",
        "riscv64-linux-gnu",
        "armv7-linux-gnueabihf",
        "arm64-apple-macos",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O1", "-fno-pic"];
        let Some(mut binary) = common::compiler::object("array-end", &flags, source) else {
            continue;
        };
        let address = binary.find("last").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(
            code.contains("tab + 32") && !code.contains("g_"),
            "{target}:\n{code}"
        );
    }
}

/// What one call leaves open of the places of integers and floats, another call or the
/// registers written for it tell.
#[test]
fn floats_and_integers_of_undeclared_functions_keep_their_places() {
    let source = "int mix(int, double);\ndouble plot(double, double, double);\n\
         int one(void) { return mix(3, 4.0); }\n\
         int two(int k, double x) { return mix(k, x + 1); }\n\
         double three(double x) { return plot(1.0, x, x) + 2; }\n";
    for target in [
        "powerpc64le-linux-gnu",
        "mips64el-linux-gnuabi64",
        "x86_64-w64-mingw32",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2"];
        let Some(mut binary) = common::compiler::object("places", &flags, source) else {
            continue;
        };
        for (function, call) in [
            ("one", "mix(3, 4.0)"),
            ("two", "mix(a0, a1 + 1.0)"),
            ("three", "plot(1.0, a0, a0)"),
        ] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(call), "{target}: {call}\n{code}");
        }
    }
}

/// Once floats have taken the places of integers, the next argument is on the stack.
#[test]
fn arguments_after_the_floats_of_undeclared_functions_come_from_the_stack() {
    let source = "double plot(double, double, double);\n\
         int six(double, double, double, double, double, double);\n\
         int five(float, float, float, float, float);\n\
         double three(double x) { return plot(1.0, x, x) + 2; }\n\
         int most(double x) { return six(x, 1, 2, 3, 4, x) + 1; }\n\
         int single(float x) { return five(x, 1, 2, 3, x) + 1; }\n";
    const FOUR: &str = "0x4010000000000000, ";
    for (target, calls) in [
        (
            "mips-linux-gnu",
            &[
                ("three", "plot(1.0, a0, "),
                ("single", ", 0x40000000, 0x40400000, "),
            ][..],
        ),
        ("x86_64-w64-mingw32", &[("most", FOUR)]),
    ] {
        for level in ["-O0", "-O2"] {
            let flag = format!("--target={target}");
            let flags = [flag.as_str(), level];
            let Some(mut binary) = common::compiler::object("float-places", &flags, source) else {
                continue;
            };
            for (function, call) in calls {
                let address = binary.find(function).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
                assert!(code.contains(call), "{target} {level}: {call}\n{code}");
            }
        }
    }
}

/// A chain of known functions that ends in one without a float returns none, however long,
/// so that the next call, through a pointer, passes none.
#[test]
fn a_call_through_a_pointer_passes_no_float_after_a_known_function() {
    let source = "struct file { long (*write)(void *, long); }; long total, far(long);\n\
        #define FAR __attribute__((noinline)) long\n\
        FAR last(long n) { total += n; return n * n + 5; }\n\
        FAR second(long n) { return last(n + 1) * 3; }\n\
        FAR first(long n) { return second(n * 7) + 2; }\n\
        FAR wraps(long n) { far(n + 1); return total++; }\n\
        long known(struct file *f, long n) { first(n); return f->write(f, 3) + 1; }\n\
        long unknown(struct file *f, long n) { wraps(n); return f->write(f, 3) + 1; }\n";
    const NOTE: &str = "/* unknown call arguments */ ";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2"];
        let Some(mut binary) = common::compiler::object("known-result", &flags, source) else {
            continue;
        };
        for (function, noted) in [("known", false), ("unknown", true)] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert_eq!(code.contains(NOTE), noted, "{target} {function}:\n{code}");
        }
    }
}

/// A structure of an integer and a float comes back in a register of either kind, and the
/// float may go straight on to the next call.
#[test]
fn a_float_returned_beside_an_integer_is_not_lost_without_a_note() {
    let source = "struct both { long n; double d; };\n\
        __attribute__((noinline)) struct both make(long n) {\n\
        struct both b = {n * 3, (double)n / 7}; return b; }\n\
        __attribute__((noinline)) long whole(long n) { return n * n + 5; }\n\
        struct both far(long);\n\
        long take_own(long, double); long take_far(long, double); long take_int(long);\n\
        long own(long n) { struct both b = make(n); return take_own(b.n, b.d) + 1; }\n\
        long away(long n) { struct both b = far(n); return take_far(b.n, b.d) + 1; }\n\
        long only(long n) { return take_int(whole(n)) + 1; }\n";
    const NOTE: &str = "/* unknown call arguments */ ";
    for (target, abi) in [
        ("x86_64-linux-gnu", &[][..]),
        ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
        ("aarch64-linux-gnu", &[]),
    ] {
        let flag = format!("--target={target}");
        let flags = [&[flag.as_str(), "-O2"], abi].concat();
        let Some(mut binary) = common::compiler::object("mixed-result", &flags, source) else {
            continue;
        };
        let mut code = |function: &str| {
            let address = binary.find(function).unwrap().addr;
            binary.decompile(address, None).unwrap()
        };
        for (function, call) in [("own", "take_own("), ("away", "take_far(")] {
            let code = code(function);
            assert!(code.contains(&format!("{NOTE}{call}")), "{target}:\n{code}");
        }
        // The code of the callee shows that it returns no float.
        if target.starts_with("x86_64") {
            let code = code("only");
            assert!(!code.contains(NOTE), "{target}:\n{code}");
        }
    }
}

/// A list handed on by value, copied through vector registers that pass no float.
#[test]
fn a_list_copied_for_a_call_keeps_the_saved_registers() {
    let source = "int read_list(int, __builtin_va_list);\n\
        int both(int n, ...) { __builtin_va_list a, b; __builtin_va_start(a, n);\n\
        __builtin_va_copy(b, a); int s = read_list(n, a);\n\
        return s - read_list(n + 1, b); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for level in ["-O0", "-O2"] {
            let flag = format!("--target={target}");
            let flags = [flag.as_str(), level];
            let Some(mut binary) = common::compiler::object("handed-list", &flags, source) else {
                continue;
            };
            let both = binary.find("both").unwrap().addr;
            let code = binary.decompile(both, None).unwrap();
            assert!(code.contains("va_start("), "{target} {level}:\n{code}");
            assert!(
                !code.contains("on entry */\n    uint64_t v"),
                "{target} {level}:\n{code}"
            );
        }
    }
}

/// An argument of 64 bits goes on the stack and may leave edx unused: the name tells the
/// bytes of all arguments, the call how many of them the function removes.
#[test]
fn a_fastcall_function_takes_wide_arguments_from_the_stack() {
    let source = r#"
        extern __attribute__((fastcall)) int wide(long long);
        extern __attribute__((fastcall)) int four(int, int, int, int);
        int only(int x) { return wide(0x500000006LL) + x; }
        int narrow(int x) { return four(x, 9, 8, 7) + 1; }
        __asm__(".globl _mixed\n.def _mixed; .scl 2; .type 32; .endef\n_mixed:\n"
                "subl $12, %esp\nmovl $1, %ecx\nmovl 16(%esp), %eax\n"
                "movl $6, (%esp)\nmovl $5, 4(%esp)\nmovl %eax, 8(%esp)\n"
                "calll @away@16\nsubl $12, %esp\naddl $1, %eax\naddl $12, %esp\nretl\n"
                ".globl _framed\n.def _framed; .scl 2; .type 32; .endef\n_framed:\n"
                "pushl %ebp\nmovl %esp, %ebp\nsubl $12, %esp\nmovl 8(%ebp), %eax\n"
                "movl %eax, 8(%esp)\nmovl $6, (%esp)\nmovl $5, 4(%esp)\nmovl $1, %ecx\n"
                "calll @away@16\nsubl $12, %esp\naddl $1, %eax\nleave\nretl\n");
    "#;
    let flags = ["--target=i386-w64-mingw32", "-O2"];
    let Some(mut binary) = common::compiler::object("fastcall-wide", &flags, source) else {
        return;
    };
    for (function, expected) in [
        ("only", &["wide(6, 5)", "+ a0"][..]),
        ("narrow", &["four(a0, 9, 8, 7)"]),
        ("mixed", &["away(1, 6, 5, a0)"]),
        ("framed", &["away(1, 6, 5, a0)"]),
    ] {
        let address = binary.find(function).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        for part in expected {
            assert!(code.contains(part), "{function}: {part}\n{code}");
        }
    }
}

const STRUCTURE: &str = "struct six { int a[6]; };\n\
    __attribute__((noinline)) int ends(struct six b) { return b.a[0] + b.a[5]; }\n\
    int make(int x) { struct six b = {{x, 2, 3, 4, 5, 6}}; return ends(b); }\n";

/// Nothing but a structure is on the stack where registers are left, up to the last
/// member read, whatever its place in a word.
#[test]
fn a_structure_on_the_stack_reaches_to_the_last_member_read() {
    let flags = ["--target=x86_64-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("stack-structure", &flags, STRUCTURE) else {
        return;
    };
    let ends = binary.find("ends").unwrap().addr;
    let code = binary.decompile(ends, None).unwrap();
    assert!(code.contains("(uint8_t *)&a0 + 0x14"), "{code}");
    assert!(!code.contains("vlk_entry_stack_pointer"), "{code}");
    let make = binary.find("make").unwrap().addr;
    let code = binary.decompile(make, None).unwrap();
    assert!(code.contains("= 6;"), "{code}");
}

/// A list copied before it is read leaves reads of the registers the function saved.
#[test]
fn a_copied_list_keeps_the_saved_registers_it_reads() {
    let source = "int both(int n, ...) { __builtin_va_list a, b; __builtin_va_start(a, n);\n\
        __builtin_va_copy(b, a); int s = __builtin_va_arg(a, int);\n\
        return s + __builtin_va_arg(b, int); }\n";
    let flags = ["--target=x86_64-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("copied-list", &flags, source) else {
        return;
    };
    let both = binary.find("both").unwrap().addr;
    let code = binary.decompile(both, None).unwrap();
    let reads = code.matches("va_arg(").count();
    assert!(!code.contains("va_start(") || reads == 2, "{code}");
}

#[test]
fn a_structure_a_function_is_declared_to_take_is_passed_as_one() {
    for (target, passed) in [
        ("x86_64-linux-gnu", "ends(*(struct six *)"),
        ("aarch64-linux-gnu", "ends(*(struct six *)"),
        ("riscv64-linux-gnu", "ends(*(struct six *)"),
        ("powerpc64le-linux-gnu", "ends((struct six){"),
        ("x86_64-w64-mingw32", "ends(*(struct six *)"),
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("declared-structure", &flags, STRUCTURE)
        else {
            continue;
        };
        let make = binary.find("make").unwrap().addr;
        let code = binary.decompile(make, None).unwrap();
        assert!(code.contains(passed), "{target}:\n{code}");
    }
}

/// A type that needs more alignment than a word is not named for memory that is read by words.
#[test]
fn an_argument_read_by_words_is_not_said_to_be_aligned_further() {
    let source = "typedef float four __attribute__((vector_size(16)));\n\
        typedef long long loose __attribute__((vector_size(16), aligned(8)));\n\
        struct held { four v; };\n\
        struct beside { four v; float x; };\n\
        struct lower { loose v; long long x; };\n\
        struct raised { _Alignas(16) long long a; long long b, c; };\n\
        extern float held(struct held), beside(struct beside);\n\
        extern long long lower(struct lower), raised(struct raised);\n\
        extern loose sum(loose, loose);\n\
        float of_held(const char *p) { struct held s; __builtin_memcpy(&s, p, sizeof s);\n\
            return held(s) + 1; }\n\
        float of_beside(const char *p) { struct beside s; __builtin_memcpy(&s, p, sizeof s);\n\
            return beside(s) + 1; }\n\
        long long of_lower(const long long *p) { return lower(*(const struct lower *)p) + 1; }\n\
        long long of_raised(const char *p) { struct raised s; __builtin_memcpy(&s, p, sizeof s);\n\
            return raised(s) + 1; }\n\
        loose of_sum(const long long *p) {\n\
            return sum(*(const loose *)p, *(const loose *)(p + 3)) + 1; }\n\
        float held(struct held s) { return s.v[0] + s.v[3]; }\n\
        float beside(struct beside s) { return s.v[0] + s.x; }\n\
        long long lower(struct lower s) { return s.v[0] + s.x; }\n\
        long long raised(struct raised s) { return s.a + s.c; }\n\
        loose sum(loose a, loose b) { return a * 3 + b; }\n";
    let flags = [
        "--target=x86_64-linux-gnu",
        "-O2",
        "-g",
        "-fno-inline",
        "-ffreestanding",
    ];
    let Some(mut binary) = common::compiler::object("words-of-aligned", &flags, source) else {
        return;
    };
    for name in ["of_held", "of_beside", "of_lower", "of_raised", "of_sum"] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let body = code.rsplit_once("pseudo-C").unwrap().1;
        for whole in ["*(struct", "*(vlk_vector"] {
            assert!(!body.contains(whole), "{name}\n{code}");
        }
    }
}

#[test]
fn a_part_of_an_address_is_computed_from_the_address() {
    let source = "extern int data[];\n\
        unsigned page(void) { return (unsigned)((unsigned long long)(__UINTPTR_TYPE__)&data[1] >> 12); }\n\
        int low(void) { return (unsigned char)(__UINTPTR_TYPE__)&data; }\n";
    for target in [
        "x86_64-linux-gnu",
        "i386-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv64-linux-gnu",
        "powerpc64le-linux-gnu",
        "powerpc-linux-gnu",
        "arm64-apple-macos",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-fPIC"];
        let Some(mut binary) = common::compiler::object("address-part", &flags, source) else {
            continue;
        };
        for (name, part) in [("page", ">> 12"), ("low", "& 0xff")] {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            let body = code.split_once('{').unwrap().1;
            assert!(
                body.contains("data") && body.contains(part),
                "{target}:\n{code}"
            );
        }
    }
}

#[test]
fn a_mangled_name_declares_the_parameters_the_code_does_not_read() {
    let source = "int first(int a, char *p, long c) { return a; }\n\
        __attribute__((noinline)) static int hidden(int a, int b) { return a * 7; }\n\
        int use(int x) { return hidden(x, 4); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "arm64-apple-macos"] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-xc++"];
        let Some(mut binary) = common::compiler::object("unread-parameters", &flags, source) else {
            continue;
        };
        let mut parameters = |name: &str| {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            let signature = code.lines().find(|line| line.ends_with('{')).unwrap();
            (signature.split(',').count(), code)
        };
        let (count, code) = parameters("first");
        assert_eq!(count, 3, "{target}:\n{code}");
        let (count, code) = parameters("hidden");
        assert_eq!(count, 1, "{target}:\n{code}");
    }
}

#[test]
fn a_frame_rounded_to_more_than_the_callers_keep_has_its_locals() {
    let source = "extern void take(int *);\n\
        int al(int x) { int t[4] __attribute__((aligned(32)));\n\
        t[0] = x; t[1] = x * 2; take(t); return t[0] + t[1]; }\n";
    for target in [
        "x86_64-linux-gnu",
        "i386-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv64-linux-gnu",
        "x86_64-w64-mingw32",
        "mips-linux-gnu",
        "mips64el-linux-gnuabi64",
        "powerpc-linux-gnu",
        "powerpc64le-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2"];
        let Some(mut binary) = common::compiler::object("rounded-frame", &flags, source) else {
            continue;
        };
        let addr = binary.find("al").unwrap().addr;
        let code = binary.decompile(addr, None).unwrap();
        assert!(code.contains("_Alignas(32)"), "{target}:\n{code}");
        assert!(
            !code.contains("vlk_entry_stack_pointer"),
            "{target}:\n{code}"
        );
    }
}

#[test]
fn the_address_of_a_list_the_function_still_reaches_is_an_argument() {
    let source = "void sink();\n\
        void list(int x, ...) { __builtin_va_list ap; __builtin_va_start(ap, x);\n\
        sink(&ap); __builtin_va_end(ap); }\n";
    let flags = ["--target=arm64-apple-macos", "-O0"];
    let Some(mut binary) = common::compiler::object("address-of-list", &flags, source) else {
        return;
    };
    let addr = binary.find("list").unwrap().addr;
    let code = binary.decompile(addr, None).unwrap();
    assert!(
        code.contains("/* unknown call arguments */ sink((uint64_t)&varargs);"),
        "{code}"
    );
}

#[test]
fn an_address_is_no_number_wherever_the_code_takes_its_bits() {
    let source = "extern int data[];\n\
        typedef __UINTPTR_TYPE__ word;\n\
        word and(word x) { return x & (word)&data[1]; }\n\
        word or(word x) { return x | (word)&data[1]; }\n\
        unsigned half(void) { return (unsigned short)(word)&data[1]; }\n\
        word up(void) { return (word)&data[1] << 5; }\n\
        unsigned mid(void) { return (word)&data[1] >> 3 & 31; }\n";
    for target in [
        "x86_64-linux-gnu",
        "i386-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv32-linux-gnu",
        "riscv64-linux-gnu",
        "mips-none-elf",
        "powerpc64le-linux-gnu",
        "powerpc-linux-gnu",
        "arm64-apple-macos",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2"];
        let Some(mut binary) = common::compiler::object("address-bits", &flags, source) else {
            continue;
        };
        for (name, parts) in [
            ("and", &["&"][..]),
            ("or", &["|"]),
            ("half", &["& 0xffff", ">> 16", ">> 48"]),
            ("up", &["<< 5"]),
            ("mid", &["& 0x1f", ">> 27", ">> 59"]),
        ] {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            let body = code.split_once('{').unwrap().1;
            assert!(
                ["(uintptr_t)(data", "(uintptr_t)data", "(uintptr_t)&"]
                    .iter()
                    .any(|address| body.contains(address))
                    && parts.iter().any(|part| body.contains(part)),
                "{target}:\n{code}"
            );
        }
    }
}

#[test]
fn a_parameter_left_in_place_is_an_argument_where_something_shows_it() {
    // By another call of the function, and by the name of the caller.
    let called = "int ext(int, int);\n\
        int f(int a, int b) { return ext(a + 1, b); }\n\
        int g(int a) { return ext(a, 5); }\n";
    let named = "extern \"C\" int ext(int, int);\n\
        int f(int a, int b) { return ext(a + 1, b); }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "riscv64-linux-gnu",
        "mips-linux-gnu",
        "mips64el-linux-gnuabi64",
        "powerpc64le-linux-gnu",
        "x86_64-w64-mingw32",
    ] {
        let flag = format!("--target={target}");
        for (source, language) in [(called, "-xc"), (named, "-xc++")] {
            let flags = [flag.as_str(), "-O2", language];
            let Some(mut binary) = common::compiler::object("left-in-place", &flags, source) else {
                continue;
            };
            let addr = binary.find("f").unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            assert!(
                code.contains("/* unknown call arguments */ ext(") && code.contains(", a1);"),
                "{target} {language}:\n{code}"
            );
        }
    }
}

#[test]
fn a_call_passes_each_register_unoptimized_code_sets_for_it() {
    let source = "void plot(double, int, int);\n\
        void f(int x) { plot(1.0, x, x); }\n\
        void h(int x, int y) { plot(1.0, x + 1, y); }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "riscv32-linux-gnu",
        "riscv64-linux-gnu",
        "mips-linux-gnu",
        "mips64el-linux-gnuabi64",
        "powerpc-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O0"];
        let Some(mut binary) = common::compiler::object("each-register", &flags, source) else {
            continue;
        };
        for name in ["f", "h"] {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            let call = code.lines().find(|line| line.contains("return")).unwrap();
            let passed = call.split_once("plot(").unwrap().1;
            assert_eq!(passed.split(',').count(), 3, "{target}:\n{code}");
            assert!(!passed.contains("0x3ff"), "{target}:\n{code}");
        }
    }
}

/// Under the PowerPC ELF v2 ABI the integer between two floats is in the second register. That
/// of a float may hold what the function reads for something else.
#[test]
fn an_integer_left_in_place_between_floats_is_passed_between_them() {
    let source = "double three(double, long, double);\n\
        double plot(double, int, int); double two(double, double);\n\
        __attribute__((noinline)) double f(double x, long k) { return three(x, k, 2.0); }\n\
        double g(double x) { return f(x, 9) + 1.0; }\n\
        double copied(int x) { return plot(1.0, x, x); }\n\
        double beside(int x, int y) { return plot(1.0, x + 1, y); }\n\
        double kept(double x, long k) { return two(x, 2.0) * k; }\n";
    let flags = ["--target=powerpc64le-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("between-floats", &flags, source) else {
        return;
    };
    for (name, call) in [
        ("f", "/* unknown call arguments */ three(a0, a1, 2.0)"),
        ("g", " f(a0, 9)"),
        ("copied", " plot(1.0, a0, a0)"),
        ("beside", " a1)"),
        ("kept", "/* unknown call arguments */ two(a0, 2.0)"),
    ] {
        let addr = binary.find(name).unwrap().addr;
        let code = binary.decompile(addr, None).unwrap();
        assert!(code.contains(call), "{code}");
    }
}

#[test]
fn an_index_into_a_table_is_as_wide_as_its_values() {
    let source = "static const char digits[] = \"0123456789abcdef\"; void sink(char *);\n\
        void hex(const unsigned long *p) { char b[16]; char *to = b + 16; unsigned long x = *p;\n\
        do { unsigned d = x & 15; x >>= 4; *--to = digits[d]; } while (x); sink(to); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O1", "-fno-unroll-loops", "-fPIC"];
        let Some(mut binary) = common::compiler::object("table-index", &flags, source) else {
            continue;
        };
        let addr = binary.find("hex").unwrap().addr;
        let code = binary.decompile(addr, None).unwrap();
        let index = code.lines().find(|line| line.contains("& 0xf;")).unwrap();
        assert!(index.contains("uint8_t"), "{target}:\n{code}");
    }
}

/// The calls of a function need not pass equally many arguments, and a float among them is
/// one in each.
#[test]
fn a_call_that_passes_more_integers_than_another_keeps_its_float() {
    let source = "int log_all();\n\
        int one(int a) { return log_all(a + 1, 2.5) + 1; }\n\
        int two(int a) { return log_all(a + 2, 7, 2.5) + 1; }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "riscv64-linux-gnu",
        "powerpc-linux-gnu",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-std=c89"];
        let Some(mut binary) = common::compiler::object("more-integers", &flags, source) else {
            continue;
        };
        let addr = binary.find("two").unwrap().addr;
        let code = binary.decompile(addr, None).unwrap();
        assert!(code.contains(", 7, 2.5e0)"), "{target}:\n{code}");
    }
}

/// The calls of a function without a prototype need not agree on which arguments are floats.
/// Each lists what its own code sets, wherever its convention puts that.
#[test]
fn calls_that_differ_in_where_a_float_goes_each_list_their_own_arguments() {
    let source = "int log_all(); int first();\n\
        int one(int a) { return log_all(a + 1, 2.5) + 1; }\n\
        int two(int a) { return log_all(a + 2, 7, 2.5) + 1; }\n\
        int three(int a, double x) { return log_all(a + 3, x * 2, 9) + 1; }\n\
        int integers(int a) { return first(a + 1, 7) + 1; }\n\
        int floats(double x) { return first(x + 1.0, 2.5) + 1; }\n";
    let by_position = [
        "2.5e0",
        ", 7, 2.5e0)",
        " + a1, 9)",
        ", 7)",
        " + 1.0, 2.5e0)",
    ];
    let apart = [
        "2.5e0",
        ", 7, 2.5e0)",
        ", 9, a1 + a1)",
        ", 7",
        " + 1.0, 2.5e0",
    ];
    let after_integers = [
        "2.5e0)",
        ", 7, 2.5e0)",
        " + a1, 9)",
        ", 7",
        " + 1.0, 2.5e0)",
    ];
    for (target, lists) in [
        ("x86_64-w64-mingw32", by_position),
        ("mips64el-linux-gnuabi64", by_position),
        ("mips64-linux-gnuabi64", by_position),
        ("powerpc64le-linux-gnu", by_position),
        ("armv7-linux-gnueabihf", apart),
        ("x86_64-linux-gnu", apart),
        ("mips-linux-gnu", after_integers),
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-std=c89"];
        let Some(mut binary) = common::compiler::object("differing-calls", &flags, source) else {
            continue;
        };
        let names = ["one", "two", "three", "integers", "floats"];
        for (name, list) in names.into_iter().zip(lists) {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            assert!(code.contains(list), "{target} {name}:\n{code}");
        }
    }
}

/// The PowerPC ELF v2 ABI passes a float no prototype names in both kinds of register.
#[test]
fn a_float_passed_in_two_registers_is_one_argument() {
    let source = "int log_all(int, ...);\n\
        int two(int a) { return log_all(a + 2, 7, 2.5) + 1; }\n\
        int both(int a) { return log_all(a + 2, 1.5, 2.5) + 1; }\n";
    let flags = ["--target=powerpc64le-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("doubled-float", &flags, source) else {
        return;
    };
    for (name, list) in [("two", ", 7, 2.5e0)"), ("both", ", 1.5e0, 2.5e0)")] {
        let addr = binary.find(name).unwrap().addr;
        let code = binary.decompile(addr, None).unwrap();
        assert!(code.contains(list), "{code}");
    }
}

/// The register after the last argument may pass a parameter the code only hands on. Another
/// call that leaves it changed shows that it passes nothing.
#[test]
fn a_call_that_leaves_the_next_register_untouched_is_noted() {
    let source = "int untold(int); int settled(int); int other(void);\n\
        int before(int a) { return untold(a + 1) + 1; }\n\
        int within(int a) { return settled(a + 1) + 1; }\n\
        int after(void) { return settled(other() + 2) + 1; }\n";
    // On ARM and 32-bit PowerPC that register may hold the second word of a result.
    for (target, settled) in [
        ("x86_64-linux-gnu", true),
        ("x86_64-w64-mingw32", true),
        ("armv7-linux-gnueabihf", false),
        ("aarch64-linux-gnu", true),
        ("riscv64-linux-gnu", true),
        ("mips-linux-gnu", true),
        ("powerpc-linux-gnu", false),
        ("powerpc64le-linux-gnu", true),
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2"];
        let Some(mut binary) = common::compiler::object("next-register", &flags, source) else {
            continue;
        };
        for (name, callee, open) in [
            ("before", "untold", true),
            ("within", "settled", !settled),
            ("after", "settled", false),
        ] {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            let note = code.contains(&format!("/* unknown call arguments */ {callee}("));
            assert_eq!(note, open, "{target} {name}:\n{code}");
        }
    }
}

/// A double no parameter names takes an even register and the next where the convention passes
/// it in integer ones, and the register left out before it passes nothing.
#[test]
fn a_double_in_two_registers_is_one_argument() {
    let source = "int log_all(int, ...); int text(const char *, ...);\n\
        int one(int a) { return log_all(a + 1, 2.5) + 1; }\n\
        int two(int a) { return log_all(a + 2, 7, 2.5) + 1; }\n\
        int three(int a, double x) { return log_all(a + 3, x * 2, 9) + 1; }\n\
        __attribute__((noinline)) int kept(int a, int b, double x) {\n\
            return log_all(a + 3, b, x * 2) + 1; }\n\
        int user(int a) { return kept(a, a * 3, 1.0); }\n\
        int wide(int a) { return log_all(a + 1, 7LL) + 1; }\n";
    let softfp = ["-mfloat-abi=softfp", "-mfpu=vfpv3-d16"];
    let soft_riscv = ["-march=rv32imac", "-mabi=ilp32"];
    for (target, options, variadic) in [
        ("armv7-linux-gnueabihf", &[][..], Some(true)),
        ("armv7-linux-gnueabi", &softfp, Some(false)),
        ("riscv32-linux-gnu", &[], Some(true)),
        ("mips-linux-gnu", &[], Some(false)),
        // Here run-time functions return the doubles in two integer registers.
        ("armv7-linux-gnueabi", &["-mfloat-abi=soft"], None),
        ("armebv7-linux-gnueabi", &["-mfloat-abi=soft"], None),
        ("riscv32-linux-gnu", &soft_riscv, None),
        ("mips-linux-gnu", &["-msoft-float"], None),
        ("mipsel-linux-gnu", &["-msoft-float"], None),
        ("powerpc-linux-gnu", &["-msoft-float"], None),
    ] {
        let flag = format!("--target={target}");
        let flags = [&[flag.as_str(), "-O2"], options].concat();
        let Some(mut binary) = common::compiler::object("paired-double", &flags, source) else {
            continue;
        };
        let mut code = |name: &str| {
            let addr = binary.find(name).unwrap().addr;
            binary.decompile(addr, None).unwrap()
        };
        for (name, end) in [("three", ", 9)"), ("kept", ")")] {
            let code = code(name);
            let call = code.split("log_all(").last().unwrap();
            let call = call.lines().next().unwrap();
            assert!(
                call.contains(end) && !call.contains(">> 32") && !call.contains(".bits"),
                "{flags:?} {name}:\n{code}"
            );
        }
        let Some(variadic) = variadic else {
            continue;
        };
        let one = code("one");
        assert!(one.contains(" + 1, 2.5e0"), "{target}:\n{one}");
        // The register left out may be a parameter.
        assert!(
            one.contains("/* unknown call arguments */ log_all("),
            "{target}:\n{one}"
        );
        // Only a function that takes further arguments finds a double there.
        assert_eq!(
            one.contains("log_all(uint32_t, ...);"),
            variadic,
            "{target}:\n{one}"
        );
        // Here nothing tells the bits from two integers where they were made in place.
        let two = code("two");
        let either = [", 7, 2.5e0)", ", 7, 0, 0x40040000", ", 7, 0x40040000, 0"];
        assert!(
            either.iter().any(|list| two.contains(list)),
            "{target}:\n{two}"
        );
        // Nor is there a number that these bits are.
        let wide = code("wide");
        assert!(
            wide.contains("/* unknown call arguments */ log_all("),
            "{target}:\n{wide}"
        );
    }
}

/// Win64 and the PowerPC ELF v2 ABI pass a float no prototype names in both kinds of register.
#[test]
fn a_float_copied_to_the_integer_register_of_its_position_is_one_argument() {
    let source = "int log_all(int, ...); int other(int, ...);\n\
        int one(int a) { return log_all(a + 1, 2.5) + 1; }\n\
        int three(int a, double x) { return log_all(a + 3, x * 2, 9) + 1; }\n\
        int last(int a, int b, double x) { return log_all(a + 3, b, x * 2) + 1; }\n\
        int first(int a, double *p) { return other(a, *p) + 1; }\n\
        int number(int a) { return other(a, 1.5) + 1; }\n";
    for target in ["x86_64-w64-mingw32", "powerpc64le-linux-gnu"] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2"];
        let Some(mut binary) = common::compiler::object("copied-float", &flags, source) else {
            continue;
        };
        for (name, list) in [
            ("one", ", 2.5e0"),
            ("three", " a1 + a1, 9"),
            ("last", ", a1, a2 + a2"),
            ("first", "other(a0, *"),
            ("number", "other(a0, 1.5e0"),
        ] {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            assert!(code.contains(list), "{target} {name}:\n{code}");
        }
    }
}

/// A double parameter in two registers is handed on in two others, past one left out: the
/// format tells so, and the note says where nothing does.
#[test]
fn a_double_handed_on_in_two_registers_is_what_the_format_asks_for() {
    let source = "int log_all(int, ...); int text(const char *, ...);\n\
        int one(double x) { return text(\"%f\\n\", x) + 1; }\n\
        int wide(long long x) { return text(\"%lld\\n\", x) + 1; }\n\
        int none(double x) { return log_all(3, x) + 1; }\n\
        int first(int a, double x) { return log_all(a, x) + 1; }\n";
    for flags in [
        &["--target=armv7-linux-gnueabi"][..],
        &[
            "--target=riscv32-linux-gnu",
            "-march=rv32imac",
            "-mabi=ilp32",
        ],
        &["--target=mips-linux-gnu", "-msoft-float"],
    ] {
        let flags = [flags, &["-O2"]].concat();
        let Some(mut binary) = common::compiler::object("handed-double", &flags, source) else {
            continue;
        };
        let mut call = |name: &str, callee: &str| {
            let addr = binary.find(name).unwrap().addr;
            let code = binary.decompile(addr, None).unwrap();
            let call = code.lines().rfind(|line| line.contains(callee));
            call.unwrap_or_else(|| panic!("{flags:?}:\n{code}"))
                .to_owned()
        };
        let one = call("one", "text(");
        assert!(
            one.contains("double value") && !one.contains("/*"),
            "{flags:?}: {one}"
        );
        let wide = call("wide", "text(");
        assert!(
            wide.contains("<< 32)") && !wide.contains("/*"),
            "{flags:?}: {wide}"
        );
        for name in ["none", "first"] {
            let call = call(name, "log_all(");
            assert!(
                call.contains("/* unknown call arguments */"),
                "{flags:?}: {call}"
            );
        }
    }
}

/// A register left out to align a value of two registers passes nothing, though the code left
/// the address there that it made the one of the format from.
#[test]
fn what_is_left_in_a_register_a_format_skips_is_no_argument() {
    let source = r#"#include <stdarg.h>
        long long wide;
        __attribute__((noinline)) int sink(const char *f, va_list ap) { return f[0] + va_arg(ap, int); }
        __attribute__((noinline, used)) int say(const char *fmt, ...) {
            va_list ap; va_start(ap, fmt); int r = sink(fmt, ap); va_end(ap); return r; }
        asm(".globl pair\n.type pair, @function\npair:\n mflr 0\n stwu 1, -16(1)\n stw 0, 20(1)\n"
            " lis 4, other@ha\n la 4, other@l(4)\n lis 5, wide@ha\n la 3, wide@l(5)\n"
            " lwz 6, 4(3)\n lwz 5, 0(3)\n addi 3, 4, -8\n crclr 6\n bl say\n addi 3, 3, 1\n"
            " lwz 0, 20(1)\n addi 1, 1, 16\n mtlr 0\n blr\n.size pair, .-pair\n"
            ".section .rodata.str,\"a\"\n.asciz \"%lld\\n\"\n.zero 2\nother: .asciz \"%lu\"\n.text");"#;
    let flags = ["--target=powerpc-linux-gnu", "-fno-pic", "-O1"];
    let Some(mut binary) = common::compiler::object("skipped-register", &flags, source) else {
        return;
    };
    let address = binary.find("pair").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("say(\"%lld\\n\", wide"), "{code}");
}

/// An integer result that the code reads is no float that is left for the next call, whose
/// arguments are all listed then. One that nothing reads may be, and is noted.
#[test]
fn a_call_after_one_whose_integer_result_is_read_passes_no_float() {
    let source = "struct out { void *to; const struct calls *calls; };\n\
        struct calls { int (*text)(void *, const char *, long); double (*level)(void *);\n\
        void (*take)(void *, double); int (*(*find)(void *))(void *, int); };\n\
        int found(struct out *o) { if (o->calls->text(o->to, \"a\", 1)) return 1;\n\
        return o->calls->find(o->to)(o->to, 3) + 1; }\n\
        int tested(struct out *o) { if (o->calls->text(o->to, \"a\", 1)) return 1;\n\
        if (o->calls->text(o->to, \"bc\", 2)) return 1; return 5 + o->calls->text(o->to, \"d\", 1); }\n\
        int passed(struct out *o) { o->calls->take(o->to, o->calls->level(o->to)); return 1; }\n\
        __attribute__((noinline)) double keep(double *from, double *to) {\n\
        double v = *from; *to = v; return v; }\n\
        int kept(struct out *o, double *from, double *to) {\n\
        o->calls->take(o->to, keep(from, to)); return 1; }\n";
    const NOTE: &str = "/* unknown call arguments */ ";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2"];
        let Some(mut binary) = common::compiler::object("read-result", &flags, source) else {
            continue;
        };
        for (function, noted) in [
            ("found", false),
            ("tested", false),
            ("passed", true),
            ("kept", true),
        ] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert_eq!(code.contains(NOTE), noted, "{target} {function}:\n{code}");
        }
    }
}

/// Paths that jump back to the end they share set what the call there passes, whether another
/// call passes less or as much, and so does code that looks at a value before it passes it. A
/// register that only the way out writes, or that other code reads too, is no argument.
#[test]
fn a_call_passes_what_every_path_sets_for_it() {
    let function = |name: &str, body: &str| {
        format!(
            ".globl {name}\n.type {name}, @function\n{name}:\n push %rax\n{body} pop %rcx\n ret\n\
             .size {name}, .-{name}\n"
        )
    };
    let shared = |before: &str, call: &str, set: &str| {
        format!(
            "{before} test %edi, %edi\n jne 2f\n jmp 3f\n1: {call} mov %rax, kept(%rip)\n\
             call other@PLT\n mov %rax, kept+8(%rip)\n jmp 4f\n\
             2: mov $1, %edi\n mov $2, %esi\n mov $5, %eax\n{set} jmp 1b\n\
             3: mov $3, %edi\n mov $4, %esi\n mov $6, %eax\n{set} jmp 1b\n4:\n"
        )
    };
    let look = " call look@PLT\n";
    let peek = " call peek@PLT\n";
    let branch = " cmpl $0, last(%rip)\n je 5f\n mov $9, %esi\n call both@PLT\n jmp 4f\n\
                  5: xor %edi, %edi\n call both@PLT\n";
    let assembly = [
        ".text\n",
        &function("one", " call other@PLT\n mov $7, %edi\n call look@PLT\n"),
        &function(
            "two",
            " call other@PLT\n mov $7, %edi\n mov $8, %esi\n call pair@PLT\n",
        ),
        &function("three", &shared("", look, " mov %eax, %edx\n")),
        &function("popped", &shared(" push %rax\n", peek, " pop %rdx\n")),
        &function(
            "stored",
            &shared("", peek, " mov %eax, %edx\n mov %edx, last(%rip)\n"),
        ),
        &function("equal", &shared("", branch, " mov %eax, %edx\n")),
        &function(
            "narrowed",
            " call other@PLT\n lea 1(%rax), %edx\n sub %ecx, %edx\n mov kept(%rip), %rsi\n\
             movslq %ecx, %rcx\n add %rcx, %rsi\n mov last(%rip), %edi\n call pair@PLT\n",
        ),
        ".comm last, 4, 4\n.comm kept, 24, 8\n.section .note.GNU-stack,\"\",@progbits\n",
    ]
    .concat();
    let mut binary =
        common::compiler::assembled("shared-end", "x86_64-unknown-linux-gnu", &assembly);
    for (name, import, count) in [
        ("one", "look(", 1),
        ("two", "pair(", 2),
        ("three", "look(", 3),
        ("popped", "peek(", 2),
        ("stored", "peek(", 2),
        ("equal", "both(", 3),
        ("narrowed", "pair(", 3),
    ] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let (_, call) = code.rsplit_once(import).unwrap();
        let (passed, _) = call.split_once(';').unwrap();
        assert_eq!(passed.split(", ").count(), count, "{name}:\n{code}");
    }
}

/// A register that holds the address a passed value is loaded from may be an argument or not:
/// the code is the same, so the call lists it with the note, and the double beside it as one.
#[test]
fn an_address_an_argument_is_loaded_from_is_noted() {
    let source = "struct node { struct node *next; long word; double level; };\n\
         extern double level; void plot(double); void count(long, struct node *);\n\
         void global(void) { plot(level); }\n\
         void member(struct node *a) { plot(a->next->level); }\n\
         void both(struct node *a) { count(a->next->word, a->next); }\n";
    const NOTE: &str = "/* unknown call arguments */ ";
    for (target, level) in [
        ("x86_64-linux-gnu", "-O2"),
        ("aarch64-linux-gnu", "-O2"),
        ("riscv64-linux-gnu", "-O0"),
        ("riscv64-linux-gnu", "-O2"),
    ] {
        let flags = [&*format!("--target={target}"), level, "-fPIC"];
        let Some(mut binary) = common::compiler::object("loaded-through", &flags, source) else {
            continue;
        };
        let mut check = |name: &str, import: &str| {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let at = code.rfind(import).unwrap();
            assert!(code[..at].ends_with(NOTE), "{target} {level}:\n{code}");
            assert!(
                !code.contains("extern uint64_t level"),
                "{target} {level}:\n{code}"
            );
            code
        };
        let code = check("global", "plot(");
        assert!(code.contains("level);"), "{target} {level}:\n{code}");
        check("member", "plot(");
        let code = check("both", "count(");
        assert_eq!(
            code.matches(", v1);").count(),
            1,
            "{target} {level}:\n{code}"
        );
    }
}

/// The calls of one function may each pass a double at a place of its own, after as many
/// integers as the call sets.
#[test]
fn a_double_is_one_wherever_its_call_passes_it() {
    let source = "int plot(); double level;\n\
         int second(int a) { return plot(a + 2, 7, level) + 1; }\n\
         int third(int a) { return plot(a + 3, 7, &level, level) + 1; }\n\
         int fourth(int a) { return plot(a + 4, 7, 8, 9, level) + 1; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let flags = [&*format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("own-places", &flags, source) else {
            continue;
        };
        for (name, passed) in [
            ("second", ", 7, level"),
            ("third", ", 7, ((uint8_t *)&level), level"),
            ("fourth", ", 7, 8, 9, level"),
        ] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(passed), "{target}:\n{code}");
        }
    }
}

/// An argument whose register the code also uses for something else is passed all the same,
/// where other calls through the same pointer show it or it is the only first argument.
#[test]
fn a_call_through_a_pointer_keeps_an_argument_used_elsewhere() {
    let source = "struct ops { int (*one)(long); int (*two)(long, long); }; struct ops *ops;\n\
        int (*hook)(long, long); extern long state; void note(long);\n\
        int sets(long a) { return hook(a + 1, 7) + 1; }\n\
        int tests(long *p) { long v = p[1]; if (v > 9) return 3; return hook(1, v) + 1; }\n\
        int first(long *p) { long v = p[2]; if (v > 9) return 3; return ops->one(v) + 1; }\n\
        int member(struct ops *o, long *p) { long v = p[1]; if (v == 4) return o->two(3, 8) + 2;\n\
        if (v > 9) return 3; return o->two(1, v) + 1; }\n";
    for (target, abi) in [
        ("x86_64-linux-gnu", &[][..]),
        ("aarch64-linux-gnu", &[]),
        ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
        ("armv7-linux-gnueabihf", &[]),
    ] {
        let flag = format!("--target={target}");
        let flags = [&[flag.as_str(), "-O2"], abi].concat();
        let Some(mut binary) = common::compiler::object("used-elsewhere", &flags, source) else {
            continue;
        };
        for (function, count) in [("sets", 2), ("tests", 2), ("first", 1), ("member", 2)] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let calls = arguments_through_pointers(&code);
            assert!(!calls.is_empty(), "{target}:\n{code}");
            // Nothing tells which functions of these call through one variable.
            let split = ["riscv", "arm"].iter().any(|isa| target.starts_with(isa));
            let told = !(split && function == "tests");
            assert!(
                calls.iter().all(|passed| *passed == count) || !told && code.contains("/* unknown"),
                "{target} {function}: {calls:?}\n{code}"
            );
        }
    }
}

/// What the code does with a value on a way that does not lead to the call says nothing of the
/// call.
#[test]
fn a_call_through_a_pointer_keeps_an_argument_used_instead_of_it() {
    let source = "struct io { int (*read)(struct io *, long, int, void *); };\n\
        struct channel { struct io *io; long bits; unsigned long bytes; struct io *other; };\n\
        void *clear(void *, int, unsigned long);\n\
        int instead(struct channel *c, long at, void *to) {\n\
        if (c->bits & 32 && c->io == c->other) { clear(to, 0, c->bytes); return 0; }\n\
        return c->io->read(c->io, at, 1, to); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let flags = [&*format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("used-instead", &flags, source) else {
            continue;
        };
        let address = binary.find("instead").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(", a1, 1, a2"), "{target}:\n{code}");
    }
}

/// A copy of a value that was tested for zero passes nothing where it is zero, and one that is
/// stored as well is passed with the note.
#[test]
fn a_call_through_a_pointer_tells_what_a_copy_or_a_store_leaves() {
    let copied = "pushq %rbp; pushq %rbx; movq %rdi, %rbx; subq $8, %rsp; movq (%rdi), %rax; \
        movq %rsi, %rdi; call *(%rax); movq %rax, %rbp; movl $40, %edi; call take; \
        movq %rax, %rsi; testq %rax, %rax; je 1f; movq %rbx, %rdi; movq %rbp, 8(%rax); \
        call add; 2: addq $8, %rsp; popq %rbx; popq %rbp; ret; \
        1: movq (%rbx), %rax; movq %rbp, %rdi; call *8(%rax); jmp 2b";
    let stored = "subq $8, %rsp; movq %rdi, %rax; leaq 1(%rdx), %rcx; movq %rcx, 16(%rsi); \
        movq %rcx, %rsi; movq %rsi, 24(%rdx); movl $1, %edi; call *%rax; addl $1, %eax; \
        addq $8, %rsp; ret";
    for (body, last, noted) in [(copied, 1, false), (stored, 2, true)] {
        let source =
            format!("__asm__(\".text; .globl f; .type f, @function; f: {body}; .size f, .-f\");\n");
        let flags = ["--target=x86_64-linux-gnu"];
        let Some(mut binary) = common::compiler::object("copy-or-store", &flags, &source) else {
            return;
        };
        let address = binary.find("f").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let calls = arguments_through_pointers(&code);
        assert_eq!(calls.last(), Some(&last), "{code}");
        assert_eq!(code.contains("/* unknown"), noted, "{code}");
    }
}

/// A value that the code has compared with another or stored through served for that, and is not
/// listed for a call after it. One tested for zero, one whose own computation is tested for an
/// overflow, or one also kept in memory is, with the note.
#[test]
fn a_value_used_up_before_a_call_through_a_pointer_is_no_argument() {
    let thumb = "push {r4, lr}; mov r4, r0; ldr r2, [r0, #8]; {body}; ldr r3, [r4]; movs r1, #1; \
        blx r3; adds r0, #1; 1: pop {r4, pc}";
    let x86 = "pushq %rbx; movq %rdi, %rbx; movq 16(%rdi), %rdx; {body}; movl $1, %esi; \
        movq %rbx, %rdi; call *(%rbx); addl $1, %eax; 1: popq %rbx; ret";
    let bodies = [
        (
            "ldr r3, [r0, #12]; cmp r2, r3; bne 1f",
            "movq 24(%rdi), %rax; cmpq %rax, %rdx; jne 1f",
            2,
        ),
        (
            "ldr r3, [r0, #12]; movs r1, #0; strb r1, [r3, r2]",
            "movq 24(%rdi), %rax; movb $0, (%rdx,%rax)",
            2,
        ),
        ("cbz r2, 1f", "testq %rdx, %rdx; je 1f", 3),
        (
            "ldr r3, [r0, #12]; subs r2, r2, r3; blo 1f",
            "movq 24(%rdi), %rax; subq %rax, %rdx; jb 1f",
            3,
        ),
        ("str r2, [r0, #12]", "movq %rdx, 24(%rdi)", 3),
    ];
    for (target, kind, frame) in [
        ("thumbv7m-none-eabi", "%function", thumb),
        ("x86_64-linux-gnu", "@function", x86),
    ] {
        for (arm, intel, listed) in bodies {
            let body = if kind == "%function" { arm } else { intel };
            let body = frame.replace("{body}", body);
            let syntax = if kind == "%function" {
                ".thumb; .syntax unified;"
            } else {
                ""
            };
            let source = format!(
                "__asm__(\".text; {syntax} .globl f; .type f, {kind}; f: {body}; .size f, .-f\");\n"
            );
            let flags = [&*format!("--target={target}")];
            let Some(mut binary) = common::compiler::object("used-up", &flags, &source) else {
                continue;
            };
            let address = binary.find("f").unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let call = code.lines().find(|line| line.contains(")(a0, 1"));
            let call = call.unwrap_or_else(|| panic!("{target}:\n{code}"));
            let list = call.rsplit_once(")(").unwrap().1;
            assert_eq!(list.split(", ").count(), listed, "{target}:\n{code}");
            assert!(
                call.contains("/* unknown call arguments */"),
                "{target}:\n{code}"
            );
        }
    }
}

/// What a function only hands on to a call through a pointer is a parameter of it, as its
/// callers set it.
#[test]
fn a_parameter_only_handed_on_through_a_pointer_is_one() {
    let source = "struct file { int (*seek)(struct file *, long, int); };\n\
        __attribute__((noinline)) int relay(struct file *f, long to, int from) {\n\
        return f->seek(f, to, from); }\n\
        int ends(struct file *f) { return relay(f, 5, 2) + 1; }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
    ] {
        let flags = [&*format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("only-handed-on", &flags, source) else {
            continue;
        };
        for (function, passed) in [("relay", "(a0, a1, a2)"), ("ends", ", 5, 2)")] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(passed), "{target}:\n{code}");
            // On x86-64 nothing tells the registers after them from more parameters.
            let open = function == "relay" && target.starts_with("x86_64");
            assert_eq!(code.contains("/* unknown"), open, "{target}:\n{code}");
            assert!(!code.contains("on entry"), "{target}:\n{code}");
        }
    }
}

/// So is what it hands on past the ones it uses itself, whatever other callers leave there, and
/// where they take every register.
#[test]
fn a_parameter_handed_on_past_ones_the_function_uses_is_one() {
    let source = "struct channel { int magic; struct manager *manager; };\n\
        struct manager { long (*put)(struct channel *, long, int, void *);\n\
        long (*old)(struct channel *, long, int, void *); };\n\
        __attribute__((noinline)) long relay(struct channel *c, long at, int count, void *data) {\n\
        if (c->magic != 5) return 5;\n\
        if (c->manager->put) return c->manager->put(c, at, count, data);\n\
        return at >> 16 ? 6 : c->manager->old(c, at, count, data); }\n\
        long ext(void);\n\
        long puts(struct channel *c, void *data) { return relay(c, 7, 1, data) + 1; }\n\
        long lost(struct channel *c) {\n\
        return ext() + ((long (*)(struct channel *, long))relay)(c, 9); }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "armv7-linux-gnueabihf",
    ] {
        let flags = [&*format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("handed-on-past", &flags, source) else {
            continue;
        };
        let address = binary.find("relay").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let calls = code.matches("(a0, a1, a2, a3)").count();
        assert_eq!(calls, 2, "{target}:\n{code}");
    }
}

/// What a call takes from the stack is told from a word that keeps the stack aligned, where
/// the words are popped before the function goes on, and where the call is laid out before
/// the code that leads to it.
#[test]
fn words_on_the_stack_of_a_call_through_a_pointer_are_counted() {
    let registers = "movl $1, %edi; movl $2, %esi; movl $3, %edx; movl $4, %ecx; \
        movl $5, %r8d; movl $6, %r9d";
    let popped = format!(
        "pushq %rbx; movq %rdi, %rbx; {registers}; subq $8, %rsp; pushq $7; call *(%rbx); \
         popq %rdx; popq %rcx; testl %eax, %eax; je 1f; call *8(%rbx); 1: xorl %eax, %eax; \
         popq %rbx; ret"
    );
    let before = format!(
        "pushq %rbx; movq %rdi, %rbx; subq $8, %rsp; {registers}; pushq $7; jmp 3f; \
         2: call *(%rbx); addq $16, %rsp; popq %rbx; ret; 3: testq %rbx, %rbx; jne 2b; ud2"
    );
    // The call the function ends in could take a third argument.
    let handed = popped.replace(
        "je 1f; call *8(%rbx); 1:",
        "movl $8, %edi; movl $9, %esi; call *8(%rbx);",
    );
    let saved = format!(
        "pushq %rbx; movq %rdi, %rbx; {registers}; subq $8, %rsp; pushq %r9; call *(%rbx); \
         popq %r9; popq %rcx; {}; call *8(%rbx); popq %rbx; ret",
        registers.replace("; movl $6, %r9d", "")
    );
    let aligned = "push {r3, lr}; ldr.w ip, [r0]; movs r0, #1; movs r1, #2; movs r2, #3; \
        movs r3, #4; blx ip; adds r0, #1; pop {r3, pc}";
    let seven = "(1, 2, 3, 4, 5, 6, 7)";
    for (target, kind, body, passed) in [
        ("x86_64-linux-gnu", "@function", &*popped, seven),
        ("x86_64-linux-gnu", "@function", &*before, seven),
        ("x86_64-linux-gnu", "@function", &*handed, seven),
        (
            "x86_64-linux-gnu",
            "@function",
            &*saved,
            "(1, 2, 3, 4, 5, 6)",
        ),
        ("thumbv7m-none-eabi", "%function", aligned, "(1, 2, 3, 4)"),
    ] {
        let source =
            format!("__asm__(\".text; .globl f; .type f, {kind}; f: {body}; .size f, .-f\");\n");
        let flags = [&*format!("--target={target}")];
        let Some(mut binary) = common::compiler::object("words-on-the-stack", &flags, &source)
        else {
            continue;
        };
        let address = binary.find("f").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(passed), "{target}:\n{code}");
        assert!(!code.contains("local_"), "{target}:\n{code}");
    }
}

/// Asserts how many parameters each of `functions`, given as assembly, is printed with in an
/// object for `target` that `callers`, in C, are part of too.
fn assert_parameters(target: &str, before: &str, functions: &[(&str, &str, usize)], callers: &str) {
    let kind = if target.starts_with("arm") || target.starts_with("thumb") {
        "%function"
    } else {
        "@function"
    };
    let mut source = String::new();
    for (name, body, _) in functions {
        source += &format!(
            "__asm__(\".text; {before} .globl {name}; .type {name}, {kind}; {name}: {body}; \
             .size {name}, .-{name}\");\n"
        );
    }
    source += callers;
    let flags = [&*format!("--target={target}"), "-O2"];
    let Some(mut binary) = common::compiler::object("parameters", &flags, &source) else {
        return;
    };
    for (name, _, count) in functions {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let line = code
            .lines()
            .find(|line| line.ends_with(") {") && line.contains(&format!("{name}(")));
        let list = line.unwrap().split_once('(').unwrap().1;
        let listed = if list.starts_with("void)") {
            0
        } else {
            list.split(", ").count()
        };
        assert_eq!(listed, *count, "{target} {name}:\n{code}");
    }
}

/// A register that an instruction without a model writes holds no argument after it, unless
/// the instruction also uses what it held or may not run. What it reads is one.
#[test]
fn a_register_an_unmodelled_instruction_writes_is_no_parameter() {
    let system = [
        ("special", "mrs r1, basepri; adds r0, r1; bx lr", 1),
        (
            "before",
            "adds r0, r1; mrs r1, basepri; adds r0, r1; bx lr",
            2,
        ),
        (
            "perhaps",
            "cmp r0, #0; it ne; mrsne r1, basepri; adds r0, r1; bx lr",
            2,
        ),
        ("written", "msr basepri, r1; movs r0, #1; bx lr", 2),
        (
            "exclusive",
            "1: ldrex r1, [r0]; adds r2, r1, #1; strex r3, r2, [r0]; cmp r3, #0; bne 1b; \
             mov r0, r1; bx lr",
            1,
        ),
        (
            "stacked",
            "push {r4, lr}; msr basepri, r0; mov r4, r1; bl ext; add r0, r4; pop {r4, pc}",
            2,
        ),
    ];
    assert_parameters(
        "thumbv7m-none-eabi",
        ".thumb; .syntax unified;",
        &system,
        "",
    );
    let coprocessor = [
        ("pair", "ldrexd r2, r3, [r0]; add r0, r2, r3; bx lr", 1),
        (
            "counter",
            "mrrc p15, 1, r2, r3, c14; add r0, r2, r3; bx lr",
            0,
        ),
        ("one", "mrc p15, 0, r1, c0, c0, 0; add r0, r0, r1; bx lr", 1),
        (
            "perhaps",
            "cmp r0, #0; mrcne p15, 0, r1, c0, c0, 0; add r0, r0, r1; bx lr",
            2,
        ),
        ("sum", "crc32w r1, r1, r0; mov r0, r1; bx lr", 2),
        ("moved", "ldc p14, c5, [r1], #4; mov r0, r1; bx lr", 2),
        ("called", "svc #1; mov r0, r1; bx lr", 2),
    ];
    let arm = ".syntax unified; .arch armv8-a; .arch_extension crc; .arm;";
    assert_parameters("armv8a-linux-gnueabi", arm, &coprocessor, "");
    let others = [
        ("aarch64-linux-gnu", "mrs x1, nzcv; add x0, x0, x1; ret", 1),
        ("aarch64-linux-gnu", "msr nzcv, x1; add x0, x0, x1; ret", 2),
        (
            "mipsel-linux-gnu",
            ".set noreorder; rdhwr $5, $2; jr $31; addu $2, $4, $5",
            1,
        ),
        (
            "powerpc64le-linux-gnu",
            ".long 0x7c8c42e6; add 3, 3, 4; blr",
            1,
        ),
        ("x86_64-linux-gnu", "rdmsr; leal (%rdi, %rdx), %eax; ret", 4),
        (
            "x86_64-linux-gnu",
            "movl %edi, %ecx; rdmsr; leal (%rdi, %rdx), %eax; ret",
            1,
        ),
    ];
    for (target, body, count) in others {
        assert_parameters(target, "", &[("unmodelled", body, count)], "");
    }
}

/// Flags an instruction without a model sets are not those of the comparison before it.
#[test]
fn an_unmodelled_instruction_ends_the_flags_it_sets() {
    let source = "__asm__(\".text; .syntax unified; .arm; \
        .globl set; .type set, %function; set: cmp r0, r1; msr cpsr_fc, r2; moveq r0, #1; bx lr; \
        .globl taken; .type taken, %function; taken: cmp r0, r1; \
        mrc p14, 0, apsr_nzcv, c0, c1, 0; moveq r0, #1; bx lr; \
        .globl kept; .type kept, %function; kept: cmp r0, r1; msr cpsr_c, r2; moveq r0, #1; \
        bx lr\");";
    let flags = ["--target=armv7a-linux-gnueabi", "-O2"];
    let Some(mut binary) = common::compiler::object("flags_set", &flags, source) else {
        return;
    };
    for (name, compared) in [("set", false), ("taken", false), ("kept", true)] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert_eq!(code.contains("a0 == a1"), compared, "{name}:\n{code}");
    }
}

/// A register pushed only to keep the stack aligned is no parameter, on whatever way it is
/// pushed. One whose slot is read again is, one that a call is passed on the stack, one that
/// each call sets, and those of a structure that is passed on by its address.
#[test]
fn a_register_pushed_for_alignment_is_no_parameter() {
    let arm = [
        (
            "aligned",
            "push {r3, lr}; bl ext; adds r0, #1; pop {r3, pc}",
            1,
        ),
        (
            "later",
            "cbz r0, 1f; push {r3, r4, r5, lr}; mov r4, r1; bl ext; mov r0, r4; bl ext; \
             pop {r3, r4, r5, pc}; 1: bx lr",
            2,
        ),
        (
            "inherits",
            "push {r4, lr}; mov r4, r0; bl aligned; add r0, r4; pop {r4, pc}",
            1,
        ),
        (
            "loaded",
            "push {r3, lr}; bl ext; ldr r1, [sp]; add r0, r1; pop {r3, pc}",
            4,
        ),
        (
            "ignored",
            "push {r3, lr}; bl ext; adds r0, #2; pop {r3, pc}",
            4,
        ),
        (
            "spilled",
            "push {r0, r1, r2, r3, r4, lr}; mov r0, sp; bl ext; add sp, #16; pop {r4, pc}",
            4,
        ),
    ];
    let callers = "long loaded(long, long, long, long), spilled(long, long, long, long);\n\
        long ignored(long, long, long, long);\n\
        long all(long a) { return loaded(a, 1, 2, 3) + spilled(a, 4, 5, 6) + ignored(a, 7, 8, 9); }";
    assert_parameters(
        "thumbv7m-none-eabi",
        ".thumb; .syntax unified;",
        &arm,
        callers,
    );
    let x86 = [
        ("plain", "leal 1(%rdi), %eax; ret", 1),
        (
            "aligned",
            "pushq %rcx; call plain; addl $1, %eax; popq %rcx; ret",
            1,
        ),
        (
            "loaded",
            "pushq %rcx; call ext; addq (%rsp), %rax; popq %rcx; ret",
            4,
        ),
        (
            "passed",
            "subq $8, %rsp; xorl %r9d, %r9d; movl $8, %r8d; pushq %rcx; movl $15, %ecx; \
             pushq %rdx; movl $8, %edx; call sink; addq $24, %rsp; ret",
            4,
        ),
    ];
    let callers = "long loaded(long, long, long, long);\n\
        long all(long a) { return loaded(a, 1, 2, 3); }";
    assert_parameters("x86_64-linux-gnu", "", &x86, callers);
}

/// A register that each call of a function has something put in for it alone holds a parameter
/// the function ignores, also where another caller hands on what it was entered with. The lower
/// half of a product is no such thing, nor what one call of several has there, nor a value a
/// caller keeps there over the call.
#[test]
fn a_register_each_call_sets_is_a_parameter_the_function_ignores() {
    let functions = [
        ("ignores", "adds r0, #1; bx lr", 2),
        ("once", "adds r0, #2; bx lr", 1),
        ("some", "adds r0, #3; bx lr", 1),
        ("keeps", "adds r0, #4; bx lr", 1),
        ("placed", "adds r0, #5; bx lr", 2),
        (
            "halves",
            "push {r4, lr}; umull r1, r0, r0, r2; bl once; pop {r4, pc}",
            3,
        ),
    ];
    let callers = "int ignores(int, int), some(int, int), placed(int, int);\n\
        int ext(int);\n\
        int hands(int a, int b) { return b ? placed(a, b) : 1; }\n\
        int puts(int a) { return placed(a, 7) + 1; }\n\
        int sets(int a) { return ignores(a, 5) + some(ext(a), 6) + 1; }\n\
        int more(int a) { return ignores(ext(a), a) + 1; }\n\
        int leaves(int a) { return ((int (*)(int))some)(ext(a)) + 1; }\n\
        int kept(int a) { register int low __asm__(\"r0\") = a, high __asm__(\"r1\") = 5;\n\
        __asm__ volatile (\"bl keeps\" : \"+r\" (low), \"+r\" (high) : : \"lr\", \"cc\", \"memory\");\n\
        return low * high; }";
    assert_parameters(
        "thumbv7m-none-eabi",
        ".thumb; .syntax unified;",
        &functions,
        callers,
    );
}

/// A function that returns with the register of its first argument as it came, on some path,
/// takes none if its callers ignore the result, none sets one, and one has something else there
/// than what its own function was entered with.
#[test]
fn an_unread_result_left_as_it_came_is_no_parameter() {
    let functions = [
        ("quiet", "cpsid i; bx lr", 0),
        (
            "perhaps",
            "push {r4, lr}; ldr r4, =ext; ldr r3, [r4]; cbz r3, 1f; pop {r4, pc}; \
             1: movs r0, #3; bl ext; pop {r4, pc}",
            0,
        ),
        // Its caller has there what it was entered with, which settles nothing.
        ("handed", "cpsid i; bx lr", 0),
        ("ignores", "bx lr", 1),
        ("same", "nop; bx lr", 1),
        // Its only caller hands on what it was entered with, which is nothing.
        ("below", "bx lr", 0),
        (
            "above",
            "push {r4, lr}; bl below; movs r0, #7; bl ext; pop {r4, pc}",
            0,
        ),
        // One of the two writes: the call after it finds nothing of what the register held.
        ("beside", "bx lr", 0),
        (
            "chosen",
            "push {r4, r5, r6, lr}; mov r5, r0; mov r4, r1; bl beside; cmp r4, #0; ite eq; \
             moveq r0, r5; movne r0, #1; pop {r4, r5, r6, pc}",
            2,
        ),
        // The same with other code between the two, which writes a register they compare.
        ("between", "bx lr", 0),
        (
            "apart",
            "push {r4, r5, r6, lr}; mov r5, r0; mov r4, r1; bl between; ldr r3, =ext; \
             ldr r6, [r3]; cmp r4, #0; it eq; moveq r0, r5; ldr r4, [r3]; str r6, [r4]; \
             it ne; movne r0, #1; pop {r4, r5, r6, pc}",
            2,
        ),
    ];
    let callers = "void quiet(void), perhaps(void), handed(int), ignores(int); int same(int); void beside(void), between(void), above(void); int chosen(int, int), apart(int, int); int ext(int);\n\
        void one(int a) { ext(a); quiet(); perhaps(); ignores(1); ext(5); }\n\
        int two(int a) { handed(a); quiet(); perhaps(); ignores(2); return same(a) + 1; }\n\
        int three(int a, int b) { ext(a); beside(); return chosen(a, b) + 1; }\n\
        int five(int a, int b) { ext(a); between(); return apart(a, b) + 1; }\n\
        void four(int a) { ext(a); above(); }";
    assert_parameters(
        "thumbv7m-none-eabi",
        ".thumb; .syntax unified;",
        &functions,
        callers,
    );
}

/// Functions that leave that register alone tell nothing of each other: neither a caller nobody
/// calls that ends with one, nor a call that finds there what one left. A caller that computes
/// with it, or whose own callers do, shows a result.
#[test]
fn what_functions_leave_of_each_other_is_no_result() {
    let functions = [
        (
            "enter",
            "push {r4, lr}; ldr r4, =ext; ldr r3, [r4]; cbz r3, 1f; pop {r4, pc}; \
             1: bl fail; pop {r4, pc}",
            0,
        ),
        (
            "leave",
            "push {r4, lr}; ldr r4, =ext; ldr r3, [r4]; cbz r3, 1f; pop {r4, pc}; \
             1: bl enter; bl fail; pop {r4, pc}",
            0,
        ),
        (
            "fail",
            "push {r4, lr}; ldr r4, =ext; ldr r3, [r4]; cbz r3, 1f; pop {r4, pc}; \
             1: bl leave; pop {r4, pc}",
            0,
        ),
        ("same", "nop; bx lr", 1),
        ("through", "nop; bx lr", 1),
    ];
    let callers = "void enter(void), leave(void); int same(int), through(int), ext(int);\n\
        void first(int a) { ext(a); enter(); ext(1); leave(); }\n\
        void second(int a) { ext(a); leave(); }\n\
        int third(int a) { return same(ext(a)) + 1; }\n\
        __attribute__((noinline)) int hands(int a) { return through(ext(a)); }\n\
        int fourth(int a) { return hands(a + 1) + 1; }";
    assert_parameters(
        "thumbv7m-none-eabi",
        ".thumb; .syntax unified;",
        &functions,
        callers,
    );
}

/// What is known of a function by its name goes before what its callers show, for those that
/// hand the register on to it too.
#[test]
fn a_function_known_by_name_is_not_settled_by_its_callers() {
    let mut source = String::new();
    for (name, body) in [
        (
            "above",
            "push {r4, lr}; bl below; movs r0, #7; bl ext; pop {r4, pc}",
        ),
        (
            "on",
            "push {r4, lr}; bl puts; movs r0, #7; bl ext; pop {r4, pc}",
        ),
        ("below", "bx lr"),
        ("puts", "bx lr"),
    ] {
        source += &format!(
            "__asm__(\".text; .thumb; .syntax unified; .globl {name}; .type {name}, %function; \
             {name}: {body}; .size {name}, .-{name}\");\n"
        );
    }
    source += "int ext(int); void above(void), on(void);\n\
        void one(int a) { ext(a); above(); }\n\
        void two(int a) { ext(a); on(); }";
    let flags = ["--target=thumbv7m-none-eabi", "-O2"];
    let Some(mut binary) = common::compiler::object("known-name", &flags, &source) else {
        return;
    };
    for (name, head) in [
        ("above", "void above(void) {"),
        ("on", "int32_t on(void) {"),
    ] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.lines().any(|line| line == head), "{code}");
    }
}

/// A register that is written and read under one condition holds nothing the function was given,
/// and where it was not written, nothing is read. Where the flags are set again or the condition
/// is the opposite one, it may be an argument.
#[test]
fn a_register_written_and_read_under_one_condition_is_no_parameter() {
    let functions = [
        (
            "copies",
            "lsls r2, r2, #31; itt ne; ldrbne r3, [r1], #1; strbne r3, [r0], #1; \
             it cs; ldrbcs r12, [r1], #1; it cs; strbcs r12, [r0], #1; bx lr",
            3,
        ),
        (
            "moved",
            "cmp r2, #0; it ne; ldrne r3, [r1]; mov r2, #1; str r2, [r1]; \
             it ne; strne r3, [r0]; bx lr",
            3,
        ),
        (
            "again",
            "cmp r2, #0; it ne; ldrne r3, [r1]; subs r2, #1; it ne; strne r3, [r0]; bx lr",
            4,
        ),
        (
            "opposite",
            "cmp r2, #0; ite ne; ldrne r3, [r1]; streq r3, [r0]; bx lr",
            4,
        ),
    ];
    let mut callers = String::from("int ext(int);\n");
    for (name, _, _) in functions {
        callers += &format!(
            "void {name}(char *, char *, int);\n\
             void calls_{name}(char *a, char *b, int c) {{ ext(c); {name}(a, b, c); }}\n"
        );
    }
    assert_parameters(
        "thumbv7m-none-eabi",
        ".thumb; .syntax unified;",
        &functions,
        &callers,
    );
}

/// Where every caller has there what it was entered with, nothing tells whether such a function
/// takes an argument. It is printed without one, and its calls have a note. A function that a
/// caller sets one for takes it.
#[test]
fn a_call_whose_only_argument_nothing_settles_is_noted() {
    let source = "__asm__(\".text; .thumb; .syntax unified; .globl vague; .type vague, %function; \
        vague: cpsid i; bx lr; .size vague, .-vague; .globl told; .type told, %function; \
        told: cpsid f; bx lr; .size told, .-told\");\n\
        void vague(int), told(int); int ext(int);\n\
        void one(int a) { vague(a); told(a); ext(5); }\n\
        void two(int a) { vague(a); told(3); ext(6); }";
    let flags = ["--target=thumbv7m-none-eabi", "-O2"];
    let Some(mut binary) = common::compiler::object("unsettled", &flags, source) else {
        return;
    };
    for (name, told) in [("one", ""), ("two", "3")] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let noted = code
            .lines()
            .find(|line| line.contains("unknown call arguments"));
        let noted = noted.unwrap_or_else(|| panic!("{code}"));
        assert!(noted.ends_with(" vague();"), "{code}");
        assert!(code.contains(&format!("    told({told}")), "{code}");
    }
}

/// An argument that a function keeps elsewhere and puts back is its result, whatever a call in
/// between takes. What it only leaves where it came is none.
#[test]
fn an_argument_put_back_for_the_return_is_returned() {
    let functions = [
        ("quiet", "push {r4, lr}; movs r4, #0; pop {r4, pc}"),
        (
            "saved",
            "push {r4, lr}; mov r4, r0; bl quiet; mov r0, r4; pop {r4, pc}",
        ),
        (
            "spilled",
            "push {r7, lr}; sub sp, #8; str r0, [sp, #4]; bl quiet; ldr r0, [sp, #4]; \
             add sp, #8; pop {r7, pc}",
        ),
        (
            "moved",
            "mov r3, r0; movs r0, #1; str r0, [r1]; mov r0, r3; bx lr",
        ),
        (
            "either",
            "cmp r1, #0; beq 1f; push {r4, lr}; mov r4, r0; bl quiet; movs r0, r4; \
             pop {r4, pc}; 1: bx lr",
        ),
        // The word after it reads as `subs r0, #0x5f`.
        ("stored", "str r1, [r2]; bx lr; .short 0x385f, 0x4770"),
    ];
    let mut source = String::new();
    for (name, body) in functions {
        source += &format!(
            "__asm__(\".text; .thumb; .syntax unified; .globl {name}; .type {name}, %function; \
             {name}: {body}; .size {name}, .-{name}\");\n"
        );
    }
    let flags = ["--target=thumbv7m-none-eabi", "-O2"];
    let Some(mut binary) = common::compiler::object("put-back", &flags, &source) else {
        return;
    };
    for (name, returned) in [
        ("saved", true),
        ("spilled", true),
        ("moved", true),
        ("either", true),
        ("stored", false),
    ] {
        let address = binary.find(name).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert_eq!(code.contains("return a0;"), returned, "{code}");
        assert_eq!(
            code.contains(&format!(" {name}(int32_t a0")),
            returned,
            "{code}"
        );
    }
}

/// The second word of a result that a function leaves as it came on one way, with a test of it
/// that changes nothing there, is no parameter where no call sets it. It is one where they do.
#[test]
fn a_word_returned_as_it_came_is_no_parameter_where_no_call_sets_it() {
    let word = "movq (%rdi), %rax; testq %rax, %rax; je 1f; movq 8(%rdi), %rdx; \
        1: cmpq $256, %rdx; setb %cl; andb %cl, %al; ret";
    // No result comes back in the third register, so what it holds is part of the first.
    let mixed = "movq (%rdi), %rax; testq %rax, %rax; je 1f; movq 8(%rdi), %rcx; \
        1: shlq $16, %rcx; orq %rcx, %rax; ret";
    let functions = [("left", word, 1), ("carried", word, 3), ("mixed", mixed, 4)];
    let callers = "struct pair { long a, b; }; void ext(void);\n\
        struct pair left(long *), carried(long *, long, long);\n\
        long one(long *p) { ext(); return left(p).a; }\n\
        long two(long *p, long k) { ext(); return carried(p, 1, k).a; }\n\
        long mixed(long *); long four(long *p) { ext(); return mixed(p) + 1; }\n\
        long three(long *p, long b, long c) { return carried(p, b, c).b; }";
    assert_parameters("x86_64-linux-gnu", "", &functions, callers);
}

/// A word pushed for a call in a loop is no variable of the function.
#[test]
fn a_word_pushed_in_a_loop_is_an_argument() {
    let source = "struct ops { int (*eight)(long, long, long, long, long, long, long, long);\n\
        void (*done)(void); };\n\
        int each(struct ops *o, long n) { int r = 0;\n\
        for (long i = 0; i < n; i++) { r += o->eight(i, 1, 2, 3, 4, 5, 6, i);\n\
        if (r < 0) { o->done(); break; } } return r; }\n";
    let flags = ["--target=x86_64-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("pushed-in-a-loop", &flags, source) else {
        return;
    };
    let address = binary.find("each").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains(", 1, 2, 3, 4, 5, 6, "), "{code}");
    assert!(!code.contains("local_"), "{code}");
}

/// What a function only hands on to a call is no parameter where another call left the
/// register changed before a call of the function. It is one where a caller puts something
/// there or hands on its own parameter, or where the function reads it itself, whatever the
/// callers leave in it.
#[test]
fn a_register_a_call_left_changed_is_no_parameter_of_what_only_hands_it_on() {
    let fail = "fail: movq %rdi, first(%rip); movq %rsi, second(%rip); ud2";
    let grow = "grow: pushq %rbx; movq %rdi, %rbx; cmpq $-1, (%rdi); je 1f; incq (%rbx); \
        popq %rbx; ret; 1: xorl %edi, %edi; call fail";
    let reads = "grow: pushq %rbx; movq %rdi, %rbx; cmpq $-1, (%rdi); je 1f; addq %rsi, (%rbx); \
        popq %rbx; ret; 1: xorl %edi, %edi; call fail";
    let left = "left: pushq %rbx; movq %rdi, %rbx; movq (%rsi), %rdi; testq %rdi, %rdi; je 1f; \
        call ext; 1: movq %rbx, %rdi; call grow; popq %rbx; ret";
    let sets = "sets: subq $8, %rsp; movl $7, %esi; call grow; addq $8, %rsp; ret";
    let hands = "hands: subq $8, %rsp; addq %rsi, (%rdi); call grow; addq $8, %rsp; ret";
    let relays = "relays: subq $8, %rsp; call grow; addq $8, %rsp; ret";
    let starts = "starts: subq $8, %rsp; movl $7, %esi; call relays; addq $8, %rsp; ret";
    for (functions, parameters) in [
        (&[fail, grow, left][..], 1),
        (&[fail, grow, left, sets], 2),
        (&[fail, grow, left, hands], 2),
        (&[fail, grow, left, relays, starts], 2),
        (&[fail, reads, left], 2),
        (&[fail, reads, left, sets], 2),
    ] {
        let mut source = String::from("long first, second;\n");
        for function in functions {
            let name = function.split(':').next().unwrap();
            source += &format!(
                "__asm__(\".text; .globl {name}; .type {name}, @function; {function}; \
                 .size {name}, .-{name}\");\n"
            );
        }
        let flags = ["--target=x86_64-linux-gnu"];
        let Some(mut binary) = common::compiler::object("left-changed", &flags, &source) else {
            return;
        };
        let address = binary.find("grow").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let head = code.lines().find(|line| line.ends_with(") {")).unwrap();
        assert_eq!(head.matches(',').count() + 1, parameters, "{code}");
        let unset = code.contains("fail(0, 0 /* undefined */)");
        assert_eq!(unset, parameters == 1, "{code}");
    }
}

/// The function called does nothing with either argument. Nothing calls the one that hands its
/// own on.
#[test]
fn an_ignored_argument_is_handed_on_from_the_entry() {
    let source = "__asm__(\".text; .globl del; .type del, %function; del: ret; .size del, .-del\");\n\
        void del(void *, unsigned long);\n\
        extern void *kept;\n\
        void sets(void) { del(kept, 32); }\n\
        void hands(void *p) { del(p, 16); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let flags = [&*format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("ignored-handed", &flags, source) else {
            continue;
        };
        let address = binary.find("hands").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(" a0) {"), "{target}: {code}");
        assert!(code.contains("del(a0, 16)"), "{target}: {code}");
    }
}

/// The helper that reports an index out of range takes it in the first register and the length
/// in the third. Nothing is passed in the second, which some calls of it set.
#[test]
fn a_register_between_the_arguments_of_a_go_helper_is_not_handed_on() {
    let mut binary = vlk::service::Binary::open(&common::fixtures_dir().join("go_probe")).unwrap();
    let address = binary.find("internal/abi.(*Kind).String").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("runtime_panicIndex("), "{code}");
    assert!(!code.contains("undefined"), "{code}");
}

/// The runtime's functions that enter a system call ask for the stack pointer of their caller,
/// which is where arguments on the stack would be. They take none.
#[test]
fn a_go_function_that_asks_for_the_stack_pointer_of_its_caller_takes_no_more_arguments() {
    let mut binary = vlk::service::Binary::open(&common::fixtures_dir().join("go_probe")).unwrap();
    for (caller, callee) in [
        ("runtime.notetsleepg", "runtime_entersyscallblock()"),
        ("runtime.cgocall", "runtime_entersyscall()"),
    ] {
        let address = binary.find(caller).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(callee), "{code}");
        assert!(!code.contains("unknown call arguments"), "{code}");
    }
}

/// Of a result of two words the second is left where the next call may take an argument: it is
/// one of a function that only hands it on, with and without debug information.
#[test]
fn the_second_word_of_a_result_is_an_argument_of_what_only_hands_it_on() {
    let source = "struct pair { long a, b; };\n\
        void other(void);\n\
        extern long total;\n\
        __attribute__((noinline)) long sink(long a, long b, long c) {\n\
            other(); return total += a * b ^ c; }\n\
        extern struct pair kept;\n\
        __attribute__((noinline)) struct pair make(void) { other(); return kept; }\n\
        __attribute__((noinline)) long first(struct pair p, long k) {\n\
            if (k == 0) return 1; return sink(p.a, p.b, 5) + 1; }\n\
        __attribute__((noinline)) long second(long k, struct pair p) {\n\
            if (k == 0) return 1; return sink(7, p.a, p.b) + 1; }\n\
        long begins(long k) { return first(make(), k) + 1; }\n\
        long ends(long k) { return second(k, make()) + 1; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        for debug in [&[][..], &["-g"]] {
            let target = format!("--target={target}");
            let flags = [&[target.as_str(), "-O2"], debug].concat();
            let Some(mut binary) = common::compiler::object("second-word", &flags, source) else {
                continue;
            };
            for name in ["first", "second"] {
                let address = binary.find(name).unwrap().addr;
                let code = binary.decompile(address, None).unwrap();
                let head = code.lines().find(|line| line.ends_with(") {")).unwrap();
                let words = head.matches(',').count() + 1 + head.matches("struct pair").count();
                assert_eq!(words, 3, "{flags:?}: {code}");
                assert!(!code.contains("undefined"), "{flags:?}: {code}");
            }
        }
    }
}

/// Where a call left the second word of its result, a function may have an argument that it
/// hands on to one nothing declares: the note for unknown arguments tells so.
#[test]
fn an_argument_left_by_a_result_of_two_words_may_be_handed_on() {
    let source = "struct pair { long a, b; };\n\
        struct pair make(void);\n\
        long sink(long, long, long);\n\
        long pass(struct pair);\n\
        __attribute__((noinline)) long first(struct pair p, long k) {\n\
            if (k == 0) return 1; return sink(p.a, p.b, 5) + 1; }\n\
        __attribute__((noinline)) long second(long k, struct pair p) {\n\
            if (k == 0) return 1; return sink(7, p.a, p.b) + 1; }\n\
        long begins(long k) { return first(make(), k) + 1; }\n\
        long ends(long k) { return second(k, make()) + 1; }\n\
        long straight(void) { return pass(make()) + 1; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let flags = [&*format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("left-second", &flags, source) else {
            continue;
        };
        for (name, call) in [
            ("first", "sink("),
            ("second", "sink("),
            ("straight", "pass("),
        ] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let body = code.split_once(") {").unwrap().1;
            let line = body.lines().find(|line| line.contains(call)).unwrap();
            let noted = line.contains("unknown call arguments");
            let words = line.split_once(call).unwrap().1.matches(',').count() + 1;
            let passed = if call == "sink(" { 3 } else { 2 };
            assert!(noted || words == passed, "{target}: {code}");
        }
    }
}

/// A register that may hold a second result was left without a value only by a call that is
/// declared to return none.
#[test]
fn a_call_declared_to_return_less_leaves_nothing_in_a_second_result_register() {
    let adds = "fail: adrp x8, first; add x0, x0, x1; str x0, [x8, :lo12:first]; brk 1";
    let stores =
        "fail: adrp x8, first; str x0, [x8, :lo12:first]; str x1, [x8, :lo12:first]; brk 1";
    let grow = "grow: ldr x8, [x0]; cbz x8, 1f; add x8, x8, 1; str x8, [x0]; ret; \
        1: stp x29, x30, [sp, -16]!; mov x0, xzr; bl fail";
    for (fail, called, parameters) in [
        (adds, "ext", 2),
        (adds, "free", 1),
        (stores, "ext", 2),
        (stores, "free", 1),
    ] {
        let left = format!(
            "left: stp x29, x30, [sp, -32]!; str x19, [sp, 16]; mov x19, x0; ldr x0, [x1]; \
             bl {called}; mov x0, x19; bl grow; ldr x19, [sp, 16]; ldp x29, x30, [sp], 32; ret"
        );
        let mut source = String::from("long first;\n");
        for function in [fail, grow, &left] {
            let name = function.split(':').next().unwrap();
            source += &format!(
                "__asm__(\".text; .globl {name}; .type {name}, @function; {function}; \
                 .size {name}, .-{name}\");\n"
            );
        }
        let flags = ["--target=aarch64-linux-gnu"];
        let Some(mut binary) = common::compiler::object("no-second", &flags, &source) else {
            return;
        };
        for name in ["grow", "fail"] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let head = code.lines().find(|line| line.ends_with(") {")).unwrap();
            let kept = if fail == adds && name == "fail" {
                2
            } else {
                parameters
            };
            assert_eq!(head.matches(',').count() + 1, kept, "{called}: {code}");
        }
    }
}

/// How many arguments each call in `code` through a pointer cast to a function passes.
fn arguments_through_pointers(code: &str) -> Vec<usize> {
    let after = |at: usize| {
        let mut depth = 1;
        let called = code[at..].find(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth == 0
        })?;
        let list = code[at + called + 1..].strip_prefix('(')?;
        let (mut depth, mut count) = (1, usize::from(!list.starts_with(')')));
        for c in list.chars() {
            depth += i32::from(c == '(') - i32::from(c == ')');
            if depth == 0 {
                return Some(count);
            }
            count += usize::from(c == ',' && depth == 1);
        }
        None
    };
    let casts = code
        .match_indices("(*)())")
        .map(|(at, cast)| at + cast.len());
    casts.filter_map(after).collect()
}

/// Where the arguments past the named ones all go on the stack, a call of a library function
/// lists what every way to it stores for it, and tells where only some store more.
#[test]
fn further_arguments_on_the_stack_are_listed_or_told() {
    let two_formats = |second: &str| {
        format!(
            "ldp x8, x9, [x4]\ncbz w1, 1f\nstr x2, [sp]\nmov x1, x8\nb 2f\n\
             1: {second}mov x1, x9\n2: bl _fprintf\n"
        )
    };
    let agree = two_formats("str x3, [sp]\n");
    let differ = two_formats("stp x3, x2, [sp]\n");
    let none = two_formats("");
    let note = "/* unknown call arguments */";
    for (name, code, arguments, noted) in [
        ("agree", agree.as_str(), 3, false),
        ("differ", &differ, 3, true),
        ("none", &none, 2, true),
        (
            "mode",
            "mov w8, #420\nstr x8, [sp]\nmov w1, #1537\nbl _open\n",
            3,
            false,
        ),
        ("plain", "mov w1, #0\nbl _open\n", 2, false),
    ] {
        let assembly = format!(
            ".text\n.globl _f\n.p2align 2\n_f:\nsub sp, sp, #32\nstp x29, x30, [sp, #16]\n\
             add x29, sp, #16\n{code}ldp x29, x30, [sp, #16]\nadd sp, sp, #32\nret\n\
             .subsections_via_symbols\n"
        );
        let mut binary = common::compiler::assembled(name, "arm64-apple-macos11", &assembly);
        let function = binary.find("f").or_else(|_| binary.find("_f")).unwrap();
        let code = binary.decompile(function.addr, None).unwrap();
        let call = code
            .lines()
            .find(|line| line.contains("fprintf(") || line.contains("open("))
            .unwrap_or_else(|| panic!("{name}\n{code}"));
        let passed = call.rsplit_once(')').unwrap().0;
        assert_eq!(
            passed.matches(", ").count() + 1,
            arguments,
            "{name}\n{code}"
        );
        assert_eq!(call.contains(note), noted, "{name}\n{code}");
        assert!(!code.contains("unresolved"), "{name}\n{code}");
    }
}

/// A call several ways share is copied to those that set a format of their own. What the way
/// that is left stores for it is its argument, whatever the copies pass.
#[test]
fn a_copied_call_passes_what_its_own_way_stores() {
    let stored = "str x2, [sp]\nmov x0, x8\n";
    let shared = "3: bl _printf\nb 4f\n";
    let first = "1: adrp x0, first@PAGE\nadd x0, x0, first@PAGEOFF\n";
    let second = "2: adrp x0, second@PAGE\nadd x0, x0, second@PAGEOFF\n";
    for (name, code) in [
        (
            "stored-first",
            format!("{stored}{shared}{first}b 3b\n{second}b 3b\n"),
        ),
        (
            "stored-last",
            format!("b 5f\n{first}b 3f\n{second}b 3f\n5: {stored}{shared}"),
        ),
    ] {
        let assembly = format!(
            ".text\n.globl _f\n.p2align 2\n_f:\nsub sp, sp, #32\nstp x29, x30, [sp, #16]\n\
             add x29, sp, #16\nldr x8, [x1]\ncmp w0, #1\nb.eq 1f\ncmp w0, #2\nb.eq 2f\n{code}\
             4: ldp x29, x30, [sp, #16]\nadd sp, sp, #32\nret\n\
             .cstring\nfirst: .asciz \"one\"\nsecond: .asciz \"two\"\n.subsections_via_symbols\n"
        );
        let mut binary = common::compiler::assembled(name, "arm64-apple-macos11", &assembly);
        let function = binary.find("f").or_else(|_| binary.find("_f")).unwrap();
        let code = binary.decompile(function.addr, None).unwrap();
        for wanted in ["printf(\"one\")", "printf(\"two\")", "printf(format, a2)"] {
            assert!(code.contains(wanted), "{name}: {wanted}\n{code}");
        }
        assert!(!code.contains("unknown call arguments"), "{name}\n{code}");
    }
}

/// A call of a variadic library function whose format is not known lists what every way to it
/// sets, a value the code checked where it lies too, and as many floats as it says it passes.
/// It tells where there may be more.
#[test]
fn a_call_with_an_unknown_format_lists_or_tells_what_the_registers_hold() {
    let note = "/* unknown call arguments */";
    let double = " mov kept(%rip), %rax\n movq %rax, %xmm0\n";
    let of_unknown_count = format!("{double} mov last(%rip), %eax\n");
    let one_double = format!("{double} mov $1, %eax\n");
    for (name, set, arguments, noted) in [
        ("plain", " xor %eax, %eax\n", 1, false),
        ("set", " mov last(%rip), %esi\n xor %eax, %eax\n", 2, false),
        (
            "checked",
            " mov last(%rip), %esi\n cmp $3, %esi\n je 1f\n xor %eax, %eax\n",
            2,
            true,
        ),
        (
            "some-ways",
            " cmpl $3, last(%rip)\n je 2f\n mov $7, %esi\n2: xor %eax, %eax\n",
            1,
            true,
        ),
        ("double", &one_double, 2, false),
        ("unknown-count", &of_unknown_count, 1, true),
    ] {
        let assembly = format!(
            ".text\n.globl f\n.type f, @function\nf:\n push %rbx\n call other@PLT\n{set} \
             mov text(%rip), %rdi\n call printf@PLT\n1: pop %rbx\n ret\n.size f, .-f\n\
             .comm last, 4, 4\n.comm kept, 8, 8\n.comm text, 8, 8\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        );
        let mut binary = common::compiler::assembled(name, "x86_64-unknown-linux-gnu", &assembly);
        let address = binary.find("f").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let call = code.lines().find(|line| line.contains("printf(")).unwrap();
        let (_, passed) = call.split_once("printf(").unwrap();
        assert_eq!(passed.split(", ").count(), arguments, "{name}\n{code}");
        assert_eq!(call.contains(note), noted, "{name}\n{code}");
        assert!(!code.contains("unresolved"), "{name}\n{code}");
    }
}

/// Such a call tells too that a register still holds what the function was entered with, that
/// only one way to it stores a further word, and that a register another argument was made from
/// may be one itself. What a call left is pushed only to align the stack.
#[test]
fn a_call_with_an_unknown_format_tells_what_may_be_left_for_it() {
    let full = "mov $1, %esi\n mov $2, %edx\n mov $3, %ecx\n mov $4, %r8d\n mov $5, %r9d\n";
    let word = format!(
        " push %rbx\n call other@PLT\n test %eax, %eax\n je 1f\n sub $8, %rsp\n\
         2: push last(%rip)\n mov text(%rip), %rdi\n {full} xor %eax, %eax\n call printf@PLT\n \
         add $16, %rsp\n pop %rbx\n ret\n1: push last(%rip)\n jmp 2b\n"
    );
    let entered = " sub $8, %rsp\n xor %eax, %eax\n call printf@PLT\n add $8, %rsp\n ret\n";
    let last = " push %rbx\n call other@PLT\n cmpl $3, last(%rip)\n je 2f\n mov $7, %esi\n\
                2: mov text(%rip), %rdi\n xor %eax, %eax\n pop %rbx\n jmp printf@PLT\n";
    let source = " push %rbx\n call other@PLT\n mov last(%rip), %esi\n mov text(%rip), %rdx\n \
                  mov %rdx, %rdi\n xor %eax, %eax\n call printf@PLT\n pop %rbx\n ret\n";
    let aligned = format!(
        " push %rbx\n call other@PLT\n push %rcx\n mov text(%rip), %rdi\n {full} \
         xor %eax, %eax\n call printf@PLT\n add $8, %rsp\n pop %rbx\n ret\n"
    );
    // Unoptimized code puts every value back in memory: what it moves on is no argument.
    let unoptimized = " push %rbp\n mov %rsp, %rbp\n mov last(%rip), %eax\n mov text(%rip), %rdx\n \
                       mov %eax, %esi\n mov %rdx, %rdi\n mov $0, %eax\n call printf@PLT\n \
                       pop %rbp\n ret\n";
    let constant = " push %rbp\n mov %rsp, %rbp\n mov text(%rip), %rax\n lea last(%rip), %rdx\n \
                    mov %rdx, %rsi\n mov %rax, %rdi\n mov $0, %eax\n call printf@PLT\n \
                    pop %rbp\n ret\n";
    // It takes a narrow parameter through a register and a branch between two arguments.
    let branched = " push %rbp\n mov %rsp, %rbp\n mov %edi, %eax\n mov %ax, -4(%rbp)\n \
                    mov $4, %esi\n cmpw $0, -4(%rbp)\n je 1f\n mov text(%rip), %rax\n jmp 2f\n\
                    1: mov last(%rip), %rax\n2: mov %rax, %rdi\n call access@PLT\n \
                    mov text(%rip), %rax\n lea last(%rip), %rdx\n mov %rdx, %rsi\n \
                    mov %rax, %rdi\n mov $0, %eax\n call printf@PLT\n leave\n ret\n";
    // A value that depends on a condition waits in a register for the one of its argument.
    let waiting = " push %rbp\n mov %rsp, %rbp\n push %rbx\n sub $8, %rsp\n call other@PLT\n \
                   test %eax, %eax\n je 1f\n mov text(%rip), %rbx\n jmp 2f\n\
                   1: mov last(%rip), %rbx\n2: mov text(%rip), %rax\n lea last(%rip), %rcx\n \
                   mov %rbx, %rdx\n mov %rcx, %rsi\n mov %rax, %rdi\n mov $0, %eax\n \
                   call printf@PLT\n mov -8(%rbp), %rbx\n leave\n ret\n";
    for (name, body, arguments, noted) in [
        ("word", word.as_str(), 7, true),
        ("aligned", aligned.as_str(), 6, false),
        ("entered", entered, 1, true),
        ("last", last, 1, true),
        ("source", source, 2, true),
        ("unoptimized", unoptimized, 2, false),
        ("constant", constant, 2, false),
        ("branched", branched, 2, false),
        ("waiting", waiting, 3, false),
    ] {
        let assembly = format!(
            ".text\n.globl f\n.type f, @function\nf:\n{body}.size f, .-f\n\
             .comm last, 8, 8\n.comm text, 8, 8\n.section .note.GNU-stack,\"\",@progbits\n"
        );
        let mut binary = common::compiler::assembled(name, "x86_64-unknown-linux-gnu", &assembly);
        let address = binary.find("f").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let call = code.lines().find(|line| line.contains("printf(")).unwrap();
        let note = call.contains("/* unknown call arguments */");
        assert_eq!(note, noted, "{name}\n{code}");
        let (_, passed) = call.split_once("printf(").unwrap();
        assert_eq!(passed.split(", ").count(), arguments, "{name}\n{code}");
    }
}

/// What a call passes to `open`, `fcntl` and their like tells whether they read one more
/// argument: what else lies in the registers is none, and nothing is left to tell.
#[test]
fn a_call_ends_where_its_library_function_reads_no_more() {
    for (callee, second, arguments) in [
        ("open", "xor %esi, %esi", 3),
        ("open", "mov $0x241, %esi", 3),
        ("open", "mov last(%rip), %esi", 3),
        ("fcntl", "mov $3, %esi", 3),
        ("fcntl", "mov $4, %esi", 3),
        ("syslog", "mov text(%rip), %rsi", 4),
        ("execlp", "xor %esi, %esi", 4),
        ("mremap", "mov $1, %ecx\n xor %r9d, %r9d", 4),
    ] {
        let assembly = format!(
            ".text\n.globl f\n.type f, @function\nf:\n push %rbx\n call other@PLT\n \
             mov text(%rip), %rdi\n mov $0x1b6, %edx\n mov $7, %ecx\n {second}\n xor %eax, %eax\n \
             call {callee}@PLT\n pop %rbx\n ret\n.size f, .-f\n\
             .comm last, 4, 4\n.comm text, 8, 8\n.section .note.GNU-stack,\"\",@progbits\n"
        );
        let mut binary = common::compiler::assembled(callee, "x86_64-unknown-linux-gnu", &assembly);
        let address = binary.find("f").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        let named = format!("{callee}(");
        let (_, body) = code.split_once("other();").unwrap();
        let call = body.lines().find(|line| line.contains(&named)).unwrap();
        let (_, passed) = call.split_once(&named).unwrap();
        assert_eq!(
            passed.split(", ").count(),
            arguments,
            "{callee} {second}\n{code}"
        );
        assert!(
            !call.contains("unknown call arguments"),
            "{callee} {second}\n{code}"
        );
    }
}

/// A program at a fixed address calls the functions of its libraries through stubs that jump
/// through slots of their own, which relocations fill.
#[test]
fn calls_through_the_stubs_of_mips_programs_at_a_fixed_address_have_names() {
    let library = "int outside(int value) { return value; }\nint other(void) { return 1; }\n";
    let program = "int outside(int value);\nint other(void);\n\
                   void __start(void) { outside(other() + 1); }\n";
    for target in ["mips-unknown-linux-gnu", "mipsel-unknown-linux-gnu"] {
        let flag = format!("--target={target}");
        let object = |name: &str, pic: &str, source: &str| {
            common::compiler::object_file(name, &[&flag, "-O1", pic], source)
        };
        let (Some(library), Some(program)) = (
            object("stub-library", "-fPIC", library),
            object("stub-program", "-fno-pic", program),
        ) else {
            continue;
        };
        let library = common::compiler::link("stub-library", &["-shared"], &[&library]);
        let image = common::compiler::link("stub-program", &[], &[&program, &library]);
        let mut binary = vlk::service::Binary::open(&image).expect("the linked program");
        let start = binary.find("__start").expect("the entry").addr;
        let code = binary.decompile(start, None).expect("pseudo-C");
        assert!(code.contains("outside("), "{target}: {code}");
        assert!(code.contains("other()"), "{target}: {code}");
    }
}
