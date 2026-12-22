use crate::common;

use std::collections::BTreeSet;

use vlk::service::Binary;

/// Release 6 code: MIPS32 and MIPS64, each in both byte orders.
const DIRECTORIES: [&str; 4] = ["mips32r6", "mips32r6be", "mips64r6", "mips64r6be"];

#[test]
fn mips_r6_imports_are_named_and_unnamed_code_is_found() {
    for directory in DIRECTORIES {
        let path = common::fixtures_dir().join(format!("{directory}/imports.O2.stripped.so"));
        let mut binary = Binary::open(&path).unwrap();
        let names: BTreeSet<String> = binary
            .functions()
            .into_iter()
            .filter_map(|function| function.name)
            .collect();
        for name in ["report", "forward", "chain", "copy"] {
            assert!(names.contains(name), "{directory} {name}: {names:?}");
        }
        // The two static functions carry no name; calls and the scan find them.
        let unnamed = binary
            .functions()
            .iter()
            .filter(|function| function.name.is_none())
            .count();
        assert_eq!(unnamed, 2, "{directory}");
        let report = binary.find("report").unwrap().addr;
        let code = binary.decompile(report, None, None).unwrap();
        assert!(code.contains("puts("), "{directory}: {code}");
        assert!(code.contains("strlen("), "{directory}: {code}");
        let chain = binary.find("chain").unwrap().addr;
        let code = binary.decompile(chain, None, None).unwrap();
        assert!(code.contains("sub_"), "{directory}: {code}");
    }
}

/// An object file's code reaches what it names through a table no linker
/// has built yet: the loader builds it.
#[test]
fn mips_r6_object_files_are_relocated() {
    for directory in DIRECTORIES {
        let mut binary =
            Binary::open(&common::fixtures_dir().join(format!("{directory}/calls.O2.o"))).unwrap();
        for (caller, callee) in [
            ("is_odd", "is_even("),
            ("is_even", "is_odd("),
            ("call_sum9", "sum9("),
            ("apply_table", "twice("),
        ] {
            let address = binary.find(caller).unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            assert!(code.contains(callee), "{directory}: {code}");
        }
        // What the object does not define is named by its symbol.
        let mut binary =
            Binary::open(&common::fixtures_dir().join(format!("{directory}/memory.O2.o"))).unwrap();
        let address = binary.find("string_length").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("strlen("), "{directory}: {code}");
        let address = binary.find("fill_bytes").unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains("memset("), "{directory}: {code}");
        let linked = Binary::open(
            &common::fixtures_dir().join(format!("{directory}/memory.O2.nodebug.elf")),
        )
        .unwrap();
        assert_eq!(binary.functions().len(), linked.functions().len());
        for function in binary.functions() {
            let code = binary.decompile(function.addr, None, None).unwrap();
            assert!(
                !code.contains("unsupported") && !code.contains("vlk_jump_target"),
                "{code}"
            );
        }
    }
}

/// The PC-relative relocations of release 6 place a load's data, a compact
/// call within the object, and a compact call or jump to a symbol another
/// module defines.
#[test]
fn mips_r6_pc_relative_relocations_are_applied() {
    let scratch = common::root().join("target/mips-r6-relocations");
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let source = "\t.text\n\t.globl f\n\t.type f, @function\nf:\n\tlwpc $2, value\n\
                  \tbeqzc $4, 1f\n\tbalc g\n\tbalc local\n1:\n\tjrc $31\n\
                  \t.type local, @function\nlocal:\n\tjrc $31\n\
                  \t.globl h\n\t.type h, @function\nh:\n\tbc g\n\
                  \t.globl k\n\t.type k, @function\nk:\n\
                  \tauipc $3, %pcrel_hi(value)\n\taddiu $3, $3, %pcrel_lo(value+4)\n\
                  \tlw $2, 0($3)\n\tjrc $31\n\
                  \t.data\nvalue:\n\t.word 42\n";
    let mut compiled = 0;
    for target in [
        "mipsisa32r6el-linux-gnu",
        "mipsisa32r6-linux-gnu",
        "mipsisa64r6el-linux-gnuabi64",
        "mipsisa64r6-linux-gnuabi64",
    ] {
        let object = scratch.join(format!("{target}.o"));
        let output = common::compiler::run(
            std::process::Command::new("clang")
                .arg(format!("--target={target}"))
                .args(["-c", "-x", "assembler", "-o"])
                .arg(&object)
                .arg("-"),
            Some(source),
        );
        if !output.status.success() {
            vlk_base::skip_test(format!("no assembler for {target} on PATH"));
            continue;
        }
        let mut binary = Binary::open(&object).expect("open object");
        let names: Vec<_> = binary
            .functions()
            .iter()
            .filter_map(|function| function.name.clone())
            .collect();
        assert_eq!(names.len(), 4, "{target}: {names:?}");
        let address = binary.find("f").expect("f").addr;
        let f = binary.decompile(address, None, None).expect("decompile f");
        assert!(
            f.contains("g()") && f.contains("local()") && !f.contains("vlk_jump_target"),
            "{target}: {f}"
        );
        let reference = f
            .split("/* ref: ")
            .nth(1)
            .and_then(|rest| rest.split_whitespace().next())
            .unwrap_or_else(|| panic!("{target}: {f}"));
        let address = binary.find("k").expect("k").addr;
        let k = binary.decompile(address, None, None).expect("decompile k");
        assert!(k.contains(reference), "{target}: {reference} in {k}");
        let address = binary.find("h").expect("h").addr;
        let h = binary.decompile(address, None, None).expect("decompile h");
        assert!(h.contains("return g();"), "{target}: {h}");
        compiled += 1;
    }
    if compiled == 0 {
        vlk_base::skip_test("no assembler for release 6 on PATH");
    }
}
