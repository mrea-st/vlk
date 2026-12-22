use crate::common;

use std::collections::BTreeSet;
use std::process::Command;

use vlk::service::Binary;

/// The call stubs the linker puts after the code of a shared object load
/// the entry of an import relative to the global offset table, whose
/// address the code computes from its own.
#[test]
fn powerpc_imports_are_named_and_unnamed_code_is_found() {
    let path = common::fixtures_dir().join("powerpc/imports.O2.stripped.so");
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
    let code = binary.decompile(report, None, None).unwrap();
    assert!(code.contains("puts("), "{code}");
    assert!(code.contains("strlen("), "{code}");
    let forward = binary.find("forward").unwrap().addr;
    let code = binary.decompile(forward, None, None).unwrap();
    assert!(code.contains("return puts(s);"), "{code}");
    let chain = binary.find("chain").unwrap().addr;
    let code = binary.decompile(chain, None, None).unwrap();
    assert!(code.contains("sub_"), "{code}");
    let all: String = binary
        .functions()
        .iter()
        .map(|function| binary.decompile(function.addr, None, None).unwrap())
        .collect();
    assert!(all.contains("sink = "), "{all}");
    assert!(!all.contains("vlk_jump_target"), "{all}");
}

/// An object file's code is laid out and relocated before it is read.
#[test]
fn powerpc_object_files_are_relocated() {
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc/calls.O2.o")).unwrap();
    for (caller, callee) in [
        ("is_odd", "is_even("),
        ("is_even", "is_odd("),
        ("call_sum9", "sum9("),
        ("apply_table", "twice("),
        ("pick_op", "twice"),
    ] {
        let address = binary.find(caller).unwrap().addr;
        let code = binary.decompile(address, None, None).unwrap();
        assert!(code.contains(callee), "{code}");
    }
    // What the object does not define is named by its symbol.
    let mut binary = Binary::open(&common::fixtures_dir().join("powerpc/memory.O2.o")).unwrap();
    let address = binary.find("string_length").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("strlen(s)"), "{code}");
    let address = binary.find("fill_bytes").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("memset("), "{code}");
    let address = binary.find("grid_get").unwrap().addr;
    let code = binary.decompile(address, None, None).unwrap();
    assert!(code.contains("grid"), "{code}");
}

#[test]
fn powerpc_constant_search_reads_immediates() {
    let path = common::fixtures_dir().join("powerpc/control.O2.elf");
    let binary = Binary::open(&path).unwrap();
    let found = vlk::xrefs::constants::search(binary.image(), 10000, None).unwrap();
    assert!(!found.is_empty());
}

/// Raw PowerPC code is read big-endian whichever byte order is asked for.
#[test]
fn powerpc_raw_code_is_read_big_endian() {
    use vlk::loader::{ByteOrder, RawArchitecture, RawOptions};
    use vlk::service::OpenOptions;
    let fixture = common::fixtures_dir().join("powerpc/l0_arith.O2.nodebug.elf");
    let mut linked = Binary::open(&fixture).unwrap();
    let function = linked.find("add3").unwrap().clone();
    let bytes = linked
        .image()
        .read_vaddr(function.addr, function.size.unwrap())
        .unwrap()
        .to_vec();
    let expected = linked.decompile(function.addr, None, None).unwrap();
    let scratch = common::root().join("target/powerpc-raw");
    std::fs::create_dir_all(&scratch).unwrap();
    let path = scratch.join("add3.bin");
    std::fs::write(&path, bytes).unwrap();
    let body = |code: &str| code[code.find('{').unwrap()..].to_owned();
    for byte_order in [ByteOrder::Big, ByteOrder::Little] {
        let mut raw = Binary::open_input(
            &path,
            None,
            &OpenOptions {
                cache: None,
                arch: None,
                member: None,
                unpack: None,
                raw: Some(RawOptions {
                    arch: RawArchitecture::PowerPc,
                    base: function.addr,
                    entries: Vec::new(),
                    byte_order,
                }),
            },
        )
        .unwrap();
        let code = raw.decompile(function.addr, None, None).unwrap();
        assert_eq!(body(&code), body(&expected), "{code}");
    }
}

/// Compiles C for the target into `object`; false when no compiler for it
/// is on PATH.
fn compile(source: &std::path::Path, object: &std::path::Path, flags: &[&str]) -> bool {
    Command::new("clang")
        .args(["--target=powerpc-linux-gnu", "-mhard-float"])
        .args(flags)
        .arg("-c")
        .arg(source)
        .arg("-o")
        .arg(object)
        .output()
        .is_ok_and(|output| output.status.success())
}

/// Compiles `source` for the target with debug information into an object
/// in `directory` and opens it; None when no compiler for it is on PATH.
fn object(directory: &str, source: &str, optimization: &str) -> Option<Binary> {
    let scratch = common::root().join("target").join(directory);
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let path = scratch.join("input.c");
    std::fs::write(&path, source).expect("a scratch file");
    let object = scratch.join("input.o");
    compile(&path, &object, &[optimization, "-g"])
        .then(|| Binary::open(&object).unwrap_or_else(|error| panic!("{error}")))
}

fn decompiled(binary: &mut Binary, name: &str) -> String {
    let address = binary.find(name).expect("a function").addr;
    binary
        .decompile(address, None, None)
        .unwrap_or_else(|error| panic!("{error}"))
}

/// A constant pooled in an object's read-only data right after the table
/// of addresses the code reaches it through, which a relocation writes.
/// Skipped without the compiler.
#[test]
fn powerpc_object_constants_past_relocated_words_are_read() {
    let Some(mut binary) = object(
        "powerpc-object-constants",
        "double scaled(double x) { return x * 3.25; }\n",
        "-O2",
    ) else {
        vlk_base::skip_test("the object constant check: no compiler for the target on PATH");
        return;
    };
    let code = decompiled(&mut binary, "scaled");
    assert!(code.contains("3.25e0"), "{code}");
}

/// A variadic function that returns a value in a pair of registers keeps
/// the parameters its declaration names. Skipped without the compiler.
#[test]
fn powerpc_variadic_functions_returning_pairs_keep_their_parameters() {
    let Some(mut binary) = object(
        "powerpc-variadic-pairs",
        "long long tripled(int count, ...) { return count * 3LL; }\n",
        "-O2",
    ) else {
        vlk_base::skip_test("the variadic pair check: no compiler for the target on PATH");
        return;
    };
    let code = decompiled(&mut binary, "tripled");
    assert!(code.contains("long long tripled(int count, ...)"), "{code}");
}

/// Position-independent code saves r30 on entry and restores it on return
/// around the table of addresses it keeps there: the pair is the
/// function's own bookkeeping, not a variable, even where the frame's
/// address escapes as a variadic function's does. Skipped without the
/// compiler.
#[test]
fn powerpc_table_register_saves_are_no_variables() {
    let Some(mut binary) = object(
        "powerpc-table-register-saves",
        "double first(int count, ...) {\n\
         __builtin_va_list list;\n\
         __builtin_va_start(list, count);\n\
         double value = __builtin_va_arg(list, double);\n\
         __builtin_va_end(list);\n\
         return value * count;\n\
         }\n",
        "-O0",
    ) else {
        vlk_base::skip_test("the table register check: no compiler for the target on PATH");
        return;
    };
    let code = decompiled(&mut binary, "first");
    assert!(!code.contains("[sp-8]"), "{code}");
}

/// Every whole decompile leaves out the functions an object stands for
/// by a call stub with no code: the script's and the comparison's too.
#[test]
fn whole_decompiles_leave_out_call_stubs_without_code() {
    let path = common::fixtures_dir().join("powerpc/memory.O2.o");
    let binary = Binary::open(&path).unwrap();
    let image = binary.image();
    let stubs: Vec<u64> = image
        .functions
        .keys()
        .copied()
        .filter(|address| !image.has_code(*address))
        .collect();
    let defined = image.functions.len() - stubs.len();
    assert!(!stubs.is_empty() && defined > 0);
    let script = format!(
        "const b = vlk.open({:?}); console.log(JSON.stringify(b.decompile().map(r => r.error)));",
        path.display().to_string()
    );
    let outcome = vlk::script::Engine::new().unwrap().run(&script, None);
    assert_eq!(outcome.error, None);
    let errors: Vec<Option<String>> = serde_json::from_str(outcome.output.trim()).unwrap();
    assert_eq!(errors, vec![None; defined]);
    let copy = common::root()
        .join("target")
        .join(format!("powerpc-stubs-{}.o", std::process::id()));
    std::fs::copy(&path, &copy).unwrap();
    let mut first = Binary::open(&path).unwrap();
    let mut second = Binary::open(&copy).unwrap();
    let report = vlk::compare::compare(&mut first, &mut second, false, None).unwrap();
    std::fs::remove_file(&copy).unwrap();
    assert!(report.failures.is_empty(), "{:?}", report.failures);
}
