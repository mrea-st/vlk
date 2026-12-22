use crate::common;

use std::process::Command;

use vlk::service::Binary;

const SOURCE: &str = "\
typedef short (*narrow_fn)(int);
struct ops { int tag; narrow_fn narrow; unsigned char (*byte)(int, int); };
int via_param(narrow_fn f, int x) { return f(x) + 1; }
int via_member(struct ops *o, int x) { return o->narrow(x) + o->byte(x, 2); }
narrow_fn which(narrow_fn *table, int x) { return table[x]; }
";

fn decompiled(binary: &mut Binary, name: &str) -> String {
    let address = binary.find(name).expect("a function").addr;
    binary
        .decompile(address, None, None)
        .unwrap_or_else(|error| panic!("{error}"))
}

/// The debug information's pointers to functions keep their parameters and
/// results, in parameters and members alike.
#[test]
fn debug_information_function_pointers_keep_their_types() {
    let scratch = common::root().join("target/function-pointer-types");
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let source = scratch.join("input.c");
    let object = scratch.join("input.o");
    common::compiler::compile_file(
        Command::new("clang")
            .args(["-O2", "-g", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object),
        &source,
        SOURCE,
    );
    let mut binary = Binary::open(&object).unwrap_or_else(|error| panic!("{error}"));
    let code = decompiled(&mut binary, "via_param");
    assert!(code.contains("via_param(short (*f)(int), int x)"), "{code}");
    let code = decompiled(&mut binary, "via_member");
    assert!(code.contains("short (*narrow)(int);"), "{code}");
    assert!(code.contains("unsigned char (*byte)(int, int);"), "{code}");
    let code = decompiled(&mut binary, "which");
    assert!(code.contains("short (**table)(int)"), "{code}");
}

/// A call through a pointer the debug information declares passes every
/// parameter it declares, also one the caller left in its register, and
/// calls the pointer as its type declares it.
#[test]
fn calls_through_declared_pointers_pass_their_parameters() {
    let scratch = common::root().join("target/function-pointer-arguments");
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let source = scratch.join("input.c");
    let object = scratch.join("input.o");
    common::compiler::compile_file(
        Command::new("clang")
            .args(["-O2", "-g", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object),
        &source,
        "typedef short (*narrow_fn)(int);\n\
         struct ops { int tag; narrow_fn narrow; };\n\
         int pass_first(int x, narrow_fn f) { return f(x) + 1; }\n\
         int pass_member(int x, struct ops *o) { return o->narrow(x) + 1; }\n",
    );
    let mut binary = Binary::open(&object).unwrap_or_else(|error| panic!("{error}"));
    for (name, call) in [("pass_first", "f(x)"), ("pass_member", "o->narrow(x)")] {
        let code = decompiled(&mut binary, name);
        assert!(code.contains(call), "{code}");
        assert!(!code.contains("(*)()"), "{code}");
    }
}

/// A function returned as the pointer its own type declares converts
/// without a cast. Skipped without a compiler for the target.
#[test]
fn functions_of_the_declared_type_return_without_a_cast() {
    let compiler =
        std::env::var_os("VLK_TEST_CC").map_or_else(|| "clang".into(), std::path::PathBuf::from);
    let scratch = common::root().join("target/function-pointer-returns");
    std::fs::create_dir_all(&scratch).expect("a scratch directory");
    let source = scratch.join("input.c");
    let object = scratch.join("input.o");
    std::fs::write(
        &source,
        "static int twice(int x) { return x * 2; }\n\
         static int square(int x) { return x * x; }\n\
         int (*pick(int which))(int) { return which == 0 ? twice : square; }\n",
    )
    .expect("a scratch file");
    let built = Command::new(&compiler)
        .args(["--target=x86_64-unknown-linux-gnu", "-O2", "-g", "-c"])
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .status()
        .is_ok_and(|status| status.success());
    if !built {
        vlk_base::skip_test("the function return check: no compiler for the target on PATH");
        return;
    }
    let mut binary = Binary::open(&object).unwrap_or_else(|error| panic!("{error}"));
    let code = decompiled(&mut binary, "pick");
    assert!(
        code.contains("return (which == 0 ? twice : square);"),
        "{code}"
    );
}
