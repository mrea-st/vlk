use crate::common;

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
        .decompile(address, None)
        .unwrap_or_else(|error| panic!("{error}"))
}

/// The debug information's pointers to functions keep their parameters and
/// results, in parameters and members alike.
#[test]
fn debug_information_function_pointers_keep_their_types() {
    let Some(mut binary) =
        common::compiler::object("debug-information-function", &["-O2", "-g"], SOURCE)
    else {
        return;
    };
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
    let Some(mut binary) = common::compiler::object(
        "calls-through-declared",
        &["-O2", "-g"],
        "typedef short (*narrow_fn)(int);\n\
         struct ops { int tag; narrow_fn narrow; };\n\
         int pass_first(int x, narrow_fn f) { return f(x) + 1; }\n\
         int pass_member(int x, struct ops *o) { return o->narrow(x) + 1; }\n",
    ) else {
        return;
    };
    for (name, call) in [("pass_first", "f(x)"), ("pass_member", "o->narrow(x)")] {
        let code = decompiled(&mut binary, name);
        assert!(code.contains(call), "{code}");
        assert!(!code.contains("(*)()"), "{code}");
    }
}

/// A pointer still in its register where it is called is passed to the function it points
/// to only where its type declares a parameter.
#[test]
fn a_called_parameter_is_passed_where_its_type_declares_a_parameter() {
    let source = "void itself(void (*f)(void *)) { f((void *)f); }\n\
                  void nothing(void (*f)(void)) { f(); }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("called-parameter", &flags, source) else {
            continue;
        };
        for (name, call) in [("itself", "    f((void *)f);"), ("nothing", "    f();")] {
            let code = decompiled(&mut binary, name);
            assert!(code.contains(call), "{target}\n{code}");
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
        }
    }
}

/// A function returned as the pointer its own type declares converts
/// without a cast. Skipped without a compiler for the target.
#[test]
fn functions_of_the_declared_type_return_without_a_cast() {
    let text = "static int twice(int x) { return x * 2; }\n\
         static int square(int x) { return x * x; }\n\
         int (*pick(int which))(int) { return which == 0 ? twice : square; }\n";
    let Some(mut binary) = common::compiler::object(
        "functions-declared-type",
        &["--target=x86_64-unknown-linux-gnu", "-O2", "-g"],
        text,
    ) else {
        return;
    };
    let code = decompiled(&mut binary, "pick");
    assert!(
        code.contains("return (which == 0 ? twice : square);"),
        "{code}"
    );
}
