use crate::common;

use common::printed;
use vlk::service::Binary;

fn object(source: &str, optimization: &str) -> Option<Binary> {
    common::compiler::object(
        "powerpc",
        &[
            "--target=powerpc-linux-gnu",
            "-mhard-float",
            optimization,
            "-g",
        ],
        source,
    )
}

/// A constant pooled in an object's read-only data right after the table
/// of addresses the code reaches it through, which a relocation writes.
#[test]
fn object_constants_past_relocated_words_are_read() {
    let Some(mut binary) = object("double scaled(double x) { return x * 3.25; }\n", "-O2") else {
        return;
    };
    let code = printed(&mut binary, "scaled");
    assert!(code.contains("3.25e0"), "{code}");
}

/// A float register holds a single as a double: what a library function
/// takes and returns in one is converted, not its bits taken.
#[test]
fn singles_of_library_calls_are_converted() {
    let source = "float sinf(float);\n\
         float constant(void) { return sinf(0.25f) + 1.0f; }\n\
         float passed(float x) { return sinf(x) + 1.0f; }\n\
         float alone(void) { return sinf(0.25f); }\n";
    for target in ["powerpc", "powerpc64le"] {
        let triple = format!("--target={target}-linux-gnu");
        let flags = [triple.as_str(), "-mhard-float", "-O2", "-fno-builtin"];
        let Some(mut binary) = common::compiler::object("powerpc", &flags, source) else {
            return;
        };
        let code = ["constant", "passed", "alone"].map(|name| printed(&mut binary, name));
        assert!(code[0].contains("sinf(2.5e-1"), "{target}: {}", code[0]);
        assert!(
            !code.concat().contains(".bits"),
            "{target}: {}",
            code.concat()
        );
    }
}

/// The word of the caller's frame that keeps the condition register for the return is no
/// argument, and the fields it copies are no values of the function.
#[test]
fn the_saved_condition_register_is_not_printed() {
    let source = "extern int g; int f(int);\n\
         int keeps(int a, int n) { int r = 0; _Bool b = a < 5, c = a > n;\n\
             for (int i = 0; i < n; i++) {\n\
                 r += f(i); if (b) r ^= 3; if (c) r += g; if (b || c) f(r); }\n\
             return r; }\n";
    let flags = ["--target=powerpc64le-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("condition", &flags, source) else {
        return;
    };
    let code = printed(&mut binary, "keeps");
    assert!(
        !code.contains("arg_8") && !code.contains("on entry"),
        "{code}"
    );
}

/// A comparison of two words keeps the condition register for the bits of one field of it.
#[test]
fn only_the_condition_bits_a_copy_is_read_for_are_printed() {
    let source = "int above(unsigned long long a, unsigned long long b) { return a > b; }\n";
    let flags = ["--target=powerpc-linux-gnu", "-O0"];
    let Some(mut binary) = common::compiler::object("condition-copy", &flags, source) else {
        return;
    };
    let code = printed(&mut binary, "above");
    assert!(!code.contains("on entry"), "{code}");
}

/// A function is declared with the types its debug information gives, and a value the
/// body keeps in the register of a `float` parameter loses no bits.
#[test]
fn single_parameters_are_declared_as_they_are() {
    let source = "float unrounded(float a, double b, int n) {\n\
                      double s = a; while (n-- > 0) s = s * b; return (float)s; }\n\
         float rounded(float a, float b, int n) { while (n-- > 0) a = a * b; return a; }\n\
         double product(float a, float b) { return (double)a * b; }\n";
    for target in ["powerpc", "powerpc64le"] {
        let triple = format!("--target={target}-linux-gnu");
        let flags = [
            triple.as_str(),
            "-mhard-float",
            "-O2",
            "-g",
            "-fno-unroll-loops",
        ];
        let Some(mut binary) = common::compiler::object("powerpc", &flags, source) else {
            return;
        };
        let unrounded = printed(&mut binary, "unrounded");
        assert!(
            unrounded.contains("float unrounded(float a, double b, int n)"),
            "{target}: {unrounded}"
        );
        assert!(unrounded.contains("double v"), "{target}: {unrounded}");
        let rounded = printed(&mut binary, "rounded");
        assert!(
            rounded.contains("float rounded(float a, float b, int n)"),
            "{target}: {rounded}"
        );
        assert!(
            ![&unrounded, &rounded]
                .iter()
                .any(|code| code.contains(".bits")),
            "{target}: {rounded}"
        );
        // C would multiply two singles as singles.
        let product = printed(&mut binary, "product");
        assert!(product.contains("(double)a"), "{target}: {product}");
    }
}

/// A variadic function that returns a value in a pair of registers keeps
/// the parameters its declaration names.
#[test]
fn variadic_functions_returning_pairs_keep_their_parameters() {
    let source = "long long tripled(int count, ...) { return count * 3LL; }\n";
    let Some(mut binary) = object(source, "-O2") else {
        return;
    };
    let code = printed(&mut binary, "tripled");
    assert!(code.contains("long long tripled(int count, ...)"), "{code}");
}

/// Position-independent code saves r30 on entry and restores it on return
/// around the table of addresses it keeps there: the pair is the
/// function's own bookkeeping, not a variable, even where the frame's
/// address escapes as a variadic function's does.
#[test]
fn table_register_saves_are_no_variables() {
    let source = "double first(int count, ...) {\n\
         __builtin_va_list list;\n\
         __builtin_va_start(list, count);\n\
         double value = __builtin_va_arg(list, double);\n\
         __builtin_va_end(list);\n\
         return value * count;\n\
         }\n";
    let Some(mut binary) = object(source, "-O0") else {
        return;
    };
    let code = printed(&mut binary, "first");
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
    let output = common::script(&format!(
        "JSON.stringify(vlk.open({path:?}).decompile().map(r => r.error))"
    ));
    let errors: Vec<Option<String>> = serde_json::from_str(&output).unwrap();
    assert_eq!(errors, vec![None; defined]);
    let scratch = common::scratch("powerpc-stubs");
    let copy = scratch.join("copy.o");
    std::fs::copy(&path, &copy).unwrap();
    let mut first = Binary::open(&path).unwrap();
    let mut second = Binary::open(&copy).unwrap();
    let report = vlk::compare::compare(&mut first, &mut second, false, None).unwrap();
    assert!(report.failures.is_empty(), "{:?}", report.failures);
}

/// Where the global offset table is within reach of one displacement, a stub of
/// position-independent code loads its slot with a single instruction.
#[test]
fn a_stub_that_reaches_its_slot_at_once_is_an_import() {
    let object = common::compiler::assembled_file(
        "short-stub-object",
        "powerpc-linux-gnu",
        ".globl run\n.type run,@function\nrun:\nstwu 1, -16(1)\nmflr 0\nstw 0, 20(1)\nstw 30, 8(1)\n\
         bcl 20, 31, .Lhere\n.Lhere: mflr 30\naddis 30, 30, _GLOBAL_OFFSET_TABLE_-.Lhere@ha\n\
         addi 30, 30, _GLOBAL_OFFSET_TABLE_-.Lhere@l\nli 3, 7\nli 4, 9\nbl outside@plt\naddi 3, 3, 1\n\
         lwz 30, 8(1)\nlwz 0, 20(1)\nmtlr 0\naddi 1, 1, 16\nblr\n.size run, .-run\n",
    );
    let path = common::compiler::link(
        "short-stub",
        &["-shared", "-z", "max-page-size=4096"],
        &[&object],
    );
    let mut binary = Binary::open(&path).expect("a library");
    let functions = &binary.image().functions;
    let stubs = functions
        .values()
        .filter(|function| function.is_import_stub());
    let names: Vec<_> = stubs.filter_map(|stub| stub.name.clone()).collect();
    assert_eq!(names, ["outside"]);
    let code = common::printed(&mut binary, "run");
    assert!(code.contains("outside(7, 9)"), "{code}");
}
