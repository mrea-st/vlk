use crate::common;

use std::fs;
use std::process::Command;

use vlk::service::Binary;

#[test]
fn stripped_main_is_found_in_the_cli_and_scripts() {
    let directory = common::scratch("output-polish-errors");
    let source = directory.join("input.c");
    fs::write(&source, "int main(void) { return 0; }\n").unwrap();
    let executable = directory.join("input");
    let output = Command::new("clang")
        .arg(&source)
        .arg("-o")
        .arg(&executable)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let binary = Binary::open(&executable).unwrap();
    assert!(!binary.image().stripped);
    assert!(
        !binary
            .find("missing_function")
            .unwrap_err()
            .to_string()
            .contains("stripped")
    );
    assert!(
        Command::new("strip")
            .arg(&executable)
            .status()
            .unwrap()
            .success()
    );
    let mut binary = Binary::open(&executable).unwrap();
    assert!(binary.image().stripped);
    let address = binary.find("main").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("int main(void)"), "{code}");
    common::compiler::run_c("stripped-main", &code);
}

#[cfg(target_os = "macos")]
#[test]
fn string_arguments_recompile_with_apple_stack_varargs() {
    let program = common::Program::default();
    let Some(mut binary) = common::compiler::object(
        "apple-string-arguments",
        &["--target=arm64-apple-macos11", "-O1", "-g", "-fno-builtin"],
        r#"
extern int snprintf(char *, unsigned long, const char *, ...);
extern char *strcpy(char *, const char *);
int format(char *dst, const char *text) {
    return snprintf(dst, 64, "value: %s %d %lld", text, -7, 1234567890123LL);
}
char *copy(char *dst) { return strcpy(dst, "copied"); }
int main(void) { return 0; }
"#,
    ) else {
        return;
    };
    let mut functions = String::new();
    for name in ["format", "copy"] {
        let address = binary.find(name).unwrap().addr;
        let code = program.decompile(&mut binary, address, None).unwrap();
        assert!(!code.contains("/* undefined */"), "{code}");
        assert!(!code.contains("(const char *)\""), "{code}");
        assert!(!code.contains("(char *)\""), "{code}");
        functions.push_str(&code);
    }
    let functions = program.joined(&functions);
    let driver = format!(
        r#"
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
{functions}
int main(void) {{
    char actual[64], expected[64];
    const char *inputs[] = {{"", "auto", "never", "a%sb"}};
    for (unsigned i = 0; i < sizeof(inputs) / sizeof(inputs[0]); ++i) {{
        int a = format(actual, inputs[i]);
        int b = snprintf(expected, sizeof(expected), "value: %s %d %lld", inputs[i], -7, 1234567890123LL);
        if (a != b || strcmp(actual, expected)) return 1;
    }}
    if (copy(actual) != actual || strcmp(actual, "copied")) return 2;
    return 0;
}}
"#
    );
    common::compiler::run_c("string-arguments-recompile", &driver);
}

fn named_function(fixture: &str, name: &str) -> String {
    let mut binary = Binary::open(&common::fixtures_dir().join(fixture)).expect("a fixture");
    let address = binary
        .image()
        .functions
        .values()
        .find(|function| function.name.as_deref() == Some(name))
        .expect("a named function")
        .addr;
    binary
        .decompile(address, None)
        .expect("the function's code")
}

#[test]
fn go_results_types_and_returned_strings_read_by_name() {
    for fixture in ["go_probe_arm64", "go_probe_arm64_1_27"] {
        let callee = named_function(fixture, "main.divmod");
        assert!(
            callee.contains("struct vlk_results2 { int64_t r0; int64_t r1; };")
                && callee.contains("struct vlk_results2 main_divmod(int64_t a0, int64_t a1) {")
                && callee.contains("return (struct vlk_results2){ "),
            "{fixture}: {callee}"
        );
        let caller = named_function(fixture, "main.main");
        assert!(
            caller.contains("struct vlk_results2 main_divmod(int64_t a0, int64_t a1);")
                && caller.contains("results = main_divmod(7, 3);")
                && caller.contains("= results.r1;"),
            "{fixture}: {caller}"
        );
        assert!(
            !caller.contains("also returned by the call"),
            "{fixture}: {caller}"
        );
        let returned = named_function(fixture, "runtime.debugCallCheck");
        assert!(
            returned.contains(
                "return (struct vlk_results2){ (uintptr_t)\"executing on Go runtime stack\", 29 };"
            ),
            "{fixture}: {returned}"
        );
        let switched = named_function(fixture, "runtime.preprintpanics.func1");
        let declared = switched
            .lines()
            .find_map(|line| line.strip_prefix("extern ")?.split_once(" type_string;"))
            .map(|(ty, _)| ty)
            .expect("a declaration of the type");
        let numbered = |ty: &str| {
            ty.strip_prefix("struct S")
                .is_some_and(|number| number.parse::<u32>().is_ok())
        };
        assert!(
            switched.contains("== (uintptr_t)&type_string")
                && if fixture == "go_probe_arm64_1_27" {
                    numbered(declared)
                } else {
                    declared == "uint8_t"
                },
            "{fixture}: {switched}"
        );
    }
    // A method no call names returns what the method table of its type
    // says: a string, in two registers.
    for fixture in ["go_probe_arm64", "go_probe_arm64_1_27", "go_stripped"] {
        let method = named_function(fixture, "runtime.errorString.Error");
        assert!(
            method.contains("struct vlk_results2 runtime_errorString_Error("),
            "{fixture}: {method}"
        );
    }
    // A method that returns the string it is called on takes both of its
    // words as parameters.
    for fixture in ["go_probe_arm64", "go_probe_arm64_1_27"] {
        let method = named_function(fixture, "runtime.plainError.Error");
        assert!(
            method
                .contains("struct vlk_results2 runtime_plainError_Error(int64_t a0, int64_t a1) {")
                && method.contains("return (struct vlk_results2){ a0, a1 };"),
            "{fixture}: {method}"
        );
    }
    for (fixture, function, table) in [
        (
            "go_probe_arm64",
            "runtime.mapKeyError2",
            "itab_runtime_errorString_error",
        ),
        (
            "go_probe_arm64_1_27",
            "internal/runtime/maps.mapKeyError2",
            "itab_maps_unhashableTypeError_error",
        ),
    ] {
        let code = named_function(fixture, function);
        assert!(
            // The error it returns is the table and the value; the count
            // comes from a caller that hands both on to another function.
            code.contains(&format!(
                "return (struct vlk_results2){{ (uintptr_t)&{table}, "
            )) && code.contains(&format!("extern uint8_t {table};")),
            "{fixture}: {code}"
        );
    }
}

/// `allocMSpanLocked` takes one register, and is in a cycle of calls with those that report
/// its failures.
#[test]
fn a_function_in_a_cycle_of_calls_takes_what_its_code_reads() {
    let code = named_function("go_probe_arm64_1_27", "runtime.(*mheap).allocSpan");
    assert!(
        code.contains("(uint64_t)runtime___mheap__allocMSpanLocked((uint8_t *)local_0);"),
        "{code}"
    );
}

/// A value of two words comes back in two registers under the System V
/// and `AArch64` conventions, as a Rust slice does.
#[test]
fn a_value_returned_in_two_registers_is_a_structure_of_both() {
    for fixture in ["rust_demo", "rust_demo_arm64"] {
        let callee = named_function(
            fixture,
            "<gimli::read::abbrev::Attributes as core::ops::deref::Deref>::deref",
        );
        assert!(
            callee.contains("struct vlk_results2 Attributes__deref(")
                && callee.contains("return (struct vlk_results2){ "),
            "{fixture}: {callee}"
        );
        let caller = named_function(
            fixture,
            "addr2line::function::name_entry::<gimli::read::endian_slice::EndianSlice<gimli::endianity::LittleEndian>>",
        );
        assert!(
            caller.contains("results = Attributes__deref(") && caller.contains("= results.r1;"),
            "{fixture}: {caller}"
        );
    }
    // Debug information made for line numbers alone names no type: the
    // function is not taken to return nothing.
    let code = named_function(
        "rust_demo",
        "<std::backtrace_rs::symbolize::gimli::elf::Object>::section",
    );
    assert!(
        code.contains("struct vlk_results2 Object__section("),
        "{code}"
    );
}

/// With debug information, a constant place inside a global array or structure
/// reads and writes as its element or member.
#[test]
fn global_elements_and_members_are_named() {
    let text = "int table[4];\nstruct pair { int a, b; } pr;\n\
         int get(void) { return table[1] + pr.b; }\nvoid put(int v) { table[3] = v; pr.b = v; }\n";
    let Some(mut binary) = common::compiler::object(
        "global-elements-members",
        &["--target=x86_64-linux-gnu", "-O2", "-g"],
        text,
    ) else {
        return;
    };
    for (function, expected) in [
        ("get", &["table[1]", "pr.b"][..]),
        ("put", &["table[3] = v;", "pr.b = v;"]),
    ] {
        let address = binary.find(function).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        for text in expected {
            assert!(code.contains(text), "{function}:\n{code}");
        }
    }
}

/// Without debug information, the symbol table still gives a datum's size: words
/// read inside it at whole steps of one width are elements of it, whether the
/// object defines it or another module does.
#[test]
fn places_inside_a_sized_symbol_are_its_elements() {
    let text = "int table[4];\nextern int outside[4];\n\
         int get(void) { return table[0] + table[1] + outside[2]; }\n\
         void put(int v) { table[3] = v; }\n";
    let Some(mut binary) = common::compiler::object(
        "places-inside-sized",
        &["--target=x86_64-linux-gnu", "-O2", "-fno-pic"],
        text,
    ) else {
        return;
    };
    for (function, expected) in [
        ("get", &["table[0]", "table[1]", "outside[2]"][..]),
        ("put", &["table[3] = a0;"]),
    ] {
        let address = binary.find(function).unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        for text in expected {
            assert!(code.contains(text), "{function}:\n{code}");
        }
        assert!(
            code.contains("extern uint32_t table[];"),
            "{function}:\n{code}"
        );
    }
}

/// C lets one file define a static function named like a function another file takes
/// from a library.
#[test]
fn a_static_function_named_like_an_import_is_another_function() {
    let target = "--target=x86_64-unknown-linux-gnu";
    let built = |name: &str, source: &str| {
        common::compiler::object_file(name, &[target, "-O1", "-fPIC"], source)
            .expect("an object for x86-64")
    };
    let library = common::compiler::link(
        "same-name-library",
        &["-shared"],
        &[&built(
            "same-name-imported",
            "double measure(double x) { return x * 2; }",
        )],
    );
    let image = common::compiler::link(
        "same-name-image",
        &["-shared"],
        &[
            &built(
                "same-name-static",
                "__attribute__((noinline)) static int measure(int *x) { return ++*x; }\n\
                 int own(int *x) { return measure(x) + 1; }",
            ),
            &built(
                "same-name-caller",
                "double measure(double);\ndouble other(double x) { return measure(x) + 1; }",
            ),
            &library,
        ],
    );
    let mut binary = vlk::service::Binary::open(&image).unwrap();
    let mut printed = |name: &str| {
        let address = binary.find(name).unwrap().addr;
        binary.decompile(address, None).unwrap()
    };
    let own = printed("own");
    assert!(
        own.contains("measure_") && !own.contains("measure("),
        "{own}"
    );
    let other = printed("other");
    assert!(other.contains("double measure("), "{other}");
}
