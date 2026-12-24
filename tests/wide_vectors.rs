//! Vectors of 32 and 64 bytes that x86-64 functions pass in one register.

use crate::common;

const TARGETS: [&str; 2] = [
    "--target=x86_64-linux-gnu",
    "--target=x86_64-pc-windows-msvc",
];

/// The bytes of a vector and the option for the registers that hold it.
const WIDTHS: [(usize, &str); 2] = [(32, "-mavx2"), (64, "-mavx512f")];

/// Each function that starts with `use_` takes a pointer to numbers and `from`.
const SOURCE: &str = "\
    typedef long long wide __attribute__((vector_size(BYTES), aligned(8)));\n\
    typedef wide loaded(const long long *);\n\
    wide sum(wide a, wide b) { return a * 3 + b; }\n\
    wide from(const long long *p) { return *(const wide *)p; }\n\
    wide passed(const long long *p) { return from(p + 1); }\n\
    wide either(const long long *p) { return p[0] == 5 ? from(p + 2) : *(const wide *)p - 1; }\n\
    void use_sum(long long *p) { *(wide *)p = sum(*(wide *)p, *(wide *)(p + 3)) ^ 5; }\n\
    void use_from(long long *p) { *(wide *)p = from(p + 3) ^ 5; }\n\
    void use_passed(long long *p) { *(wide *)p = passed(p + 3) - 9; }\n\
    void use_either(long long *p) { *(wide *)p = either(p) + either(p + 1); }\n\
    void use_pointer(long long *p, loaded *f) { *(wide *)p = f(p + 3) ^ 5; }\n\
    void use_twice(long long *p, loaded *f) { wide a = f(p + 1); *(wide *)p = f(p + 3) * a; }\n";

fn source(bytes: usize) -> String {
    SOURCE.replace("BYTES", &bytes.to_string())
}

fn names(prefix: &str) -> impl Iterator<Item = &'static str> {
    let functions = SOURCE.lines().filter(|line| line.contains(") {"));
    let names = functions.filter_map(|line| line.split_once('(')?.0.rsplit_once(' '));
    let names: Vec<&str> = names.map(|(_, name)| name).collect();
    let prefix = prefix.to_owned();
    names
        .into_iter()
        .filter(move |name| name.starts_with(&prefix))
}

fn driver() -> String {
    let calls: String = names("use_")
        .map(|name| {
            format!(
                "for (int i = 0; i < 24; i++) p[i] = i * 0x100000001 + 5;\n\
                 ((void (*)(void *, void *)){name})(p, (void *){from});\n\
                 for (int i = 0; i < 24; i++) printf(\"{name} %d %llx\\n\", i, p[i]);\n",
                from = "from"
            )
        })
        .collect();
    format!("#include <stdio.h>\nint main(void) {{ long long p[24];\n{calls}return 0; }}\n")
}

/// Every lane of a vector reaches the caller, whether it names the function or has a pointer
/// to it: the printed functions compute what the source does.
#[test]
fn every_lane_a_call_returns_is_handed_on() {
    let program = common::Program::default();
    let flags = ["-Wno-psabi", "-Wno-incompatible-pointer-types"];
    for (bytes, registers) in WIDTHS {
        let source = source(bytes);
        let expected =
            common::compiler::run_c_with("wide-source", &flags, &format!("{source}{}", driver()));
        for target in TARGETS {
            for (level, debug) in [("-O1", "-g0"), ("-O2", "-g0"), ("-O2", "-gdwarf")] {
                let options = [
                    target,
                    registers,
                    level,
                    debug,
                    "-ffreestanding",
                    "-fno-inline",
                ];
                let Some(mut binary) = common::compiler::object("wide-calls", &options, &source)
                else {
                    continue;
                };
                let mut code = String::new();
                for name in names("") {
                    let address = binary.find(name).unwrap().addr;
                    code.push_str(&program.decompile(&mut binary, address, None).unwrap());
                }
                for loss in ["also returned by", "undefined"] {
                    assert!(!code.contains(loss), "{options:?}\n{code}");
                }
                let printed = format!("{}{}", program.joined(&code), driver());
                let printed = common::compiler::run_c_with("wide-printed", &flags, &printed);
                assert_eq!(printed, expected, "{options:?}\n{code}");
            }
        }
    }
}

/// The type is that of the vector, where the function makes it as where its callers read it,
/// and a function that works on vectors and returns none is not given one.
#[test]
fn a_vector_result_is_as_wide_as_its_register() {
    let kept = "\
        long long total(const long long *p, int n) {\n\
            long long s = 0;\n\
            for (int i = 0; i < n; i++) s += p[i];\n\
            return s;\n\
        }\n\
        double scaled(const double *p, int n) {\n\
            double s = 0;\n\
            for (int i = 0; i < n; i++) s += p[i] * 3;\n\
            return s;\n\
        }\n\
        void copied(wide *p, const wide *q) { *p = *q; }\n";
    for (bytes, registers) in WIDTHS {
        let ty = format!("vlk_vector{}", bytes * 8);
        let source = format!("{}{kept}", source(bytes));
        for target in TARGETS {
            let options = [
                target,
                registers,
                "-O2",
                "-ffast-math",
                "-ffreestanding",
                "-fno-inline",
            ];
            let Some(mut binary) = common::compiler::object("wide-results", &options, &source)
            else {
                continue;
            };
            for name in ["sum", "from", "passed", "either"] {
                let code = common::printed(&mut binary, name);
                assert!(
                    code.contains(&format!("\n{ty} {name}(")),
                    "{options:?}\n{code}"
                );
            }
            for (name, declared) in [
                ("total", "int64_t total("),
                ("scaled", "double scaled("),
                ("copied", " copied("),
            ] {
                let code = common::printed(&mut binary, name);
                assert!(code.contains(declared), "{options:?}\n{code}");
                assert!(!code.contains(&ty), "{options:?}\n{code}");
            }
            let code = common::printed(&mut binary, "use_pointer");
            assert!(
                code.contains(&format!("({ty} (*)())")),
                "{options:?}\n{code}"
            );
        }
    }
}

/// Code built without the wide registers passes such a vector in other places than its type
/// alone tells, so that the declared type is given no value it does not have.
#[test]
fn a_wide_vector_in_narrow_registers_is_not_taken_for_one() {
    let options = [
        TARGETS[0],
        "-O2",
        "-g",
        "-w",
        "-ffreestanding",
        "-fno-inline",
    ];
    let Some(mut binary) = common::compiler::object("narrow-code", &options, &source(32)) else {
        return;
    };
    let code = common::printed(&mut binary, "use_sum");
    assert!(!code.contains("union { uint64_t words[4]"), "{code}");
}

/// A caller finds functions in a table that return zmm1 and zmm2. Each is declared with
/// those two and none of the registers it worked with, as the call through the table has it.
#[test]
fn go_assembly_returns_whole_registers_through_a_table() {
    let package = "internal/runtime/gc/scan.";
    let pair = "struct vlk_results_vector512_vector512";
    for (version, expanders) in [("go1.26", ""), ("go1.27", package)] {
        let mut binary = common::fixture(format!("compilers/go_probe.{version}"));
        for number in [1, 2, 3, 14, 24, 30, 64] {
            let code = common::printed(&mut binary, &format!("{expanders}expandAVX512_{number}"));
            let name = format!("{expanders}expandAVX512_{number}").replace(['/', '.'], "_");
            let declared = format!("\n{pair} {name}(");
            assert!(code.contains(&declared), "{version}\n{code}");
            assert!(!code.contains("undefined"), "{version}\n{code}");
            common::compiler::compiles("wide-expanders", &code);
        }
        let code = common::printed(&mut binary, &format!("{package}scanSpanPackedAVX512"));
        assert!(
            code.contains(&format!("({pair} (*)())")),
            "{version}\n{code}"
        );
        for part in 0..8 {
            for register in ["r0", "r1"] {
                assert!(
                    code.contains(&format!("results.{register}[{part}]")),
                    "{code}"
                );
            }
        }
        for loss in ["also returned by", "undefined"] {
            assert!(!code.contains(loss), "{version}\n{code}");
        }
        common::compiler::compiles("wide-caller", &code);
    }
}
