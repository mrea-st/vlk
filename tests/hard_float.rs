use crate::common;

use std::path::Path;
use std::process::Command;

use vlk::service::Binary;

const FUNCTIONS: [&str; 14] = [
    "fscale",
    "mixed",
    "backfill",
    "many",
    "pile",
    "words",
    "narrow",
    "widen",
    "compare",
    "split",
    "spread",
    "keep",
    "call_all",
    "call_pile",
];

/// Without debug information the parameters come in the order of their
/// registers, the core ones first, and a float register the code leaves
/// unread below the last one it reads takes a float too: these call each
/// such function with the source's arguments in that order. A structure of
/// floats or doubles comes back as one vlk declares, with members in order.
const REGISTER_ORDER: &str = "
struct halves { float lo, hi; };
struct triple { double a, b, c; };
static struct halves source_split(double x) {
    struct vlk_floats2 r = split(x);
    return (struct halves){ r.f0, r.f1 };
}
static struct triple source_spread(double y, float x) {
    struct vlk_doubles3 r = spread(y, x);
    return (struct triple){ r.f0, r.f1, r.f2 };
}
static double source_mixed(float a, double b, float c, int n) { return mixed(n, a, c, b); }
static float source_backfill(float a, double b, float c, double d, float e) {
    return backfill(a, c, b, d, e);
}
static double source_many(double a, double b, double c, double d, double e, double f, double g,
                          double h, double i, int j, float k) {
    return many(j, a, b, c, d, e, f, g, h, i, k);
}
static float source_pile(float a, float b, float c, float d, float e, float f, float g, float h,
                         float i, float j, float k, float l, float m, float n, float o, float p,
                         float q, int r) {
    return pile(r, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q);
}
static double source_words(long long v, float f, int i, double d, long long w) {
    return words(v, i, f, 0.0f, d, w);
}
#define mixed source_mixed
#define backfill source_backfill
#define many source_many
#define pile source_pile
#define words source_words
#define split source_split
#define spread source_spread
";

/// Calls every function on values that reach each kind of result,
/// infinities and NaNs among them, and prints what each returns; the
/// functions that call the others run on a few finite values.
fn driver() -> String {
    let doubles = [
        "0.0",
        "-0.0",
        "1.0",
        "-2.5",
        "1e300",
        "-1e-300",
        "3.0",
        "INFINITY",
        "-INFINITY",
        "NAN",
    ];
    let finite = ["0.0", "1.0", "-2.5", "3.0", "100.25"];
    // The sign of a NaN is not part of a result IEEE 754 fixes.
    let mut main = String::from(
        "float kept;\nstatic void show(double value) { if (value != value) puts(\"nan\"); else printf(\"%a\\n\", value); }\nint main(void) {\n",
    );
    let mut line = |text: String| {
        main.push_str(&text);
        main.push('\n');
    };
    for a in doubles {
        line(format!("show(narrow({a}));"));
        line(format!("show(widen((float){a}));"));
        line(format!(
            "{{ struct halves h = split({a}); show(h.lo); show(h.hi); }}"
        ));
        for b in doubles {
            line(format!("show(fscale((float){a}, (float){b}));"));
            line(format!("show(mixed((float){a}, {b}, (float){b}, 7));"));
            line(format!(
                "show(backfill((float){a}, {b}, (float){b}, {a}, 0.25f));"
            ));
            line(format!("printf(\"%d\\n\", compare({a}, (float){b}));"));
            line(format!(
                "show(many({a}, {b}, {a}, {b}, {a}, {b}, {a}, {b}, {a}, 9, (float){b}));"
            ));
            line(format!(
                "show(pile((float){a}, (float){b}, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, (float){b}, -3));"
            ));
            line(format!("show(words(1LL << 40, (float){a}, 3, {b}, -5));"));
            line(format!(
                "{{ struct triple t = spread({a}, (float){b}); show(t.a); show(t.b); show(t.c); }}"
            ));
            line(format!("keep((float){a}, (float){b}); show(kept);"));
        }
    }
    for a in finite {
        line(format!("show(call_pile((float){a}));"));
        for b in finite {
            line(format!("show(call_all({a}, (float){b}));"));
        }
    }
    main.push_str("return 0;\n}\n");
    main
}

fn run(source: &Path, executable: &Path) -> String {
    let output = common::compiler::run(
        Command::new("clang")
            .args(["-std=c17", "-O0", "-ffp-contract=off", "-o"])
            .arg(executable)
            .arg(source)
            .arg("-lm"),
        None,
    );
    assert!(
        output.status.success(),
        "{}: {}",
        source.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new(executable).output().expect("run program");
    assert!(
        output.status.success(),
        "{}: {output:?}",
        executable.display()
    );
    String::from_utf8(output.stdout).expect("printed text")
}

/// Code built for the VFP variant of the ARM procedure call standard passes
/// floats in s0 to s15 and doubles in d0 to d7, filling a single register a
/// double's alignment skipped and spilling to the stack once they run out;
/// the printed C takes and returns the declared floats and computes what
/// the original source does. Without debug information the code itself
/// shows which registers hold floats and doubles.
#[test]
fn hard_float_code_takes_and_returns_floats_in_float_registers() {
    let scratch = common::root().join("target/hard-float-tests");
    std::fs::create_dir_all(&scratch).expect("create scratch directory");
    let case = common::root().join("tests/cases/hard_float.c");
    let source = std::fs::read_to_string(&case).expect("read case");
    let prelude = "#include <math.h>\n#include <stdio.h>\n";
    let reference = scratch.join("reference.c");
    std::fs::write(&reference, format!("{prelude}{source}{}", driver())).expect("write reference");
    let expected = run(&reference, &scratch.join("reference"));
    let mut compiled = 0;
    for (target, mode) in [
        ("armv7-unknown-linux-gnueabihf", "-marm"),
        ("thumbv7-unknown-linux-gnueabihf", "-mthumb"),
    ] {
        for (level, debug) in ["-O0", "-O2"]
            .into_iter()
            .flat_map(|level| [(level, "-g"), (level, "-g0")])
        {
            let tag = format!("{target}{mode}{level}{debug}");
            let object = scratch.join(format!("{tag}.o"));
            let mut compiler = Command::new("clang");
            compiler
                .arg(format!("--target={target}"))
                .args([
                    "-c",
                    "-fno-pic",
                    "-fno-inline",
                    "-ffp-contract=off",
                    "-mfloat-abi=hard",
                    mode,
                    level,
                ])
                .arg(&case)
                .arg("-o")
                .arg(&object)
                .arg(debug);
            if !common::compiler::run(&mut compiler, None).status.success() {
                vlk_base::skip_test(format!("no compiler for {target} on PATH"));
                continue;
            }
            let mut binary = Binary::open(&object).expect("open object");
            let mut code = String::new();
            for function in FUNCTIONS {
                let address = binary.find(function).expect("function exists").addr;
                let printed = binary.decompile(address, None, None).expect("decompile");
                assert!(!printed.contains("unsupported"), "{tag}: {printed}");
                code.push_str(&printed);
            }
            // Without debug information a function returns no float where
            // no caller reads the one its code last writes, and a structure
            // where they read more than one.
            if debug == "-g0" {
                for prototype in [
                    "struct vlk_floats2 split(double a0) {",
                    "struct vlk_doubles3 spread(double a0, float a1) {",
                ] {
                    assert!(code.contains(prototype), "{tag}: {prototype}\n{code}");
                }
                let keep = code
                    .lines()
                    .find(|line| line.ends_with(" keep(float a0, float a1) {"));
                assert!(
                    keep.is_some_and(
                        |line| !line.starts_with("float") && !line.starts_with("double")
                    ),
                    "{tag}: {keep:?}"
                );
            }
            let printed = scratch.join(format!("{tag}.c"));
            let order = if debug == "-g" { "" } else { REGISTER_ORDER };
            std::fs::write(
                &printed,
                format!(
                    "{prelude}{}{order}{}",
                    vlk::render::combine(&code),
                    driver()
                ),
            )
            .expect("write printed C");
            assert_eq!(
                run(&printed, &scratch.join(&tag)),
                expected,
                "{tag}: {}",
                printed.display()
            );
            compiled += 1;
        }
    }
    if compiled == 0 {
        vlk_base::skip_test("no compiler for a hard-float ARM target on PATH");
    }
}
