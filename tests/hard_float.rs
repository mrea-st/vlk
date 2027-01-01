use crate::common;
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

/// Code built for the VFP variant of the ARM procedure call standard passes
/// floats in s0 to s15 and doubles in d0 to d7, filling a single register a
/// double's alignment skipped and spilling to the stack once they run out;
/// the printed C takes and returns the declared floats and computes what
/// the original source does. Without debug information the code itself
/// shows which registers hold floats and doubles.
#[test]
fn hard_float_code_takes_and_returns_floats_in_float_registers() {
    let program = common::Program::default();
    let source = std::fs::read_to_string(common::root().join("tests/cases/hard_float.c"))
        .expect("read case");
    let prelude = "#include <math.h>\n#include <stdio.h>\n";
    let run = |program: &str| {
        common::compiler::run_c_with(
            "hard-float",
            &["-ffp-contract=off"],
            &format!("{prelude}{program}{}", driver()),
        )
    };
    let expected = run(&source);
    for (target, mode) in [
        ("armv7-unknown-linux-gnueabihf", "-marm"),
        ("thumbv7-unknown-linux-gnueabihf", "-mthumb"),
    ] {
        for (level, debug) in ["-O0", "-O2"]
            .into_iter()
            .flat_map(|level| [(level, "-g"), (level, "-g0")])
        {
            let tag = format!("{target}{mode}{level}{debug}");
            let Some(mut binary) = common::compiler::object(
                "hard-float",
                &[
                    &format!("--target={target}"),
                    "-fno-pic",
                    "-fno-inline",
                    "-ffp-contract=off",
                    "-mfloat-abi=hard",
                    mode,
                    level,
                    debug,
                ],
                &source,
            ) else {
                continue;
            };
            let mut code = String::new();
            for function in FUNCTIONS {
                let address = binary.find(function).expect("function exists").addr;
                let printed = program
                    .decompile(&mut binary, address, None)
                    .expect("decompile");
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
            let order = if debug == "-g" { "" } else { REGISTER_ORDER };
            assert_eq!(
                run(&format!("{}{order}", program.joined(&code))),
                expected,
                "{tag}: {code}"
            );
        }
    }
}

/// The integer return register is left with the base the code reads the global offset table
/// from.
#[test]
fn a_float_is_returned_beside_the_base_of_the_offset_table() {
    let flags = ["-target", "mips64el-linux-gnuabi64", "-O2", "-fno-inline"];
    let source = "\
const int table[4] = {1, 2, 3, 4}; char apart[0x20000]; int last;
double shown(float a, unsigned *from, int n) {
    if (table[n & 3] == from[0]) from[1] = 2; else last = from[1] > 2 ? from[2] : from[3] - 1;
    return a - (a - a);
}
int ignores(unsigned *from) { shown(1, from, 2); return from[3]; }
";
    let Some(object) = common::compiler::object_file("beside-table", &flags, source) else {
        return;
    };
    let linker = ["-m", "elf64ltsmip", "-e", "shown"];
    let image = common::compiler::link("beside-table-linked", &linker, &[&object]);
    let mut binary = Binary::open(&image).expect("an image");
    let address = binary.find("shown").expect("the function").addr;
    let code = binary.decompile(address, None).expect("prints");
    assert!(code.contains("\ndouble shown(float a0, "), "{code}");
}

/// A caller that drops the float leaves open what a call or a division left in the integer
/// register before it.
#[test]
fn a_float_computed_last_is_returned_whatever_its_callers_do() {
    let source = "int left[4], set; __attribute__((noinline)) long long f(int a) {\n\
             set = a; return a * 0x123456789ll; }\n\
         __attribute__((noinline)) float ratio(double a) {\n\
             int v = set; if (v) left[3] = v % ((v & 7) + 1); else f(v); return a / (a + .5); }\n\
         int drops(int n) { for (int i = 0; i < n; i++) ratio(i); return set; }\n";
    for target in [
        "x86_64-linux-gnu",
        "riscv64-linux-gnu",
        "aarch64-linux-gnu",
        "mipsel-linux-gnu",
    ] {
        let target = format!("--target={target}");
        let Some(mut binary) = common::compiler::object("float-last", &[&target, "-O2"], source)
        else {
            return;
        };
        let address = binary.find("ratio").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("float ratio("), "{target}: {code}");
    }
}

/// The words of an `int` made wide are left in the integer registers, the first of which then
/// serves the float.
#[test]
fn a_float_is_returned_over_the_words_of_an_unread_value() {
    let source = "float left(short a, double b, signed char c) {\n\
             a = (short)(b > b ? (unsigned long long)c : (long long)a); return 0.1f; }\n";
    for (flags, declared) in [
        (
            &[
                "--target=riscv32-linux-gnu",
                "-march=rv32imafdc",
                "-mabi=ilp32d",
                "-O0",
            ][..],
            "float left(",
        ),
        // The register has it as a double.
        (&["--target=powerpc-linux-gnu", "-O0"], "double left("),
    ] {
        let Some(mut binary) = common::compiler::object("float-left", flags, source) else {
            return;
        };
        let address = binary.find("left").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains(declared), "{flags:?}: {code}");
    }
}

/// The code reads the single itself, and the second float register holds it as a double.
#[test]
fn a_single_the_function_uses_is_no_second_result() {
    let source = "extern double sink; extern int g;\n\
         int used(double x) { float t = x - x, u = t * x; sink = t * u + x; return g; }\n";
    let flags = ["--target=powerpc64le-linux-gnu", "-O1"];
    let Some(mut binary) = common::compiler::object("single-used", &flags, source) else {
        return;
    };
    let address = binary.find("used").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("int32_t used("), "{code}");
}

/// Every value of the index has a case, so the jump table hides no other read: the second
/// place holds a float alone.
#[test]
fn a_float_past_a_switch_over_every_value_keeps_its_place() {
    let source = "extern int g; extern double to[4];\n\
         __attribute__((noinline)) void shown(int a, double b) {\n\
             switch (a & 3) { case 0: g = 3; break; case 1: g = a; break;\n\
                 case 2: g = 9; default: g ^= 8; }\n\
             to[a & 3] = b; }\n\
         void calls(int a) { shown(a, 0); }\n";
    let flags = ["--target=mips64el-linux-gnuabi64", "-march=mips64r2", "-O2"];
    let Some(mut binary) = common::compiler::object("switch-float", &flags, source) else {
        return;
    };
    let address = binary.find("calls").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("shown(a0, 0.0)"), "{code}");
}

/// A single is half of a double's register. An instruction that writes one only where a condition
/// holds leaves the other half alone, and does not make a parameter of it.
#[test]
fn a_single_written_under_a_condition_leaves_the_other_of_its_register_alone() {
    let functions = [
        (
            "chosen",
            "cmp r0, #0; it lt; vmovlt.f32 s0, s1",
            "float chosen(int32_t a0, float a1, float a2) {",
        ),
        (
            "loaded",
            "cmp r0, #0; vldr s15, [r1]; it lt; vmovlt.f32 s15, s0; vmov.f32 s0, s15",
            "a1, float a2) {",
        ),
        (
            "divided",
            "cmp r0, #0; itt lt; vmovlt.f32 s15, #1.0; vdivlt.f32 s0, s15, s0",
            "float divided(int32_t a0, float a1) {",
        ),
        (
            "either",
            "cmp r0, #0; ite lt; vmovlt.f32 s15, s0; vmovge.f32 s15, s1; vadd.f32 s0, s15, s1",
            "float either(int32_t a0, float a1, float a2) {",
        ),
        (
            "converted",
            "cmp r0, #0; itt ge; ldrge r3, [r1]; vmovge s15, r3; \
             ite ge; vcvtge.f32.s32 s15, s15; vmovlt.f32 s15, s0; vmov.f32 s0, s15",
            " *a1, float a2) {",
        ),
        (
            "two_loads",
            "cmp r0, #0; ite ne; vldrne s13, [r1]; vldreq s13, [r1, #4]; vadd.f32 s0, s0, s13",
            " *a1, float a2) {",
        ),
        (
            "one_load",
            "cmp r0, #0; it ne; vldrne s1, [r1]; vadd.f32 s0, s0, s1",
            " *a1, float a2, float a3) {",
        ),
    ];
    let mut source = String::from("__asm__(\".syntax unified\\n\"\n");
    for (name, code, _) in functions {
        source.push_str(&format!(
            "\".globl {name}; .type {name}, %function; {name}: {code}; bx lr; \
             .size {name}, .-{name}\\n\"\n"
        ));
    }
    source.push_str(");\n");
    for mode in ["-marm", "-mthumb"] {
        let flags = ["--target=armv7-linux-gnueabihf", "-mfloat-abi=hard", mode];
        let Some(mut binary) = common::compiler::object("half-chosen", &flags, &source) else {
            return;
        };
        for (name, _, declared) in functions {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(declared), "{mode}: {code}");
        }
    }
}

/// A register that held an address before a call is no argument of it where the function called
/// takes only a float, and the registers before it are no parameters.
#[test]
fn an_address_left_in_a_register_before_a_call_makes_no_parameters() {
    let source = "__asm__(\".syntax unified; .text\\n\"\n\
        \".globl square; .type square, %function; square: vmul.f32 s0, s0, s0; bx lr; \
          .size square, .-square\\n\"\n\
        \".globl load; .type load, %function; load: push {r4, lr}; movw r3, #256; \
          movt r3, #8192; vldr s0, [r3]; bl square; pop {r4, pc}; .size load, .-load\\n\"\n\
        \".globl pass; .type pass, %function; pass: push {r4, lr}; movs r3, #5; \
          bl square; pop {r4, pc}; .size pass, .-pass\\n\");\n";
    for mode in ["-marm", "-mthumb"] {
        let flags = ["--target=armv7-linux-gnueabihf", "-mfloat-abi=hard", mode];
        let Some(mut binary) = common::compiler::object("left-address", &flags, source) else {
            return;
        };
        for (name, declared) in [
            ("load", "float load(void) {"),
            ("pass", "float pass(float a0) {"),
        ] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(declared), "{mode}: {code}");
        }
    }
}

/// An instruction that moves a double to two core registers reads it whole, not two singles.
#[test]
fn a_double_moved_to_core_registers_is_one_parameter() {
    let source = "int printf(const char *, ...);\n\
        int say(double x) { return printf(\"%f\\n\", x) + 1; }\n";
    let flags = ["--target=armv7-linux-gnueabihf", "-O2"];
    let Some(mut binary) = common::compiler::object("moved-double", &flags, source) else {
        return;
    };
    let addr = binary.find("say").unwrap().addr;
    let code = binary.decompile(addr, None).unwrap();
    assert!(code.contains("say(double a0)"), "{code}");
    assert!(code.contains("\", a0)"), "{code}");
}

#[test]
fn a_float_parameter_returned_untouched_on_one_path_is_the_result() {
    let text =
        "double whole(double a, int n) { while (n-- > 0) a = (double)(long long)a; return a; }
double either(double a, int n) { return n > 0 ? a : 1.5; }
int count(double a, int n) { return n > 0 ? n : 3; }
";
    for (target, options) in [
        ("riscv32-linux-gnu", &["-march=rv32gc", "-mabi=ilp32d"][..]),
        ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
        ("powerpc-linux-gnu", &[]),
        ("powerpc64le-linux-gnu", &[]),
    ] {
        let target_option = format!("--target={target}");
        let flags = [&[target_option.as_str(), "-O2", "-fno-pic"], options].concat();
        let Some(mut binary) = common::compiler::object("untouched-float", &flags, text) else {
            continue;
        };
        for (function, ret) in [
            ("whole", "double "),
            ("either", "double "),
            ("count", "int"),
        ] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let header = code
                .lines()
                .find(|line| line.contains(&format!(" {function}(")) && line.ends_with('{'))
                .unwrap_or_else(|| panic!("{target}: {code}"));
            assert!(header.starts_with(ret), "{target}: {code}");
        }
    }
}

/// Without optimization the code leaves the constants and the quotient in the registers that
/// return floats.
#[test]
fn a_constant_the_function_computes_with_is_no_second_result() {
    let source = "unsigned left(int *a, unsigned short b, short c) {\n\
             double x = 0.5f, y = (0.5f + 1.0f) / (x * x);\n\
             float z = ((double)b * y) / (-2.25 * y); return (unsigned)~*a << (c & 31); }\n";
    let flags = ["--target=mips64el-linux-gnuabi64", "-march=mips64r2", "-O0"];
    let Some(mut binary) = common::compiler::object("float-constant", &flags, source) else {
        return;
    };
    let address = binary.find("left").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(code.contains("int32_t left("), "{code}");
}

/// The code tells that it returns two floats, and that it reads a structure through an
/// address a caller has of other data.
#[test]
fn a_function_that_returns_two_floats_takes_the_pointer_it_reads_through() {
    let source = "struct pair { float lo, hi; }; struct s { unsigned char m, k[2], n; };\n\
        __attribute__((noinline)) struct pair both(float a, struct s *s) {\n\
            s->n += 3; s->m = s->n; return (struct pair){ a + s->n, a - 1 }; }\n\
        float used(float a, int i) { unsigned w[2] = { i, i };\n\
            struct pair p = both(a, (struct s *)w); return p.lo * p.hi + w[0]; }\n";
    let flags = [
        "--target=armv7-unknown-linux-gnueabihf",
        "-mfloat-abi=hard",
        "-fno-pic",
        "-O1",
    ];
    let Some(mut binary) = common::compiler::object("float-pair-pointer", &flags, source) else {
        return;
    };
    let program = common::Program::default();
    let mut code = String::new();
    for function in ["both", "used"] {
        let address = binary.find(function).unwrap().addr;
        code.push_str(&program.decompile(&mut binary, address, None).unwrap());
    }
    let code = program.joined(&code);
    assert!(
        code.contains("struct vlk_floats2 both(struct S_both_a0 *a0, float a1) {"),
        "{code}"
    );
    common::compiler::compiles("float-pair-pointer", &code);
}

/// The type the body shows of a parameter on the stack is that of its declaration.
#[test]
fn a_function_that_returns_four_floats_takes_a_pointer_from_the_stack() {
    let source = "struct s { int x, y; float f; }; struct four { float a, b, c, d; };\n\
        struct four all(struct s *a, struct s *b, struct s *c, struct s *d, struct s *e) {\n\
            struct four q = { e->f * a->f, b->f, c->f + e->x, d->f }; e->y = 3; return q; }\n";
    let flags = ["--target=thumbv7em-none-eabihf", "-mcpu=cortex-m4", "-O2"];
    let Some(mut binary) = common::compiler::object("four-floats-pointer", &flags, source) else {
        return;
    };
    let code = common::printed(&mut binary, "all");
    assert!(code.contains(" *a4) {"), "{code}");
    common::compiler::compiles("four-floats-pointer", &code);
}

/// Nothing is put in r0 for the calls, and nothing reads it after them.
#[test]
fn a_register_only_left_alone_is_no_parameter_beside_floats() {
    let source = "extern float level, sum; extern int ready(void);\n\
        __attribute__((naked)) void scale(float by) { __asm__(\n\
            \"movw r3, #:lower16:level\\n movt r3, #:upper16:level\\n\"\n\
            \"vldr s15, [r3]\\n vmul.f32 s15, s15, s0\\n\"\n\
            \"vstr s15, [r3]\\n bx lr\\n\"); }\n\
        __attribute__((noinline)) float *kept(float *at, float by) {\n\
            level = level * by; return at; }\n\
        void both(float *at) { if (ready()) { scale(sum); }\n\
            *kept(at + ready(), sum) = 0; sum = level; }\n";
    for mode in ["-marm", "-mthumb"] {
        let flags = [
            "--target=armv7-unknown-linux-gnueabihf",
            "-mfloat-abi=hard",
            "-fno-pic",
            "-O2",
            mode,
        ];
        let Some(mut binary) = common::compiler::object("float-void", &flags, source) else {
            return;
        };
        for (function, header) in [
            ("scale", "void scale(float a0) {"),
            ("kept", "kept(uint32_t a0, float a1) {"),
        ] {
            let address = binary.find(function).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(header), "{mode}: {code}");
        }
    }
}

/// A pointer that a function only hands on is a parameter of it, though the wide value after it
/// would leave out its register as well.
#[test]
fn a_pointer_handed_on_before_a_wide_value_is_a_parameter() {
    let source = "extern long long total;\n\
        __attribute__((noinline)) void inner(int *a, int *p, long long x, long long y, int e,\n\
            int f) { *a += *p + e * f; total = total * x + y; }\n\
        void outer(int *a, int *p, long long x, long long y) {\n\
            inner(a, p, x, y, 0, 0); *a = 1; }\n";
    for mode in ["-marm", "-mthumb"] {
        let flags = [
            "--target=armv7-unknown-linux-gnueabihf",
            "-O2",
            "-fno-pic",
            mode,
        ];
        let Some(mut binary) = common::compiler::object("handed-pointer", &flags, source) else {
            return;
        };
        let address = binary.find("outer").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(
            code.contains("outer(uint32_t *a0, void *a1, uint64_t a2, uint64_t a3) {"),
            "{mode}: {code}"
        );
        assert!(!code.contains("on entry"), "{mode}: {code}");
    }
}

/// Two floats of a loop share the registers of one double, as do a float passed to a function
/// that nothing declares and what was there before.
#[test]
fn floats_beside_each_other_in_registers_stay_apart() {
    let source = "struct spot { float x, y; };\n\
        float step(float v, int n);\n\
        float mix(int n, float a, float b, double c);\n\
        float walk(struct spot *s, int n) {\n\
            float a = s->x, b = s->y, c = 0.0f, d = 1.0f;\n\
            for (int i = 0; i < n; i++) {\n\
                a = step(a, i); b = step(b + a, i); c += a * b; d -= b;\n\
            }\n\
            s->x = a; s->y = b; return c + d * a;\n\
        }\n\
        float mixed(float *p, double *q) { return mix(3, p[1] + 1.0f, p[2] * 2.0f, q[1] * 3.0); }\n";
    for cpu in ["cortex-m4", "cortex-m7"] {
        let cpu = format!("-mcpu={cpu}");
        let flags = [
            "--target=thumbv7em-none-eabihf",
            &cpu,
            "-mfloat-abi=hard",
            "-O2",
        ];
        let Some(mut binary) = common::compiler::object("float-pairs", &flags, source) else {
            continue;
        };
        let address = binary.find("walk").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(code.contains("*a0, int32_t a1) {"), "{code}");
        assert!(code.contains("float step(uint32_t, float);"), "{code}");
        let body = code.split("/* end vlk prelude */").last().unwrap();
        assert!(!body.contains("uint64_t"), "{code}");
        let address = binary.find("mixed").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        // Without hardware for doubles the product is a call.
        if cpu.ends_with("m7") {
            assert!(
                code.contains("mix(uint32_t, float, float, double);"),
                "{code}"
            );
        }
        assert!(code.contains("mix(3, a0->f_4 + 1.0f, "), "{code}");
    }
}

/// C passes a `float` as a `double` to a function declared without parameters.
#[test]
fn a_function_whose_name_tells_a_float_is_declared_with_it() {
    let source = "float _Z6scaledfi(float, int);\n\
        float twice(float x) { return _Z6scaledfi(x + 1.0f, 3) * 2.0f; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu"] {
        let flags = [&format!("--target={target}"), "-O2"];
        let Some(mut binary) = common::compiler::object("named-float", &flags, source) else {
            continue;
        };
        let address = binary.find("twice").unwrap().addr;
        let code = binary.decompile(address, None).unwrap();
        assert!(
            code.contains("float scaled(uint64_t, float);"),
            "{target}: {code}"
        );
    }
}

/// Nothing declares these, and how their arguments are made tells which are single.
#[test]
fn the_calls_of_an_undeclared_function_tell_a_float_from_a_double() {
    let source = "double both(double, float, int);\n\
        void place(void *, float, float, float);\n\
        struct point { int id; float x, y; };\n\
        double first(double x, float y) { return both(x * 2.0, y * y, 4); }\n\
        void second(struct point *p) { place(p, p->x, p->y * 2.0f, 1.0f); }\n\
        void third(struct point *p) { place(p, 0.0f, 0.0f, 1.0f); }\n";
    for (target, options, both) in [
        (
            "x86_64-linux-gnu",
            &[][..],
            "both(uint64_t, double, float);",
        ),
        ("aarch64-linux-gnu", &[], "both(uint64_t, double, float);"),
        ("x86_64-windows-gnu", &[], "both(double, float, uint64_t);"),
        (
            "riscv64-linux-gnu",
            &["-march=rv64gc", "-mabi=lp64d"],
            "both(uint64_t, double, float);",
        ),
        (
            "armv7-linux-gnueabihf",
            &[],
            "both(uint32_t, double, float);",
        ),
    ] {
        let target_option = format!("--target={target}");
        let flags = [&[target_option.as_str(), "-O2"], options].concat();
        let Some(mut binary) = common::compiler::object("undeclared-float", &flags, source) else {
            continue;
        };
        let mut printed = |name: &str| {
            let address = binary.find(name).unwrap().addr;
            binary.decompile(address, None).unwrap()
        };
        let first = printed("first");
        assert!(first.contains(both), "{target}: {first}");
        assert!(!first.contains("union"), "{target}: {first}");
        for name in ["second", "third"] {
            let code = printed(name);
            assert!(code.contains("float, float, float"), "{target}: {code}");
        }
        assert!(printed("third").contains("0.0f, 0.0f, "), "{target}");
    }
}

/// A float register that an instruction writes only under a condition holds on the other way
/// what it held, which a call or the function's caller takes.
#[test]
fn a_float_kept_where_a_condition_fails_is_passed_and_returned() {
    let source = "
float take(float x, int n) { return x * n; }
float pass(float *p, int n) { float s = 1.0f; if (p) s = *p * 2; return take(s, n) + 1; }
float guarded(float *p) { if (!p) return 1.0f; return *p * 2; }
double wide(double *p) { if (!p) return 1.0; return *p * 2; }
float clamp(float x) { return x > 1.0f ? 1.0f : x < 0 ? 0 : x; }
double less(double x, double y) { return x - y; }
double handed(double x, double y, int n) { if (n < 0) y = 1.0; return less(x, y) * 2; }
";
    let driver = "
#include <stdio.h>
int main(void) {
    float one = 3.5f; double two = 4.5;
    printf(\"%g %g\\n\", pass((void *)&one, 3), pass(0, 3));
    printf(\"%g %g %g %g\\n\", guarded((void *)&one), guarded(0), wide((void *)&two), wide(0));
    printf(\"%g %g %g\\n\", clamp(-2), clamp(0.5f), clamp(7));
    printf(\"%g %g\\n\", handed(5, 3, -1), handed(5, 3, 1));
}
";
    let run = |code: &str| {
        common::compiler::run_c_with(
            "float-kept",
            &["-fno-strict-aliasing"],
            &format!("{code}{driver}"),
        )
    };
    let expected = run(source);
    let program = common::Program::default();
    for mode in ["-marm", "-mthumb"] {
        let flags = [
            "--target=armv7-linux-gnueabihf",
            "-mfloat-abi=hard",
            "-O2",
            "-fno-inline",
            mode,
        ];
        let Some(mut binary) = common::compiler::object("float-kept", &flags, source) else {
            return;
        };
        let mut code = String::new();
        for function in ["take", "pass", "guarded", "wide", "clamp", "less", "handed"] {
            let address = binary.find(function).unwrap().addr;
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        assert!(!code.contains("undefined"), "{mode}: {code}");
        // The parameters come in the order of their registers, the core ones first.
        let code = program.joined(&code);
        let code = format!(
            "{code}\n#define take(x, n) take(n, x)\n#define handed(x, y, n) handed(n, x, y)\n"
        );
        assert_eq!(run(&code), expected, "{mode}: {code}");
    }
}
