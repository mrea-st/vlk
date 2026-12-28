//! Vectors of 16 to 64 bytes that x86-64 functions pass in one register.

use crate::common;

const TARGETS: [&str; 2] = [
    "--target=x86_64-linux-gnu",
    "--target=x86_64-pc-windows-msvc",
];

/// The bytes of a vector and the option for the registers that hold it.
const WIDTHS: [(usize, &str); 3] = [(16, "-msse2"), (32, "-mavx2"), (64, "-mavx512f")];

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

fn names<'a>(source: &'a str, prefix: &str) -> impl Iterator<Item = &'a str> {
    let functions = source.lines().filter(|line| line.contains(") {"));
    let names = functions.filter_map(|line| line.split_once('(')?.0.rsplit_once(' '));
    let names: Vec<&str> = names.map(|(_, name)| name).collect();
    let prefix = prefix.to_owned();
    names
        .into_iter()
        .filter(move |name| name.starts_with(&prefix))
}

fn driver(source: &str) -> String {
    let calls: String = names(source, "use_")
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
        let expected = common::compiler::run_c_with(
            "wide-source",
            &flags,
            &format!("{source}{}", driver(SOURCE)),
        );
        for target in TARGETS {
            for (level, debug) in [
                ("-O1", "-g0"),
                ("-O2", "-g0"),
                ("-O2", "-gdwarf"),
                ("-O2", "-gcodeview"),
            ] {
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
                for name in names(SOURCE, "") {
                    let address = binary.find(name).unwrap().addr;
                    code.push_str(&program.decompile(&mut binary, address, None).unwrap());
                }
                for loss in ["also returned by", "undefined"] {
                    assert!(!code.contains(loss), "{options:?}\n{code}");
                }
                let printed = format!("{}{}", program.joined(&code), driver(SOURCE));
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

/// Functions of numbers, of which the compiler keeps some in whole registers: the upper half
/// of the one that holds the result is what a comparison, a mask or a sum of lanes left there.
const SCALARS: &str = "\
    typedef struct { double x, y; } two;\n\
    typedef struct { float x, y; } narrow;\n\
    double add(double a, double b) { return a + b; }\n\
    double same(double a) { return a; }\n\
    double negative(double a) { return -a; }\n\
    float positive(float a) { return __builtin_fabsf(a); }\n\
    double signed_as(double a, double b) { return __builtin_copysign(a, b); }\n\
    double least(double a, double b) { return a < b ? a : b; }\n\
    double chosen(double a, double b, double c) { return a < b ? c : a; }\n\
    double root(double a) { return __builtin_sqrt(a); }\n\
    double widened(unsigned long long a) { return a; }\n\
    double length(const two *a) { return a->x * a->x + a->y * a->y; }\n\
    double product(two a, two b) { return a.x * b.x + a.y * b.y; }\n\
    narrow moved(narrow a, narrow b) { narrow c = { a.x + b.x, a.y + b.y }; return c; }\n\
    narrow scaled(narrow a, float b) { narrow c = { a.x * b, a.y * b }; return c; }\n\
    double sum(const double *p, int n) { double s = 0; while (n--) s += p[n]; return s; }\n\
    float sums(const float *p, int n) { float s = 0; while (n--) s += p[n]; return s; }\n\
    void halves(double *p, double a) { p[0] = a; p[1] = a; }\n\
    void use(double *p) { p[0] = add(least(p[0], p[1]), p[2]) + p[3]; }\n";

#[test]
fn a_number_in_a_vector_register_stays_a_number() {
    for target in TARGETS {
        for level in ["-O0", "-O1", "-O2", "-O3"] {
            for registers in ["-msse2", "-msse4.1", "-mavx2", "-mavx512vl"] {
                let options = [
                    target,
                    level,
                    registers,
                    "-ffast-math",
                    "-ffreestanding",
                    "-fno-inline",
                ];
                let Some(mut binary) = common::compiler::object("numbers", &options, SCALARS)
                else {
                    continue;
                };
                for line in SCALARS.lines().skip(2) {
                    let (head, _) = line.split_once('(').unwrap();
                    let name = head.rsplit(' ').next().unwrap();
                    let code = common::printed(&mut binary, name);
                    let declared = code
                        .lines()
                        .find(|line| line.contains(&format!("{name}(")) && line.ends_with('{'));
                    let declared = declared.unwrap_or_else(|| panic!("{options:?}\n{code}"));
                    assert!(!declared.contains("vector"), "{options:?}\n{code}");
                }
            }
        }
    }
}

/// Two floats in one half are added as four are, so that a function of them alone does not
/// tell whether it returns the whole register. Its callers do, where there are any.
#[test]
fn a_result_that_may_be_a_whole_register_is_marked() {
    let alone = "\
        typedef float four __attribute__((vector_size(16)));\n\
        four add(four a, four b) { return a + b; }\n";
    let used = "void use(four *p) { *p = add(p[0], p[1]) * p[2]; }\n";
    let options = [TARGETS[0], "-O2", "-ffreestanding", "-fno-inline"];
    let mark = "/* vector: may return all 16 bytes of xmm0 and take those of xmm0, xmm1, ";
    for (source, marked) in [(alone.to_owned(), true), (format!("{alone}{used}"), false)] {
        let Some(mut binary) = common::compiler::object("whole-or-half", &options, &source) else {
            return;
        };
        let code = common::printed(&mut binary, "add");
        assert_eq!(code.contains(mark), marked, "{code}");
        assert_ne!(code.contains("\nvlk_vector128 add("), marked, "{code}");
    }
}

/// The register pushed to align the stack is popped again, which returns no integer beside
/// the vector.
#[test]
fn a_vector_is_returned_beside_what_aligned_the_stack() {
    let source = "\
        typedef double two __attribute__((vector_size(16)));\n\
        extern two other(int);\n\
        two more(void) { return other(3) + 1; }\n";
    let options = [TARGETS[0], "-O2", "-ffreestanding"];
    let Some(mut binary) = common::compiler::object("aligned", &options, source) else {
        return;
    };
    let code = common::printed(&mut binary, "more");
    assert!(code.contains("\nvlk_vector128 more("), "{code}");
}

/// Where only one path has a value, the store has what the register was left with on the other,
/// which is no sign that a caller or a callee put a vector there.
#[test]
fn what_is_left_in_a_register_is_no_vector() {
    let assembly = "\
        .intel_syntax noprefix\n\
        .globl entered\n.type entered, @function\n\
        entered: test edi, edi\n je 1f\n movups xmm0, [rsi]\n\
        1: movups [rdx], xmm0\n ret\n.size entered, .-entered\n\
        .globl count\n.type count, @function\n\
        count: movups xmm0, [rdi]\n movups [rdi + 16], xmm0\n\
        mov eax, [rdi]\n ret\n.size count, .-count\n\
        .globl returned\n.type returned, @function\n\
        returned: push rbx\n mov rbx, rdi\n call count\n test eax, eax\n je 2f\n\
        movups xmm0, [rbx + 32]\n2: movups [rbx + 48], xmm0\n pop rbx\n ret\n\
        .size returned, .-returned\n\
        .globl constant\n.type constant, @function\n\
        constant: movdqu xmm0, [rdi]\n pinsrb xmm0, esi, 8\n movdqu [rdx], xmm0\n\
        mov eax, 7\n ret\n.size constant, .-constant\n";
    let mut binary = common::compiler::assembled("left-over", "x86_64-linux-gnu", assembly);
    for name in ["entered", "count", "returned", "constant"] {
        let code = common::printed(&mut binary, name);
        assert!(!code.contains("vlk_vector128 "), "{code}");
    }
    let constant = common::printed(&mut binary, "constant");
    assert!(constant.contains("return 7;"), "{constant}");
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

/// `AArch64` returns each vector of a structure in a register, and a structure of doubles, of
/// which each clears the upper half of its register, so too.
#[test]
fn a_structure_of_vectors_is_returned_in_a_register_for_each() {
    const SOURCE: &str = "\
        typedef long long wide __attribute__((vector_size(16)));\n\
        typedef wide loose __attribute__((aligned(8)));\n\
        typedef struct { wide a, b; } two;\n\
        typedef struct { wide a, b, c; } three;\n\
        typedef struct { double a, b; } pair;\n\
        typedef two loaded(const long long *);\n\
        two from(const long long *p) { two r = { ((loose *)p)[0], ((loose *)p)[1] }; return r; }\n\
        two swapped(two v) { two r = { v.b, v.a }; return r; }\n\
        two sums(wide a, wide b) { two r = { a + b, a - b }; return r; }\n\
        three more(wide a) { three r = { a, a + 1, a ^ 5 }; return r; }\n\
        two passed(const long long *p) { return from(p + 1); }\n\
        pair halves(double a, double b) { pair r = { a + b, a - b }; return r; }\n\
        void use_from(long long *p) { two r = from(p + 3); *(loose *)p = r.a ^ r.b; }\n\
        void use_swapped(long long *p) { two r = swapped(from(p)); *(loose *)p = r.a - r.b * 3; }\n\
        void use_sums(long long *p) { two r = sums(*(loose *)p, *(loose *)(p + 3));\n\
            *(loose *)p = r.a; *(loose *)(p + 5) = r.b; }\n\
        void use_more(long long *p) { three r = more(*(loose *)p); *(loose *)p = r.a * r.b + r.c; }\n\
        void use_first(long long *p) { *(loose *)p = from(p + 5).a; }\n\
        void use_second(long long *p) { *(loose *)p = passed(p + 5).b; }\n\
        void use_halves(double *p) { pair r = halves(p[4], p[5]); p[0] = r.a - r.b; }\n\
        void use_pointer(long long *p, loaded *f) { two r = f(p + 2); *(loose *)p = r.a * 3 + r.b; }\n\
        long long use_last(long long *p, loaded *f) { *(loose *)p = f(p + 2).b; return p[1]; }\n";
    let program = common::Program::default();
    let flags = ["-Wno-psabi", "-Wno-incompatible-pointer-types"];
    let expected = common::compiler::run_c_with(
        "vectors-source",
        &flags,
        &format!("{SOURCE}{}", driver(SOURCE)),
    );
    for (level, debug) in [("-O1", "-g0"), ("-O2", "-g0"), ("-O2", "-gdwarf")] {
        let options = [
            "--target=aarch64-linux-gnu",
            level,
            debug,
            "-ffreestanding",
            "-fno-inline",
        ];
        let Some(mut binary) = common::compiler::object("vector-structures", &options, SOURCE)
        else {
            return;
        };
        let mut code = String::new();
        for name in names(SOURCE, "") {
            let address = binary.find(name).unwrap().addr;
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        for loss in ["also returned by", "undefined"] {
            assert!(!code.contains(loss), "{options:?}\n{code}");
        }
        if debug == "-g0" {
            for declared in [
                "\nstruct vlk_vector128s2 from(",
                "\nstruct vlk_vector128s2 swapped(vlk_vector128 a0, vlk_vector128 a1)",
                "\nstruct vlk_vector128s2 passed(",
                "\nstruct vlk_vector128s3 more(vlk_vector128 a0)",
                "\nstruct vlk_results_double_double halves(double a0, double a1)",
            ] {
                assert!(code.contains(declared), "{declared}{options:?}\n{code}");
            }
        }
        let printed = format!("{}{}", program.joined(&code), driver(SOURCE));
        let printed = common::compiler::run_c_with("vectors-printed", &flags, &printed);
        assert_eq!(printed, expected, "{options:?}\n{code}");
    }
}

/// What a call through a pointer passes in vector registers reaches the callee: floats, of
/// which one of 32 bits stays a `float` where the function takes it, and whole vectors.
#[test]
fn lanes_of_a_vector_are_passed_as_scalars() {
    const SOURCE: &str = "\
        typedef double wide __attribute__((vector_size(16)));\n\
        double lanes(wide *p, double (*f)(double, double)) {\n\
            wide v = p[0] + p[1]; return f(v[0], v[1]) + 1; }\n\
        double imported(wide *p) {\n\
            extern double other(double, double);\n\
            wide v = p[0] + p[1]; return other(v[0], v[1]) + 1; }\n\
        double beside(wide *p, double (*f)(double, wide)) {\n\
            wide v = p[0] + p[1]; return f(v[1], v) + 1; }\n\
        double left(wide *p, double (*f)(wide *)) {\n\
            wide sum = p[1] + p[2], product = p[1] * p[2];\n\
            p[0] = __builtin_shufflevector(product, sum, 1, 3); return f(p) + 1; }\n\
        double stored(wide *p, double (*f)(wide *)) {\n\
            wide first = *(volatile wide *)p, second = *(volatile wide *)(p + 1);\n\
            ((double *)p)[8] = first[1]; ((double *)p)[12] = second[1]; return f(p) + 1; }\n";
    for target in ["--target=x86_64-linux-gnu", "--target=aarch64-linux-gnu"] {
        let options = [target, "-O2", "-ffreestanding"];
        let Some(mut binary) = common::compiler::object("lanes", &options, SOURCE) else {
            continue;
        };
        // Nothing tells whether the first of them is the whole vector.
        for name in ["lanes", "imported"] {
            let code = common::printed(&mut binary, name);
            assert!(!code.contains("vlk_vector128"), "{target}\n{code}");
            assert!(
                code.contains("/* unknown call arguments */"),
                "{target}\n{code}"
            );
        }
        let code = common::printed(&mut binary, "beside");
        assert!(code.contains("vlk_vector128 value"), "{target}\n{code}");
        for name in ["left", "stored"] {
            let code = common::printed(&mut binary, name);
            assert!(code.contains("a1)(a0)"), "{target}\n{code}");
        }
    }
}

#[test]
fn calls_that_contradict_each_other_in_their_floats_are_marked() {
    // The result of a call that nothing describes is passed on in two registers.
    const SOURCE: &str = "\
        struct pair { double x, y; };\n\
        extern struct pair make(int);\n\
        extern double take(struct pair);\n\
        double own(double *p) {\n\
            struct pair made = { p[0] + 1, p[1] * 2 }; return take(made) + 1; }\n\
        double given(void) { return take(make(3)) + 1; }\n";
    for target in ["--target=x86_64-linux-gnu", "--target=aarch64-linux-gnu"] {
        let options = [target, "-O2", "-ffreestanding"];
        let Some(mut binary) = common::compiler::object("contradicted", &options, SOURCE) else {
            continue;
        };
        for name in ["own", "given"] {
            let code = common::printed(&mut binary, name);
            assert!(
                code.contains("/* unknown call arguments */ take("),
                "{target}\n{code}"
            );
        }
    }
}

#[test]
fn floats_and_vectors_are_passed_through_pointers() {
    const SOURCE: &str = "\
        typedef double wide __attribute__((vector_size(16)));\n\
        double scalars(double a, float b, int c, double (*f)(double, float, int)) {\n\
            return f(a + 1, b * 2, c + 3) + 1; }\n\
        float single(float a, float (*f)(float)) { return f(a * 3) + 1; }\n\
        wide vectors(wide a, double b, wide (*f)(int, wide, double)) {\n\
            return f(3, a + a, b * b) + 1; }\n\
        void loaded(wide *p, void (*f)(int, wide, wide, wide *)) { f(7, p[0], p[1], p + 2); }\n\
        double stacked(long a, double b, double (*f)(long, long, long, long, long, long, long,\n\
                long, double, long, long)) {\n\
            return f(a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, b + 1, a + 8, a + 9) + 1; }\n\
        double kept(double a, double (*f)(double)) { return f(a) + a; }\n\
        __attribute__((noinline)) void on(void **p, double a, double b) {\n\
            ((void (*)(void **, double, double, double))p[1])(p, a, b, 1); }\n\
        void values(void **p) { on(p, 2, 3); on(p, 4, 5); }\n";
    let program = common::Program::default();
    let flags = ["-Wno-psabi", "-Wno-incompatible-pointer-types"];
    for target in ["--target=x86_64-linux-gnu", "--target=aarch64-linux-gnu"] {
        for (level, debug) in [("-O1", "-g0"), ("-O2", "-g0"), ("-O2", "-gdwarf")] {
            let options = [target, level, debug, "-ffreestanding"];
            let Some(mut binary) = common::compiler::object("pointer-floats", &options, SOURCE)
            else {
                continue;
            };
            let mut code = String::new();
            for name in ["scalars", "single", "vectors", "loaded", "stacked"] {
                code.push_str(&common::printed(&mut binary, name));
            }
            assert!(!code.contains("undefined"), "{options:?}\n{code}");
            if debug == "-g0" {
                assert!(
                    code.contains("\nfloat single(void *a0, float a1)"),
                    "{options:?}\n{code}"
                );
            }
            let given = common::printed(&mut binary, "values");
            for values in ["2.0, 3.0)", "4.0, 5.0)"] {
                assert!(given.contains(values), "{options:?}\n{given}");
            }
            let open = common::printed(&mut binary, "kept");
            if debug == "-g0" {
                assert!(
                    open.contains("/* unknown call arguments */"),
                    "{options:?}\n{open}"
                );
            } else {
                assert!(open.contains(" = f(a);"), "{options:?}\n{open}");
            }
            if !target.contains(std::env::consts::ARCH) {
                continue;
            }
            let checks = "\
                typedef double wide __attribute__((vector_size(16)));\n\
                double f(double a, float b, int c) { return a * 100 + b * 10 + c; }\n\
                float g(float a) { return a * 2; }\n\
                wide h(int a, wide b, double c) { return b * c + a; }\n\
                void k(int a, wide b, wide c, wide *p) { *p = b * c + a; }\n\
                double l(long a, long b, long c, long d, long e, long f, long g, long h,\n\
                        double i, long j, long k) {\n\
                    return a + b + c + d + e + f + g + h + i * 100 + j * 1000 + k * 10000; }\n\
                // Printed calls pass arguments in their registers, not in the order declared.\n\
                void *volatile called[] = { f, g, h, k, l };\n\
                int main(void) {\n\
                    wide p[3] = { { 2, 3 }, { 5, 7 } };\n\
                    wide v = ((wide (*)(wide, double, void *))vectors)(p[0], 4, called[2]);\n\
                    ((void (*)(wide *, void *))loaded)(p, called[3]);\n\
                    return !(((double (*)(double, float, int, void *))scalars)(1, 2, 3, called[0]) == 247\n\
                        && ((float (*)(float, void *))single)(5, called[1]) == 31\n\
                        && ((double (*)(long, double, void *))stacked)(1, 2, called[4]) == 109337\n\
                        && v[0] == 68 && v[1] == 100 && p[2][0] == 17 && p[2][1] == 28);\n\
                }\n";
            let printed = format!("{}{checks}", program.joined(&code));
            common::compiler::run_c_with("pointer-floats", &flags, &printed);
        }
    }
}
