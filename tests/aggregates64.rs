use crate::common;

use std::fmt::Write as _;

const TARGETS: [(&str, &[&str]); 5] = [
    ("x86_64-linux-gnu", &[]),
    ("aarch64-linux-gnu", &[]),
    ("riscv64-linux-gnu", &["-march=rv64gc", "-mabi=lp64d"]),
    ("powerpc64le-linux-gnu", &[]),
    ("mips64el-linux-gnu", &["-mabi=n64", "-mcpu=mips64r2"]),
];

/// The name and the result type of every function the case defines, in order.
fn functions(source: &str) -> Vec<(&str, &str)> {
    source
        .lines()
        .filter(|line| line.contains(") {"))
        .filter_map(|line| line.split_once('(')?.0.rsplit_once(' '))
        .map(|(result, name)| (name, result))
        .collect()
}

/// Prints what each function named `use_` returns for a few arguments.
fn driver(functions: &[(&str, &str)]) -> String {
    let mut code = String::from("#include <stdio.h>\nint main(void) {\n");
    for (name, result) in functions {
        if name.starts_with("use_") {
            let format = if *result == "double" { "%.9g" } else { "%lld" };
            for argument in [2, 11, 5] {
                writeln!(code, "printf(\"{name} {format}\\n\", {name}({argument}));")
                    .expect("write to a string");
            }
        }
    }
    code.push_str("return 0; }\n");
    code
}

fn run(code: &str) -> String {
    common::compiler::run_c_with("aggregates64", &["-ffp-contract=off"], code)
}

/// Structures returned in registers, of integers, floats and both, reach the
/// caller whole on every 64-bit target: the printed functions compute what
/// the source does. Skipped for a target the compiler does not have.
#[test]
fn structures_returned_in_registers_reach_the_caller_whole() {
    let program = common::Program::default();
    let source = include_str!("cases/aggregates64.c");
    let functions = functions(source);
    let driver = driver(&functions);
    let mut expected = None;
    for (target, flags) in TARGETS {
        for level in ["-O1", "-O2"] {
            let tag = format!("{target}{level}");
            let target = format!("--target={target}");
            let mut all = vec![
                target.as_str(),
                "-g",
                "-ffreestanding",
                "-fno-inline",
                "-ffp-contract=off",
                level,
            ];
            all.extend(flags);
            let Some(mut binary) = common::compiler::object("aggregates64", &all, source) else {
                continue;
            };
            let mut code = String::new();
            for (name, _) in &functions {
                let address = binary.find(name).unwrap().addr;
                code.push_str(&program.decompile(&mut binary, address, None).unwrap());
            }
            for loss in ["also returned by", "also returns", "unsupported"] {
                assert!(!code.contains(loss), "{tag}: {code}");
            }
            let expected = expected.get_or_insert_with(|| run(&format!("{source}{driver}")));
            let printed = run(&format!("{}{driver}", program.joined(&code)));
            assert_eq!(&printed, expected, "{tag}: {code}");
        }
    }
}

/// Without a declaration, a function that fills both integer result
/// registers returns both, the first of which may still hold its argument.
/// Skipped for a target the compiler does not have.
#[test]
fn both_words_of_an_undeclared_result_are_returned() {
    let source = "struct words { long long a, b; };\n\
         __attribute__((noinline)) struct words both(long long a) { struct words r = { a, a + 1 }; return r; }\n\
         long long use(long long x) { struct words r = both(x); return r.a * 3 + r.b; }\n";
    for (target, flags) in TARGETS {
        let target = format!("--target={target}");
        let mut all = vec![target.as_str(), "-O1", "-ffreestanding"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("undeclared-pair", &all, source) else {
            continue;
        };
        for (name, expected) in [("both", "a0, a0 + 1 }"), ("use", "both(a0)")] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(expected), "{target}: {code}");
            assert!(!code.contains("also returned"), "{target}: {code}");
        }
    }
}

/// An argument a function returns past its first result, without a touch, comes back to the
/// callers that use it: the printed functions compute what the source does.
/// Skipped for a target the compiler does not have.
#[test]
fn arguments_returned_as_they_came_reach_the_caller() {
    let program = common::Program::default();
    let source = "typedef struct { long long a, b; } pair;
typedef struct { long long n; double d; } mixed;
typedef struct { double a, b; } floats;
mixed scaled(long long n, double d) { return (mixed){n * 3, d}; }
double use_scaled(long long x) { mixed m = scaled(x, x + 0.5); return m.n - m.d; }
pair third(long long a, long long b, long long c) { return (pair){a + b, c}; }
long long use_third(long long x) { pair p = third(x, 7, x ^ 9); return p.a * 3 + p.b; }
pair outer(long long a, long long b, long long c) { return third(a + 1, b, c); }
long long use_outer(long long x) { pair p = outer(5, x, x * 3); return p.a ^ p.b; }
pair second(long long a, long long b) { while (a > 9) a -= 4; return (pair){a, b}; }
long long use_second(long long x) { pair p = second(x * 5, x + 2); return p.a * 10 + p.b; }
pair chosen(long long a, long long b, long long c) { if (a > b) c = 7; return (pair){a * b, c}; }
long long use_chosen(long long x) { pair p = chosen(x, 6, x + 1); return p.a - p.b; }
floats doubled(double a, double b) { return (floats){a * 2, b}; }
double use_doubled(long long x) { floats f = doubled(x, x + 1.5); return f.a / f.b; }
long long alone(long long a, long long b, long long c) { return a * 7; }
long long use_alone(long long x) { return alone(x, 1, x + 1) + x; }
";
    let functions = functions(source);
    let driver = driver(&functions);
    let expected = run(&format!("{source}{driver}"));
    for (target, flags) in TARGETS {
        let argument = format!("--target={target}");
        let mut all = vec![argument.as_str(), "-O2", "-ffreestanding", "-fno-inline"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("returned-arguments", &all, source) else {
            continue;
        };
        let mut code = String::new();
        for (name, _) in &functions {
            let address = binary.find(name).unwrap().addr;
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        assert!(
            !code.contains("struct vlk_results2 alone"),
            "{target}: {code}"
        );
        let printed = run(&format!("{}{driver}", program.joined(&code)));
        assert_eq!(printed, expected, "{target}: {code}");
    }
}

/// A variadic function is declared as its debug information says, whether it takes a structure
/// or returns one in registers or in memory, and its calls pass what the source does.
/// Skipped for a target the compiler does not have.
#[test]
fn variadic_functions_are_declared_as_the_source_does() {
    let program = common::Program::default();
    let source = "typedef __builtin_va_list list;
struct words { long long a, b; };
struct mixed { long long n; double d; };
struct large { long long a, b, c, d; };
struct words words(int count, ...) { list l; __builtin_va_start(l, count); struct words r = { 0, 1 }; for (int i = 0; i < count; i++) { long long v = __builtin_va_arg(l, long long); r.a += v; r.b ^= v * 3; } __builtin_va_end(l); return r; }
struct mixed mixed(int count, ...) { list l; __builtin_va_start(l, count); struct mixed r = { count, 0.5 }; for (int i = 0; i < count; i++) r.d += __builtin_va_arg(l, long long); __builtin_va_end(l); return r; }
struct large large(int count, ...) { list l; __builtin_va_start(l, count); struct large r = { 0, 1, 2, 3 }; for (int i = 0; i < count; i++) { long long v = __builtin_va_arg(l, long long); r.a += v; r.d ^= v; } __builtin_va_end(l); return r; }
long long taken(struct words p, int count, ...) { list l; __builtin_va_start(l, count); long long r = p.a - p.b; for (int i = 0; i < count; i++) r += __builtin_va_arg(l, long long); __builtin_va_end(l); return r; }
long long use_words(long long x) { struct words r = words(3, x, x + 1, 7LL); return r.a - r.b; }
double use_mixed(long long x) { struct mixed r = mixed(2, x, 9LL); return r.d + r.n; }
long long use_large(long long x) { struct large r = large(3, x, 5LL, x * 2); return r.a + r.b * 3 + r.c * 5 + r.d * 7; }
long long use_taken(long long x) { struct words p = { x, 3 }; return taken(p, 2, 9LL, x); }
long long use_none(long long x) { struct words r = words(0); return r.a * 2 + r.b + x; }
";
    let functions = functions(source);
    let driver = driver(&functions);
    let expected = run(&format!("{source}{driver}"));
    for (target, flags) in TARGETS {
        let argument = format!("--target={target}");
        let mut all = vec![
            argument.as_str(),
            "-g",
            "-O2",
            "-fno-vectorize",
            "-fno-unroll-loops",
            "-ffreestanding",
            "-fno-inline",
        ];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("variadic-structures", &all, source) else {
            continue;
        };
        let mut code = String::new();
        for (name, _) in &functions {
            let address = binary.find(name).unwrap().addr;
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        for heading in [
            "struct words words(int count, ...) {",
            "struct mixed mixed(int count, ...) {",
            "struct large large(int count, ...) {",
            "long long taken(struct words p, int count, ...) {",
        ] {
            assert!(code.contains(heading), "{target}: no `{heading}`: {code}");
        }
        let printed = run(&format!("{}{driver}", program.joined(&code)));
        assert_eq!(printed, expected, "{target}: {code}");
    }
}

/// A function that fills its result in memory by an index, or not on every path, returns the
/// structure its callers read. Skipped for a target the compiler does not have.
#[test]
fn results_in_memory_that_cannot_be_followed_are_returned() {
    let program = common::Program::default();
    let source = "struct table { int v[24]; };
struct large { long long a, b, c, d; };
struct words { long long a, b; };
struct table filled(int x) { struct table r; for (int i = 0; i < 24; i++) r.v[i] = x * i ^ x >> (i & 7); return r; }
struct table changed(const struct table *s, int k) { struct table r = *s; for (int i = 0; i < k; i++) r.v[i] += i; return r; }
struct large partly(int x) { struct large r; if (x > 3) { r.a = x; r.b = 2; } else { r.a = 1; } r.c = x * 3; r.d = 9; return r; }
struct large beside(struct words p, int k) { struct large r; long long *w = &r.a; for (int i = 0; i < k; i++) w[i] = p.a * i + p.b; return r; }
long long use_filled(int x) { struct table r = filled(x); return r.v[3] + r.v[20] * 3; }
long long use_changed(int x) { struct table s = filled(x), r = changed(&s, 9); return r.v[3] + r.v[20] * 3; }
long long use_partly(int x) { struct large r = partly(x); return x > 3 ? r.a + r.b + r.c + r.d : r.a + r.c; }
long long use_beside(long long x) { struct words p = { x, 7 }; struct large r = beside(p, 4); return r.a - r.b + r.c * 5 - r.d; }
";
    let functions = functions(source);
    let driver = driver(&functions);
    let expected = run(&format!("{source}{driver}"));
    let levels = ["-O0", "-O1", "-O2"];
    let builds = TARGETS
        .iter()
        .flat_map(|build| levels.map(|level| (build, level)));
    for ((target, flags), level) in builds {
        let argument = format!("--target={target}");
        let mut all = vec![
            argument.as_str(),
            "-g",
            level,
            "-ffreestanding",
            "-fno-inline",
        ];
        all.extend(*flags);
        let Some(mut binary) = common::compiler::object("unfollowed-results", &all, source) else {
            continue;
        };
        let mut code = String::new();
        for (name, _) in &functions {
            let address = binary.find(name).unwrap().addr;
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        for heading in [
            "struct table filled(int x) {",
            "struct table changed(struct table *s, int k) {",
            "struct large partly(int x) {",
            "struct large beside(struct words p, int k) {",
        ] {
            assert!(
                code.contains(heading),
                "{target}{level}: no `{heading}`: {code}"
            );
        }
        let printed = run(&format!("{}{driver}", program.joined(&code)));
        assert_eq!(printed, expected, "{target}{level}: {code}");
    }
}

/// A call passes a structure on the stack as its callee declares it, however large it is.
/// Skipped for a target the compiler does not have.
#[test]
fn large_structures_are_passed_on_the_stack_by_declaration() {
    let program = common::Program::default();
    let source = "struct table { int v[24]; };
struct table made(int x) { struct table s; for (int i = 0; i < 24; i++) s.v[i] = x * i + (i ^ 5); return s; }
long long two(struct table s, int k) { return s.v[3] * 7 + s.v[17] + k; }
long long use_two(int x) { return two(made(x), 5); }
";
    let functions = functions(source);
    let driver = driver(&functions);
    let expected = run(&format!("{source}{driver}"));
    for (target, flags) in TARGETS {
        let argument = format!("--target={target}");
        let mut all = vec![
            argument.as_str(),
            "-g",
            "-O2",
            "-ffreestanding",
            "-fno-inline",
        ];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("large-structures", &all, source) else {
            continue;
        };
        let mut code = String::new();
        for (name, _) in &functions {
            let address = binary.find(name).unwrap().addr;
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        assert!(!code.contains("(*)("), "{target}: {code}");
        let printed = run(&format!("{}{driver}", program.joined(&code)));
        assert_eq!(printed, expected, "{target}: {code}");
    }
}

/// A structure passed on the stack that the function indexes, or whose address it gives to a
/// call, is the parameter its callers pass, also where registers pass the start of it.
/// Skipped for a target the compiler does not have.
#[test]
fn structures_passed_on_the_stack_that_cannot_be_followed_are_parameters() {
    let program = common::Program::default();
    let source = "struct table { int v[24]; };
struct named { long long a; char name[40]; int n; };
int length(const char *s, int k) { int i = 0; while (s[i] && i < k) i++; return i; }
void bump(int *p, int n) { for (int i = 0; i < n; i++) p[i] += i * 3; }
long long element(struct table s, int k) { return s.v[k]; }
long long before(struct table s, int k) { return s.v[k - 1]; }
long long sum(struct table s, int n) { long long r = 0; for (int i = 0; i < n; i++) r = r * 3 + s.v[i]; return r; }
int inner(struct named s, int k) { return length(s.name, k) + s.n; }
int both(struct table a, struct table b, int k) { return a.v[k] * 5 + b.v[k + 1]; }
int written(struct table s, int k) { s.v[k] = 7; return s.v[0] + s.v[5]; }
int changed(struct table s, int k) { bump(s.v, k); return s.v[2] * 7 + s.v[k - 1]; }
int beside(long long a, long long b, long long c, long long d, long long e, long long f, long long g, long long h, long long i, struct named s, int k) { return s.name[k] + i + s.n; }
struct table made(int x) { struct table s; for (int i = 0; i < 24; i++) s.v[i] = x * i + (i ^ 5); return s; }
struct named names(int x) { struct named s; s.a = x; for (int i = 0; i < 40; i++) s.name[i] = i < 20 + x ? 'a' + i % 7 : 0; s.n = x * 9; return s; }
long long use_element(int x) { return element(made(x), (x & 15) + 3); }
long long use_before(int x) { return before(made(x), (x & 15) + 3); }
long long use_sum(int x) { return sum(made(x), 20); }
long long use_inner(int x) { return inner(names(x), 33); }
long long use_both(int x) { return both(made(x), made(x + 1), x & 7); }
long long use_written(int x) { return written(made(x), x & 7); }
long long use_changed(int x) { return changed(made(x), (x & 7) + 4); }
long long use_beside(int x) { return beside(1, 2, 3, 4, 5, 6, 7, 8, x, names(x), 5); }
";
    let functions = functions(source);
    let driver = driver(&functions);
    let expected = run(&format!("{source}{driver}"));
    let levels = ["-O0", "-O1", "-O2"];
    let builds = TARGETS
        .iter()
        .flat_map(|build| levels.map(|level| (build, level)));
    for ((target, flags), level) in builds {
        let argument = format!("--target={target}");
        let mut all = vec![
            argument.as_str(),
            "-g",
            level,
            "-ffreestanding",
            "-fno-inline",
        ];
        all.extend(*flags);
        let Some(mut binary) = common::compiler::object("stacked-structures", &all, source) else {
            continue;
        };
        let mut code = String::new();
        for (name, _) in &functions {
            let address = binary.find(name).unwrap().addr;
            code.push_str(&program.decompile(&mut binary, address, None).unwrap());
        }
        for heading in [
            "long long element(struct table s, int k) {",
            "long long before(struct table s, int k) {",
            "long long sum(struct table s, int n) {",
            "int inner(struct named s, int k) {",
            "int both(struct table a, struct table b, int k) {",
            "int written(struct table s, int k) {",
            "int changed(struct table s, int k) {",
            "long long i, struct named s, int k) {",
        ] {
            assert!(
                code.contains(heading),
                "{target}{level}: no `{heading}`: {code}"
            );
        }
        let printed = run(&format!("{}{driver}", program.joined(&code)));
        assert_eq!(printed, expected, "{target}{level}: {code}");
    }
}

/// A float that comes back beside an integer the function reads is told where it may be the
/// argument of the next call, through a pointer or not.
/// Skipped for a target the compiler does not have.
#[test]
fn a_float_beside_an_integer_is_told_where_the_next_call_may_take_it() {
    let source = "typedef struct { long long n; double d; } mixed;
mixed outside(long long);
double next(double);
extern long long (*slot)(long long, double);
double reads(long long a) { mixed m = outside(a); return m.n + m.d; }
double direct(long long a) { mixed m = outside(a); return next(m.d) + m.n; }
long long pointer(long long a) { mixed m = outside(a); return slot(m.n + 1, m.d); }
";
    for (target, flags) in TARGETS {
        let argument = format!("--target={target}");
        let mut all = vec![argument.as_str(), "-O2", "-ffreestanding"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("float-beside", &all, source) else {
            continue;
        };
        for (name, callee) in [("direct", "next("), ("pointer", "slot")] {
            let code = common::printed(&mut binary, name);
            let call = code.lines().rfind(|line| line.contains(callee)).unwrap();
            assert!(
                call.contains("unknown call arguments") || call.contains("double value;"),
                "{target}: {code}"
            );
        }
    }
}

/// The vector register both words are loaded through holds no float result.
#[test]
fn words_moved_out_of_a_vector_register_are_no_float() {
    let Some(mut binary) = common::compiler::object(
        "words-through-a-vector",
        &["--target=powerpc64le-linux-gnu", "-O2", "-ffreestanding"],
        "struct words { long long a, b; };\n\
         struct words load(struct words *p, int i) { return p[i]; }\n",
    ) else {
        return;
    };
    let address = binary.find("load").unwrap().addr;
    let code = binary.decompile(address, None).unwrap();
    assert!(!code.contains("double"), "{code}");
}

/// Where no caller tells, a second word that only the return can be for is one, made by the
/// function, loaded beside the first or left by a call whose callers read it.
/// Skipped for a target the compiler does not have.
#[test]
fn a_second_word_no_caller_reads_is_returned() {
    let source = "struct words { long long a, b; };\n\
         struct words moved(long long a, long long b, long long c) { struct words r = { a + c, b ^ c }; return r; }\n\
         struct words load(struct words *p) { return *p; }\n\
         struct words outside(long long a);\n\
         long long reads(long long a) { struct words r = outside(a); return r.a * 3 + r.b; }\n\
         struct words handed(long long a) { return outside(a + 1); }\n\
         long long quotient(long long a, long long b) { return a / b; }\n\
         long long total(long long *p, int n) { long long s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }\n";
    for (target, flags) in TARGETS {
        let target = format!("--target={target}");
        let mut all = vec![target.as_str(), "-O2", "-ffreestanding", "-fno-vectorize"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("unread-pair", &all, source) else {
            continue;
        };
        for (name, words) in [
            ("moved", 2),
            ("load", 2),
            ("handed", 2),
            ("quotient", 1),
            ("total", 1),
        ] {
            let address = binary.find(name).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            let pair = code.contains(&format!("struct vlk_results2 {name}("));
            assert_eq!(pair, words == 2, "{target}: {code}");
        }
    }
}

/// Without a declaration, a function that fills several float result registers returns a
/// structure of them, and a call of a function that nothing declares gives the members
/// read after it. Skipped for a target the compiler does not have.
#[test]
fn undeclared_structures_of_floats_are_returned() {
    let source = "struct two { double a, b; };\n\
         struct two outside(int x);\n\
         __attribute__((noinline)) struct two both(double a) { struct two r = { a, a + 1 }; return r; }\n\
         double use(double x) { struct two r = both(x); return r.a * 3 + r.b; }\n\
         double ask(int x) { struct two r = outside(x); return r.b - r.a; }\n\
         double call(struct two (*f)(int)) { struct two r = f(1); return r.b - r.a; }\n";
    let structure = "struct vlk_results_double_double";
    for (target, flags) in TARGETS {
        let target = format!("--target={target}");
        let mut all = vec![target.as_str(), "-O1", "-ffreestanding"];
        all.extend(flags);
        let Some(mut binary) = common::compiler::object("undeclared-floats", &all, source) else {
            continue;
        };
        for (name, expected) in [
            ("both", format!("{structure} both(double a0)")),
            ("use", format!("{structure} both(")),
            ("ask", format!("{structure} outside(")),
            ("call", format!("({structure} (*)())")),
        ] {
            let code = common::printed(&mut binary, name);
            assert!(code.contains(&expected), "{target}: {code}");
            for loss in ["also returned", "undefined"] {
                assert!(!code.contains(loss), "{target}: {code}");
            }
        }
    }
}

/// Every function of the aggregate fixtures is declared as its source declares it.
#[test]
fn debug_information_declares_aggregates_as_the_source_does() {
    let words = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    let source = std::fs::read_to_string(common::root().join("tests/cases/c/aggregate_abi.c"))
        .expect("the source is there");
    let declared: Vec<String> = source
        .split("\n\n")
        .filter(|part| part.contains("_adjust(") || part.contains("return"))
        .filter_map(|part| Some(format!("{})", words(part.split_once(") {")?.0))))
        .collect();
    assert_eq!(declared.len(), 11, "{declared:?}");
    let mut outcomes = Vec::new();
    for (target, path) in [
        ("x86_64", "metrics/aggregate_abi.x86_64.{}.debug.elf"),
        ("aarch64", "metrics/aggregate_abi.aarch64.{}.debug.elf"),
        ("win64", "metrics/aggregate_abi.win64.{}.debug.dll"),
        ("arm32", "arm32/aggregate_abi.arm.{}.elf"),
        ("arm32be", "arm32be/aggregate_abi.arm.{}.elf"),
        ("riscv32", "riscv32/aggregate_abi.{}.elf"),
        ("riscv64", "riscv64/aggregate_abi.{}.elf"),
        ("mips32", "mips32/aggregate_abi.{}.elf"),
        ("mips32be", "mips32be/aggregate_abi.{}.elf"),
        ("mips32r6", "mips32r6/aggregate_abi.{}.elf"),
        ("mips32r6be", "mips32r6be/aggregate_abi.{}.elf"),
        ("mips64", "mips64/aggregate_abi.{}.elf"),
        ("mips64be", "mips64be/aggregate_abi.{}.elf"),
        ("powerpc", "powerpc/aggregate_abi.{}.elf"),
        ("powerpc64", "powerpc64/aggregate_abi.{}.elf"),
    ] {
        for level in ["O0", "O2"] {
            let mut binary = common::fixture(path.replace("{}", level));
            for declaration in &declared {
                let name = declaration
                    .split(['(', ' '])
                    .find(|word| {
                        word.starts_with("abi_") && declaration.contains(&format!("{word}("))
                    })
                    .expect("a function has a name");
                let code = common::printed(&mut binary, name);
                let outcome = if words(&code).contains(&format!("{declaration} {{")) {
                    Ok(())
                } else {
                    Err(format!("{level}: not `{declaration}`:\n{code}"))
                };
                outcomes.push((format!("{target} {name}"), outcome));
            }
        }
    }
    common::only_known_gaps(&[], &outcomes);
}

/// Targets whose `long double` is an IEEE quad: in two integer registers, and in one
/// vector register. The runtime's functions on quads have the letters in their names.
const QUAD_TARGETS: &[(&[&str], &str)] = &[
    (
        &["--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d"],
        "tf",
    ),
    (&["--target=aarch64-linux-gnu"], "tf"),
    (
        &[
            "--target=powerpc64le-linux-gnu",
            "-mabi=ieeelongdouble",
            "-mfloat128",
        ],
        "kf",
    ),
];

/// A scalar of 16 bytes is one value where it is a parameter, an argument or a result,
/// also where one of its halves alone is read, or passed on the stack.
#[test]
fn scalars_of_two_registers_are_passed_whole() {
    let source = "\
        typedef WIDE wide;\n\
        extern wide outside(wide);\n\
        wide passed(wide x) { return outside(x); }\n\
        wide added(wide x) { return passed(x) + 1; }\n\
        long narrowed(wide x) { return (long)passed(x); }\n\
        void kept(wide *to, wide x) { *to = passed(x); }\n\
        double user(wide x) { kept(&x, x); return (double)narrowed(x); }\n\
        wide last(int a, int b, int c, int d, int e, int f, int g, wide x) {\n\
            return a + b + c + d + e + f + g + x;\n\
        }\n\
        wide split(wide x) { return last(1, 2, 3, 4, 5, 6, 7, x); }\n";
    let quads = QUAD_TARGETS
        .iter()
        .map(|(target, _)| (*target, "_Float128"));
    let pairs: &[&str] = &["--target=powerpc64le-linux-gnu"];
    let targets = quads.chain([(pairs, "__ibm128")]);
    let cases = targets.flat_map(|(target, float)| {
        ["-O1", "-O2"].into_iter().flat_map(move |level| {
            [("long double", float), ("__int128", "__int128")]
                .map(|(wide, printed)| (target, level, wide, printed))
        })
    });
    for (target, level, wide, printed) in cases {
        let options = [target, &["-g", "-fno-inline", level]].concat();
        let source = source.replace("WIDE", wide);
        let Some(mut binary) = common::compiler::object("wide-scalars", &options, &source) else {
            continue;
        };
        let value = format!("union {{ uint64_t words[2]; {printed} value; }}");
        for (name, declared, called) in [
            ("passed", "{} passed({} x)", None),
            ("added", "{} added({} x)", Some("passed")),
            ("narrowed", "long narrowed({} x)", Some("passed")),
            ("kept", "void kept({} *to, {} x)", Some("passed")),
            ("user", "double user({} x)", Some("narrowed")),
            ("last", "int g, {} x)", None),
            ("split", "{} split({} x)", Some("last")),
        ] {
            let code = common::printed(&mut binary, name);
            let declared = declared.replace("{}", printed);
            assert!(code.contains(&format!("{declared} {{")), "{level}\n{code}");
            if let Some(called) = called {
                let call = code
                    .lines()
                    .find(|line| line.starts_with(' ') && line.contains(&format!("{called}(")));
                assert!(
                    call.is_some_and(|call| call.contains(&value)),
                    "{level}\n{code}"
                );
            }
            // Nothing declares `outside`, whose result is a pair of words.
            if name != "passed" {
                for loss in ["also returned by", "unknown call", "unresolved call"] {
                    assert!(!code.contains(loss), "{level}\n{code}");
                }
            }
        }
    }
}

/// The functions of the compiler's runtime and of `<math.h>` on quads are declared by
/// their names, with and without debug information.
#[test]
fn functions_on_quads_are_declared_by_their_names() {
    let source = "\
        long double sinl(long double);\n\
        long double frexpl(long double, int *);\n\
        long double sum(long double x) { return sinl(x) + 1; }\n\
        double narrowed(long double x) { return (double)sinl(x); }\n\
        int less(long double x, long double y) { return x < y; }\n\
        long double parts(long double x, int *e) { return frexpl(x, e); }\n";
    let cases = QUAD_TARGETS
        .iter()
        .flat_map(|(target, letters)| ["-g", "-g0"].map(|debug| (*target, *letters, debug)));
    for (target, letters, debug) in cases {
        let options = [target, &["-O2", debug]].concat();
        let Some(mut binary) = common::compiler::object("quad-names", &options, source) else {
            continue;
        };
        for (name, expected) in [
            ("sum", "_Float128 __addtf3(_Float128, _Float128);"),
            ("narrowed", "double __trunctfdf2(_Float128);"),
            ("less", "int32_t __lttf2(_Float128, _Float128);"),
            ("parts", "#include <math.h>"),
        ] {
            let code = common::printed(&mut binary, name);
            let expected = expected.replace("tf", letters);
            assert!(code.contains(&expected), "{debug}\n{code}");
            assert!(code.contains("typedef long double _Float128;"), "{code}");
            // No code tells which integer registers belong together.
            if name == "sum" && (debug == "-g" || !target[0].contains("riscv64")) {
                assert!(code.contains("_Float128 sum(_Float128 "), "{debug}\n{code}");
            }
            for loss in ["also returned by", "unknown call", "unresolved call"] {
                assert!(!code.contains(loss), "{debug}\n{code}");
            }
        }
    }
}

/// A vector in one register is one value, which the code around a call keeps whole.
#[test]
fn vectors_of_one_register_are_passed_whole() {
    let source = "\
        typedef double wide __attribute__((vector_size(16)));\n\
        wide twice(wide x) { return x + x; }\n\
        wide outer(wide x) { return twice(x) * x; }\n\
        void kept(wide *p) { *p = twice(*p); }\n";
    for target in [
        "--target=aarch64-linux-gnu",
        "--target=x86_64-linux-gnu",
        "--target=powerpc64le-linux-gnu",
    ] {
        let options = [target, "-O2", "-g", "-fno-inline"];
        let Some(mut binary) = common::compiler::object("wide-vectors", &options, source) else {
            continue;
        };
        for (name, declared) in [
            ("twice", "vlk_vector128 twice(vlk_vector128 x) {"),
            ("outer", "vlk_vector128 outer(vlk_vector128 x) {"),
            ("kept", "void kept(vlk_vector128 *p) {"),
        ] {
            let code = common::printed(&mut binary, name);
            assert!(code.contains(declared), "{target}\n{code}");
            assert!(code.contains("vector_size(16)"), "{target}\n{code}");
            for loss in [
                "also returned by",
                "unknown call",
                "unresolved call",
                "undefined",
            ] {
                assert!(!code.contains(loss), "{target}\n{code}");
            }
        }
    }
}

/// The code of `AArch64` tells a vector from a scalar, which leaves no upper half and may
/// still be masked in a whole register. `PowerPC` passes the two in different registers.
#[test]
fn vectors_are_told_from_scalars_without_debug_information() {
    let source = "\
        typedef double wide __attribute__((vector_size(16)));\n\
        wide twice(wide x) { return x + x; }\n\
        wide outer(wide x) { return twice(x) * x; }\n\
        void set(wide *p, wide x) { *p = x; }\n\
        void kept(wide *p) { *p = twice(*p); }\n\
        double sign(double x, double y) { return __builtin_copysign(x, y); }\n\
        void copied(wide *p, const wide *q) { *p = *q; }\n";
    for target in [
        "--target=aarch64-linux-gnu",
        "--target=powerpc64le-linux-gnu",
    ] {
        let options = [target, "-O2", "-fno-inline"];
        let Some(mut binary) = common::compiler::object("shown-vectors", &options, source) else {
            continue;
        };
        for (name, declared, whole) in [
            ("twice", "vlk_vector128 twice(vlk_vector128 a0) {", true),
            ("outer", "vlk_vector128 outer(vlk_vector128 a0) {", true),
            ("set", "vlk_vector128 a1) {", true),
            ("kept", "vlk_vector128 twice(vlk_vector128", true),
            ("sign", "double sign(double a0, double a1) {", false),
            ("copied", "copied(", false),
        ] {
            let code = common::printed(&mut binary, name);
            assert!(code.contains(declared), "{code}");
            assert_eq!(code.contains("vlk_vector128"), whole, "{code}");
            for loss in ["also returned by", "unknown call", "undefined"] {
                assert!(!code.contains(loss), "{code}");
            }
        }
    }
}

/// Beside a vector the code alone shows, a pointer keeps the type its uses give it.
#[test]
fn pointers_beside_shown_vectors_keep_their_types() {
    let source = "\
        typedef long long wide __attribute__((vector_size(16)));\n\
        wide added(long long *p, wide x) { return x + (wide){*p, *p}; }\n\
        wide handed(long long *p, wide x) { return added(p, x) + x; }\n";
    for target in [
        "--target=aarch64-linux-gnu",
        "--target=powerpc64le-linux-gnu",
    ] {
        let options = [target, "-O2", "-fno-inline"];
        let Some(mut binary) = common::compiler::object("shown-pointers", &options, source) else {
            continue;
        };
        for name in ["added", "handed"] {
            let code = common::printed(&mut binary, name);
            let begin = format!("vlk_vector128 {name}(");
            let line = code.lines().find(|line| line.starts_with(&begin));
            let line = line.unwrap_or_else(|| panic!("{code}"));
            assert!(line.ends_with("*a0, vlk_vector128 a1) {"), "{code}");
        }
    }
}

/// A vectorized loop leaves in the registers of vectors what the function then adds up, and
/// one on vectors leaves its result there. `PowerPC` also makes the constants for floats and
/// for what is stored in them.
#[test]
fn what_is_left_in_a_vector_register_is_no_result() {
    let source = "\
        typedef long long wide __attribute__((vector_size(16)));\n\
        int array_sum(const int *p, int n) {\n\
            int s = 0;\n\
            for (int i = 0; i < n; i++) s += p[i];\n\
            return s;\n\
        }\n\
        wide vector_sum(const wide *p, int n) {\n\
            wide s = {0, 0};\n\
            for (int i = 0; i < n; i++) s += p[i];\n\
            return s;\n\
        }\n\
        double line(double x) { return x * 3 + 1; }\n\
        double one(void) { return 1; }\n\
        struct pair { double a, b; } two(void) { return (struct pair){1, 2}; }\n\
        int ones(int *p) { p[0] = p[1] = p[2] = p[3] = 1; return 0; }\n";
    for target in [
        "--target=aarch64-linux-gnu",
        "--target=powerpc64le-linux-gnu",
    ] {
        let options = [target, "-O2"];
        let Some(mut binary) = common::compiler::object("vector-loops", &options, source) else {
            continue;
        };
        for (name, declared) in [
            ("array_sum", "int32_t array_sum("),
            ("line", "double line(double a0) {"),
            ("one", "double one(void) {"),
            ("two", "double_double two(void) {"),
            ("ones", "int32_t ones("),
        ] {
            let code = common::printed(&mut binary, name);
            assert!(code.contains(declared), "{code}");
            assert!(!code.contains("vlk_vector128"), "{code}");
        }
        let code = common::printed(&mut binary, "vector_sum");
        assert!(code.contains("vlk_vector128 vector_sum("), "{code}");
    }
}

/// ELF v2 returns a vector in v2 whatever makes it, and takes one there beside integers
/// and doubles, each kind in registers of its own.
#[test]
fn powerpc_vectors_are_shown_by_their_registers() {
    let source = "\
        typedef long long wide __attribute__((vector_size(16)));\n\
        wide zero(void) { return (wide){0, 0}; }\n\
        wide mixed(long a, wide x, wide y) { return y + (wide){a, a}; }\n\
        wide passed(long a, wide x, wide y) { return mixed(a, x, y) + x; }\n";
    let options = [
        "--target=powerpc64le-linux-gnu",
        "-mcpu=power8",
        "-O2",
        "-fno-inline",
    ];
    let Some(mut binary) = common::compiler::object("vector-registers", &options, source) else {
        return;
    };
    for (name, declared) in [
        ("zero", "vlk_vector128 zero(void) {"),
        (
            "mixed",
            "vlk_vector128 mixed(uint64_t a0, vlk_vector128 a1, vlk_vector128 a2) {",
        ),
        (
            "passed",
            "vlk_vector128 passed(int64_t a0, vlk_vector128 a1, vlk_vector128 a2) {",
        ),
    ] {
        let code = common::printed(&mut binary, name);
        assert!(code.contains(declared), "{code}");
        for loss in ["also returned by", "unknown call", "undefined"] {
            assert!(!code.contains(loss), "{code}");
        }
    }
}

/// Where the registers a declared structure takes are not known, the code tells both words.
/// Skipped for a target the compiler does not have.
#[test]
fn a_declared_structure_without_a_known_place_is_returned_whole() {
    let source = "struct words { long long a, b; };
__attribute__((noinline)) struct words both(long long a) { struct words r = { a * 3, a + 1 }; return r; }
long long use(long long x) { struct words r = both(x); return r.a - r.b; }
";
    for target in [
        "arm64-apple-macosx",
        "x86_64-apple-macosx",
        "aarch64-pc-windows-msvc",
    ] {
        let flag = format!("--target={target}");
        let flags = [flag.as_str(), "-O2", "-g", "-gdwarf-4", "-ffreestanding"];
        let Some(mut binary) = common::compiler::object("unplaced-pair", &flags, source) else {
            continue;
        };
        let prefix = if target.contains("apple") { "_" } else { "" };
        for (name, expected) in [
            ("both", "return (struct vlk_results2){ a0 * 3, a0 + 1 };"),
            ("use", "both("),
        ] {
            let address = binary.find(&format!("{prefix}{name}")).unwrap().addr;
            let code = binary.decompile(address, None).unwrap();
            assert!(code.contains(expected), "{target}: {code}");
            assert!(!code.contains("also returned"), "{target}: {code}");
        }
    }
}
