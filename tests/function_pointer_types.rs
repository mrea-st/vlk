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

/// What the function hands on beside the declared parameters, as the structure it found the
/// pointer in, is no argument.
#[test]
fn calls_through_declared_pointers_pass_nothing_else() {
    let source = "struct ops { long tag; short (*one)(int); int (*none)(void); };\n\
                  int pass_member(int x, struct ops *o) { return o->one(x) + 1; }\n\
                  int pass_nothing(int x, struct ops *o) { return o->none() + 1; }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "powerpc64le-linux-gnu",
        "mips64el-linux-gnuabi64",
        "mipsel-linux-gnu",
    ] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("declared-only", &flags, source) else {
            continue;
        };
        for (name, call) in [("pass_member", "(x) + 1"), ("pass_nothing", "() + 1")] {
            let code = decompiled(&mut binary, name);
            assert!(code.contains(call), "{target}\n{code}");
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
        }
    }
}

/// Where the function returns its result in memory the address of that is an argument before
/// the declared ones, or in a register of its own, and the object there takes the result.
#[test]
fn calls_through_declared_pointers_pass_the_address_of_a_result_in_memory() {
    let source = "struct big { long a, b, c, d, e; };\n\
                  struct one { char c; };\n\
                  union wide { long w[6]; char c; };\n\
                  struct ops { long tag; struct big (*big)(long, int *);\n\
                      struct one (*one)(long, int *); union wide (*wide)(long, int *); };\n\
                  long in_memory(struct ops *o, long x, int *p) {\n\
                      struct big r = o->big(x, p); return r.a + r.e; }\n\
                  long in_register(struct ops *o, long x, int *p) { return o->one(x, p).c; }\n\
                  long in_union(struct ops *o, long x, int *p) {\n\
                      union wide r = o->wide(x, p); return r.w[0] + r.w[5]; }\n\
                  long of_parameter(struct big (*f)(long, int *), long x, int *p) {\n\
                      struct big r = f(x, p); return r.a + r.e; }\n";
    // 32-bit PowerPC returns every structure in memory.
    for (target, words, small) in [
        ("x86_64-linux-gnu", false, false),
        ("x86_64-pc-windows-gnu", false, false),
        ("aarch64-linux-gnu", false, false),
        ("arm64-apple-macos", false, false),
        ("i686-linux-gnu", true, true),
        ("armv7-linux-gnueabihf", true, false),
        ("riscv64-linux-gnu", false, false),
        ("riscv32-linux-gnu", true, false),
        ("mips-linux-gnu", true, true),
        ("mips64el-linux-gnuabi64", false, false),
        ("powerpc-linux-gnu", true, true),
        ("powerpc64le-linux-gnu", false, false),
    ] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("result-in-memory", &flags, source) else {
            continue;
        };
        for (name, address) in [
            ("in_memory", true),
            ("in_register", small),
            ("in_union", true),
            ("of_parameter", true),
        ] {
            let code = decompiled(&mut binary, name);
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
            // Structures are not declared on this platform.
            if target == "arm64-apple-macos" {
                let last = code.contains("last argument: result address");
                assert_eq!(last, address, "{target}\n{code}");
                continue;
            }
            // The 64-bit conventions print the call as C has it, with the structure as its value.
            if !words {
                let member = code.contains("(x, p).c");
                let object =
                    (code.lines()).any(|line| line.contains(" = ") && line.ends_with("(x, p);"));
                assert!(if address { object } else { member }, "{target}\n{code}");
                continue;
            }
            let whole = code.contains("(x, p)");
            let after_address = code.contains(", x, p)");
            assert_eq!(
                (whole, after_address),
                (!address, address),
                "{target}\n{code}"
            );
        }
    }
}

/// Where nothing declares the pointer, the register that is only for the address of a result
/// tells: it is passed where the code sets it, for the call alone, to a local or to what the
/// function was given for its own result, and may be passed where it sets it to anything else.
#[test]
fn calls_through_pointers_pass_the_address_of_a_result_in_a_register_of_its_own() {
    let source = "struct big { long a, b, c, d, e; };\n\
                  struct ops { struct big (*big)(long); long (*count)(long); struct big (*scaled)(double); };\n\
                  long local(struct ops *o, long x) {\n\
                      struct big r = o->big(x); return r.a + r.e; }\n\
                  struct big given(struct ops *o, long x) {\n\
                      o->count(x); struct big r = o->big(x); r.b++; return r; }\n\
                  struct big left(struct ops *o, long x) {\n\
                      struct big r = o->big(x); r.b++; return r; }\n\
                  long counted(struct ops *o, long x) { return o->count(x) + 1; }\n\
                  long scaled(struct ops *o, double x) {\n\
                      struct big r = o->scaled(x * 2); return r.a + r.e; }\n";
    for target in ["aarch64-linux-gnu", "arm64-apple-macos"] {
        for level in ["-O0", "-O2"] {
            let target_flag = format!("--target={target}");
            let flags = [target_flag.as_str(), level];
            let Some(mut binary) = common::compiler::object("undeclared-result", &flags, source)
            else {
                continue;
            };
            // Unoptimized code keeps the address the function was given in the frame.
            let optimized = level == "-O2";
            for (name, passed, known) in [
                ("local", true, Some(true)),
                ("given", optimized, None),
                ("left", false, Some(false)),
                ("counted", false, Some(true)),
                ("scaled", true, None),
            ] {
                let code = decompiled(&mut binary, name);
                let what = format!("{target} {level}\n{code}");
                let listed = code.contains("last argument: result address");
                assert_eq!(listed, passed, "{what}");
                let sure = !code.contains("unknown call arguments");
                assert!(known.is_none_or(|known| known == sure), "{what}");
            }
        }
    }
}

/// The address of the function's own result comes before its parameters where it takes the
/// first of their registers, and a structure or a wide integer takes more than one.
#[test]
fn a_called_member_is_that_of_the_parameter_in_the_register() {
    let source = "struct big { long a, b, c, d, e; };\n\
                  struct two { long a, b; };\n\
                  struct first { long tag; long (*run)(struct two, long); };\n\
                  struct second { long tag; int (*run)(void); };\n\
                  struct big result(struct first *f, struct second *s, long x) {\n\
                      struct two t = { x, 7 }; struct big r = { f->run(t, x) }; return r; }\n\
                  long wide(__int128 y, struct first *f, long x) {\n\
                      struct two t = { (long)y, 7 }; return f->run(t, x) + 1; }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "riscv64-linux-gnu",
        "powerpc64le-linux-gnu",
    ] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("own-result", &flags, source) else {
            continue;
        };
        for name in ["result", "wide"] {
            let code = decompiled(&mut binary, name);
            assert!(code.contains("(struct two){ .a = "), "{target}\n{code}");
            assert!(code.contains(".b = 7 }, x"), "{target}\n{code}");
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
        }
    }
}

/// A float is passed in a register of its own, and what the registers have no room for on the
/// stack: the call lists all in the order of the declaration.
#[test]
fn calls_through_declared_pointers_pass_floats_and_words_of_the_stack() {
    let source = "struct ops { long tag; long (*mix)(double, long); double (*narrow)(float, int, double);\n\
                      void (*last)(long, double); long (*floats)(double, double, double, double,\n\
                      double, double, double, double, double); long (*words)(long, long, long, long,\n\
                      long, long, long, long, long); };\n\
                  long mix(double d, long x, struct ops *o) { return o->mix(d, x) + 1; }\n\
                  double narrow(struct ops *o, int i, float f, double d) {\n\
                      return o->narrow(f, i, d) + 1; }\n\
                  void last(struct ops *o, long x, double d) { o->last(x, d); }\n\
                  long floats(struct ops *o, double d, double e) {\n\
                      return o->floats(d, d, d, d, d, d, d, d, e) + 1; }\n\
                  long words(struct ops *o, long x, long y) {\n\
                      return o->words(x, x, x, x, x, x, x, x, y) + 1; }\n";
    for target in [
        "x86_64-linux-gnu",
        "x86_64-pc-windows-gnu",
        "aarch64-linux-gnu",
        "arm64-apple-macos",
        "riscv64-linux-gnu",
        "powerpc64le-linux-gnu",
        "mips64el-linux-gnuabi64",
    ] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("declared-floats", &flags, source) else {
            continue;
        };
        for (name, call) in [
            ("mix", "mix(d, x)"),
            ("narrow", "narrow(f, i, d)"),
            ("last", "last(x, d)"),
            ("floats", "(d, d, d, d, d, d, d, d, e)"),
            ("words", "(x, x, x, x, x, x, x, x, y)"),
        ] {
            // Where a Mach-O function has a parameter after a float is not known.
            if name == "mix" && target.ends_with("macos") {
                continue;
            }
            let code = decompiled(&mut binary, name);
            assert!(code.contains(call), "{target}\n{code}");
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
        }
    }
}

/// A pointer still in its register where it is called is passed to the function it points
/// to only where its type declares a parameter, and with it what the function was given for
/// the next.
#[test]
fn a_called_parameter_is_passed_where_its_type_declares_a_parameter() {
    let source = "void itself(void (*f)(void *)) { f((void *)f); }\n\
                  void nothing(void (*f)(void)) { f(); }\n\
                  long beside(long (*f)(void *, long), long x) { return f((void *)f, x) + 1; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("called-parameter", &flags, source) else {
            continue;
        };
        for (name, call) in [
            ("itself", "    f((void *)f);"),
            ("nothing", "    f();"),
            ("beside", "f((void *)f, x) + 1;"),
        ] {
            let code = decompiled(&mut binary, name);
            assert!(code.contains(call), "{target}\n{code}");
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
        }
    }
}

/// Unoptimized code loads a called pointer into the register of the first argument
/// anyway; it loads it once more to pass it.
#[test]
fn a_called_pointer_is_passed_where_it_is_loaded_for_that() {
    let source = "void itself(void (*f)(void *)) { f((void *)f); }\n\
                  void nothing(void (*f)(void)) { f(); }\n";
    for target in [
        "powerpc64le-linux-gnu",
        "aarch64-linux-gnu",
        "x86_64-linux-gnu",
    ] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O0"];
        let Some(mut binary) = common::compiler::object("loaded-pointer", &flags, source) else {
            continue;
        };
        for (name, call) in [("itself", ")(a0);"), ("nothing", ")();")] {
            let code = decompiled(&mut binary, name);
            assert!(code.contains(call), "{target}\n{code}");
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
        }
    }
}

/// PowerPC code may hold the address of a called variable in the register of the second
/// argument, which leaves the first one a parameter of the function in place.
#[test]
fn a_parameter_before_the_address_of_a_called_variable_is_passed() {
    let source = "extern void (*volatile table)(void *);\n\
                  void call(char *p) { table(p); }\n";
    let flags = ["--target=powerpc64le-linux-gnu", "-O2"];
    let Some(mut binary) = common::compiler::object("called-variable", &flags, source) else {
        return;
    };
    let code = decompiled(&mut binary, "call");
    assert!(code.contains(")(a0"), "{code}");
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

/// Where a function returns one value alone, a float that is read after a call through a
/// pointer is it, whatever the reads take the bits for.
#[test]
fn a_float_a_call_through_a_pointer_returns_alone_is_its_result() {
    let source = "\
        union both { double d; long long i; };\n\
        void bits(double (*g)(void), long long *p) {\n\
            union both u = { g() }; p[0] = u.i ^ 5; p[1] = u.i + 7;\n\
        }\n\
        double plain(double (*g)(void)) { return g() + 1; }\n\
        void kept(double (*g)(void), double *p) { double d = g(); p[0] = d; p[1] = d; }\n";
    for target in [
        "--target=x86_64-pc-windows-msvc",
        "--target=powerpc-linux-gnu",
        "--target=mips-linux-gnu",
    ] {
        let options = [target, "-O2", "-ffreestanding"];
        let Some(mut binary) = common::compiler::object("pointed-float", &options, source) else {
            continue;
        };
        for name in ["bits", "plain", "kept"] {
            let code = common::printed(&mut binary, name);
            assert!(code.contains("((double (*)())a0)("), "{target}\n{code}");
        }
    }
}

/// The registers a structure is returned in are taken from what a call through a pointer
/// leaves in them, also where the pointer is declared to return the structure by name.
#[test]
fn a_structure_a_declared_pointer_returns_is_taken_whole() {
    let source = "\
        struct pair { long x, y; };\n\
        struct point { double x, y; };\n\
        struct singles { float x, y; };\n\
        struct one { long x; };\n\
        void pair(long *p, struct pair (*f)(long *)) { struct pair r = f(p); *p = r.x - r.y; }\n\
        void point(double *p, struct point (*f)(double *)) { struct point r = f(p); *p = r.x - r.y; }\n\
        void singles(float *p, struct singles (*f)(float *)) {\n\
            struct singles r = f(p); *p = r.x - r.y; }\n\
        void one(long *p, struct one (*f)(long *)) { *p = f(p).x - 1; }\n";
    let checks = "\
        ({ long v[2] = { 9, 4 }; pair(v, (void *)longs); v[0] == 5; })\n\
        && ({ double v[2] = { 9, 4 }; point(v, (void *)doubles); v[0] == 5; })\n\
        && ({ float v[2] = { 9, 4 }; singles(v, (void *)floats); v[0] == 5; })\n\
        && ({ long v[2] = { 9, 4 }; one(v, (void *)first); v[0] == 8; })";
    let callees = "\
        struct longs { long x, y; } longs(long *p) { return *(struct longs *)p; }\n\
        struct doubles { double x, y; } doubles(double *p) { return *(struct doubles *)p; }\n\
        struct floats { float x, y; } floats(float *p) { return *(struct floats *)p; }\n\
        long first(long *p) { return *p; }\n";
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("declared-structure", &flags, source)
        else {
            continue;
        };
        let mut code = String::new();
        for name in ["pair", "point", "singles", "one"] {
            code.push_str(&decompiled(&mut binary, name));
        }
        assert!(!code.contains("also returned by"), "{target}\n{code}");
        // A value in one register of the machine is not in one of another.
        if target.starts_with(std::env::consts::ARCH) {
            let program = format!("{code}{callees}int main(void) {{ return !({checks}); }}\n");
            common::compiler::run_c("declared-structure", &program);
        }
    }
}

/// On x86-64 a type may name another convention than the platform's.
#[test]
fn a_call_through_a_pointer_follows_the_convention_its_type_names() {
    let source = "#define OTHER __attribute__((CONVENTION))\n\
                  struct ops { long tag; long (OTHER *two)(int, int); };\n\
                  int parameter(int x, long (OTHER *f)(int, int)) { return f(x + 1, 7) + 1; }\n\
                  int member(int x, struct ops *o) { return o->two(x + 1, 7) + 1; }\n\
                  long six(int x, long (OTHER *f)(int, int, int, int, int, int)) {\n\
                      return f(x, 1, 2, 3, 4, 5); }\n\
                  double real(double x, double (OTHER *f)(int, double)) { return f(3, x); }\n";
    for (target, convention) in [
        ("x86_64-linux-gnu", "ms_abi"),
        ("x86_64-pc-windows-gnu", "sysv_abi"),
    ] {
        let target_flag = format!("--target={target}");
        let define = format!("-DCONVENTION={convention}");
        let flags = [target_flag.as_str(), "-O2", "-g", define.as_str()];
        let Some(mut binary) = common::compiler::object("named-convention", &flags, source) else {
            continue;
        };
        for (name, call) in [
            ("parameter", "f((uint32_t)x + 1, 7) + 1"),
            ("member", "o->two((uint32_t)x + 1, 7) + 1"),
            ("six", "f(x, 1, 2, 3, 4, 5)"),
            ("real", "f(3, x)"),
        ] {
            let code = decompiled(&mut binary, name);
            assert!(code.contains(call), "{target}\n{code}");
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
            assert!(
                code.contains(&format!("__attribute__(({convention}))")),
                "{target}\n{code}"
            );
        }
    }
}

/// So may a function, which then calls other functions by the platform's all the same.
#[test]
fn a_function_follows_the_convention_it_names() {
    let source = "#define OTHER __attribute__((CONVENTION, noinline))\n\
                  long OTHER less(int a, int b) { return a - b; }\n\
                  int OTHER through(int x, long (*f)(int, int)) { return f(x + 1, 7) + 1; }\n\
                  long OTHER last(int a, int b, int c, int d, int e, int f) { return a + f; }\n\
                  long calls(int x) { return less(x, 3) + 1; }\n";
    for (target, convention) in [
        ("x86_64-linux-gnu", "ms_abi"),
        ("x86_64-pc-windows-gnu", "sysv_abi"),
    ] {
        let target_flag = format!("--target={target}");
        let define = format!("-DCONVENTION={convention}");
        let flags = [target_flag.as_str(), "-O2", "-g", define.as_str()];
        let Some(mut binary) = common::compiler::object("own-convention", &flags, source) else {
            continue;
        };
        for (name, text) in [
            ("less", "a - b"),
            ("through", "f((uint32_t)x + 1, 7) + 1"),
            ("last", "a + f"),
            ("calls", "less(x, 3)"),
        ] {
            let code = decompiled(&mut binary, name);
            assert!(code.contains(text), "{target}\n{code}");
            assert!(!code.contains("on entry"), "{target}\n{code}");
        }
    }
}

/// The pointer is followed through the whole function: past branches and calls, through the
/// frame, and from globals and arrays of pointers.
#[test]
fn declared_pointers_are_followed_through_the_whole_function() {
    let source = "struct ops { long tag; short (*narrow)(int); struct ops *next; };\n\
                  struct holder { long tag; struct ops in; };\n\
                  struct ops global; short (*list[4])(int); int g(int);\n\
                  int after_branch(int x, struct ops *o) {\n\
                      if (x > 3) return o->narrow(x) + 1; return 7; }\n\
                  int after_call(int x, struct ops *o) { g(x); return o->narrow(x) + 1; }\n\
                  int in_loop(int x, struct ops *o) {\n\
                      int s = 0; for (int i = 0; i < x; i++) s += o->narrow(i); return s; }\n\
                  int nested(int x, struct holder *h) { return h->in.narrow(x) + 1; }\n\
                  int chained(int x, struct ops *o) { return o->next->narrow(x) + 1; }\n\
                  int from_global(int x, int y) { return global.narrow(x) + 1; }\n\
                  int from_list(int x, int y) { return list[y](x) + 1; }\n\
                  int element(int x, short (**table)(int), int i) { return table[i](x) + 1; }\n\
                  int after_float(double d, int x, struct ops *o) { return o->narrow(x) + 1; }\n";
    for target in [
        "x86_64-linux-gnu",
        "x86_64-pc-windows-gnu",
        "aarch64-linux-gnu",
        "riscv64-linux-gnu",
        "powerpc64le-linux-gnu",
        "mips64el-linux-gnuabi64",
        "i686-linux-gnu",
        "armv7-linux-gnueabihf",
        "riscv32-linux-gnu",
    ] {
        for level in ["-O0", "-O2"] {
            let target_flag = format!("--target={target}");
            let flags = [target_flag.as_str(), level, "-g"];
            let Some(mut binary) = common::compiler::object("whole-function", &flags, source)
            else {
                continue;
            };
            for name in [
                "after_branch",
                "after_call",
                "in_loop",
                "nested",
                "chained",
                "from_global",
                "from_list",
                "element",
                "after_float",
            ] {
                // There the index is added to the address of the offset table first.
                if (target, name) == ("i686-linux-gnu", "from_list") {
                    continue;
                }
                let code = decompiled(&mut binary, name);
                // Where registers hold 32 bits the parameter may be printed as a copy.
                let whole = name == "in_loop"
                    || ["(x)", "(v1)", "(v2)"]
                        .iter()
                        .any(|passed| code.contains(passed));
                assert!(whole, "{target} {level}\n{code}");
                assert!(!code.contains("(*)()"), "{target} {level}\n{code}");
                // Nothing declares what `g` takes.
                let unknown = "/* unknown call arguments */";
                let of_pointer = (code.lines())
                    .any(|line| line.contains(unknown) && !line.contains(&format!("{unknown} g(")));
                assert!(!of_pointer, "{target} {level}\n{code}");
            }
        }
    }
}

/// Which member of a union a call goes through is not known where they declare different
/// functions, so the declaration of none decides what it passes.
#[test]
fn a_called_member_of_a_union_is_none_of_them() {
    let source = "union both { short (*narrow)(int); long (*two)(long, long); };\n\
                  struct ops { long tag; union both in; };\n\
                  long inside(struct ops *o, long y) { return o->in.two(7, y) + 1; }\n\
                  long direct(union both *u, long y) { return u->two(7, y) + 1; }\n";
    for target in [
        "x86_64-linux-gnu",
        "aarch64-linux-gnu",
        "i386-linux-gnu",
        "armv7-linux-gnueabihf",
    ] {
        let target_flag = format!("--target={target}");
        let flags = [target_flag.as_str(), "-O2", "-g"];
        let Some(mut binary) = common::compiler::object("called-union", &flags, source) else {
            continue;
        };
        for name in ["inside", "direct"] {
            let code = decompiled(&mut binary, name);
            assert!(!code.contains("(7) + 1"), "{target}\n{code}");
        }
    }
}

/// What a unit defines is read once for all its functions, whichever is first.
#[test]
fn a_structure_is_passed_alike_whichever_function_is_read_first() {
    let source = "#define OTHER __attribute__((CONVENTION))\n\
                  struct pair { long long a, b; };\n\
                  long long OTHER other(struct pair p) { return p.a - p.b; }\n\
                  long long calls(struct pair (OTHER *f)(struct pair), long long x) {\n\
                      struct pair p = { x, 7 }; return f(p).a + 1; }\n\
                  long long own(struct pair (*f)(struct pair), long long x) {\n\
                      struct pair p = { x, 7 }; return f(p).a + 1; }\n";
    for (target, convention) in [
        ("x86_64-linux-gnu", "ms_abi"),
        ("x86_64-pc-windows-gnu", "sysv_abi"),
    ] {
        let target_flag = format!("--target={target}");
        let define = format!("-DCONVENTION={convention}");
        let flags = [target_flag.as_str(), "-O2", "-g", define.as_str()];
        let printed = |names: [&str; 3]| {
            let mut binary = common::compiler::object("first-read", &flags, source)?;
            let mut printed = names.map(|name| (name.to_owned(), decompiled(&mut binary, name)));
            printed.sort();
            Some(printed)
        };
        let Some(first) = printed(["calls", "own", "other"]) else {
            continue;
        };
        for (_, code) in &first {
            assert!(!code.contains("unknown call arguments"), "{target}\n{code}");
        }
        assert_eq!(Some(first), printed(["other", "own", "calls"]), "{target}");
    }
}
