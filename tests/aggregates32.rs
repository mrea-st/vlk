use crate::common;

use std::path::Path;

use vlk::service::Binary;

const SOURCE: &str = include_str!("cases/aggregates32.c");

const FUNCTIONS: [&str; 18] = [
    "pair_sum",
    "brighten",
    "swap",
    "split_sum",
    "wide_split",
    "make",
    "dot",
    "scale",
    "lerp",
    "sum3",
    "cross",
    "spill",
    "backfill",
    "as_bits",
    "flip",
    "call_all",
    "relay",
    "use_all",
];

/// Passes each function structures built from a few integers and floats
/// and prints every member of what it returns.
const DRIVER: &str = r#"
static void show(double value) { if (value != value) puts("nan"); else printf("%a\n", value); }
int main(void) {
    int ints[] = { 0, 1, -3, 1000, 77777 };
    float floats[] = { 0.0f, 1.5f, -2.25f, 1e10f };
    for (int i = 0; i < 5; i++) {
        int x = ints[i];
        struct pair p = { x, (short)(x * 5 + 3) };
        printf("%d\n", pair_sum(p, x - 1));
        struct rgb c = { (unsigned char)x, (unsigned char)(x * 3), (unsigned char)(x + 200) };
        struct rgb r = brighten(c, x + 2);
        printf("%d %d %d\n", r.r, r.g, r.b);
        struct half h = { (short)x, (short)(x * 9) };
        struct half s = swap(h);
        printf("%d %d\n", s.lo, s.hi);
        struct quad q = { { x, 2 * x, x - 5, -x } };
        printf("%d\n", split_sum(x, x + 11, q));
        struct wide w = { (long long)x * 123456789, x * 2 };
        printf("%lld\n", wide_split(x - 4, w));
        struct big b = make(x);
        printf("%d %d %d %d %d %d\n", b.v[0], b.v[1], b.v[2], b.v[3], b.v[4], b.v[5]);
        union bits u = { .u = (unsigned)x * 2654435761u };
        printf("%u\n", as_bits(u, i));
        union bits f = flip(u);
        printf("%u\n", f.u);
        for (int j = 0; j < 4; j++) {
            float y = floats[j];
            struct v2 v = { y, (float)x }, t = { (float)x, -y };
            show(dot(v, t));
            struct v2 sc = scale(v, y + 1.0f);
            show(sc.x);
            show(sc.y);
            struct v4 a = { y, (float)x, 1.0f, -y }, z = { (float)x, y, y * 2.0f, 3.0f };
            struct v4 l = lerp(a, z, 0.75f);
            show(l.x);
            show(l.y);
            show(l.z);
            show(l.w);
            struct d3 d = { y, x, -1.5 }, e = { 0.25, y * 3.0, x };
            show(sum3(d));
            struct d3 cr = cross(d, e);
            show(cr.a);
            show(cr.b);
            show(cr.c);
            show(spill(d, e, cr, y * 0.5f));
            show(backfill(y, x * 0.5, v, y - 1.0f));
            show(call_all(x, y));
            show(use_all(x, y));
        }
    }
    return 0;
}
"#;

fn run(program: &str) -> String {
    common::compiler::run_c_with(
        "aggregates32",
        &["-ffp-contract=off"],
        &format!("#include <stdio.h>\n{program}{DRIVER}"),
    )
}

/// The parameter list of every function the case defines, as it declares it.
fn declarations(source: &str) -> Vec<&str> {
    source
        .lines()
        .filter(|line| line.starts_with(|first: char| first.is_ascii_lowercase()))
        .filter_map(|line| line.find(") {").map(|end| &line[..=end]))
        .collect()
}

/// The printed C of every function, combined into one translation unit,
/// with each function declared as the source declares it.
fn printed(object: &Path, tag: &str) -> String {
    let program = common::Program::default();
    let mut binary = Binary::open(object).expect("open object");
    let mut code = String::new();
    for function in FUNCTIONS {
        let address = binary.find(function).expect("function exists").addr;
        let printed = program
            .decompile(&mut binary, address, None)
            .expect("decompile");
        assert!(!printed.contains("unsupported"), "{tag}: {printed}");
        code.push_str(&printed);
    }
    let declared = declarations(SOURCE);
    assert_eq!(declared.len(), FUNCTIONS.len());
    for declaration in declared {
        assert!(code.contains(declaration), "{tag}: {declaration}\n{code}");
    }
    program.joined(&code)
}

fn compile(target: &str, flags: &[&str], level: &str) -> Option<common::compiler::Built> {
    let target = format!("--target={target}");
    let mut all = vec![
        target.as_str(),
        "-g",
        "-fno-pic",
        "-fno-inline",
        "-ffp-contract=off",
        level,
    ];
    all.extend(flags);
    common::compiler::object_file("aggregates32", &all, SOURCE)
}

/// Structures and unions passed to and returned from functions of targets of
/// 32-bit words travel as the words their storage holds: in integer registers,
/// split between the last of them and the stack, in floating-point registers
/// where the convention has them for structures of floats, or in memory at an
/// address the caller passes. The
/// printed C declares the structures as the source does, and calls between
/// the functions pass and receive them whole, computing what the source
/// computes.
#[test]
fn aggregates_pass_and_return_as_the_source_declares() {
    let expected = run(SOURCE);
    for (target, flags) in [
        (
            "armv7-unknown-linux-gnueabihf",
            &["-marm", "-mfloat-abi=hard"][..],
        ),
        (
            "thumbv7-unknown-linux-gnueabihf",
            &["-mthumb", "-mfloat-abi=hard"],
        ),
        (
            "armv7-unknown-linux-gnueabi",
            &["-marm", "-mfloat-abi=soft"],
        ),
        (
            "thumbv7-unknown-linux-gnueabi",
            &["-mthumb", "-mfloat-abi=soft"],
        ),
        (
            "riscv32-unknown-linux-gnu",
            &["-march=rv32gc", "-mabi=ilp32d"],
        ),
        (
            "riscv32-unknown-linux-gnu",
            &["-march=rv32imac", "-mabi=ilp32"],
        ),
        ("mipsel-unknown-linux-gnu", &["-mips32r2"]),
    ] {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{}{level}", flags.join(""));
            let Some(object) = compile(target, flags, level) else {
                continue;
            };
            assert_eq!(run(&printed(&object, &tag)), expected, "{tag}");
        }
    }
}

/// On a big-endian target the words hold the bytes of a value most
/// significant first, so a member's bits sit at the other end of its word.
/// The printed C, which reads the members of the structures, compiles for
/// that target; this host reads memory the other way, so it cannot run it.
#[test]
fn big_endian_aggregates_compile_for_their_target() {
    for (target, flags) in [
        (
            "armebv7a-unknown-linux-gnueabihf",
            &["-marm", "-mfloat-abi=hard"][..],
        ),
        (
            "armebv7a-unknown-linux-gnueabi",
            &["-marm", "-mfloat-abi=soft"],
        ),
        ("mips-unknown-linux-gnu", &["-mips32r2"]),
        ("powerpc-unknown-linux-gnu", &[]),
    ] {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{}{level}", flags.join(""));
            let Some(mut object) = compile(target, flags, level) else {
                continue;
            };
            if target.starts_with("arm") {
                // The linker swaps the instructions to the little-endian order
                // ARMv7 runs them in.
                object = common::compiler::link(
                    "aggregates32-be",
                    &[
                        "-m",
                        "armelfb",
                        "--be8",
                        "--entry=0",
                        "--unresolved-symbols=ignore-all",
                    ],
                    &[&object],
                );
            }
            let target = format!("--target={target}");
            let mut all = vec![target.as_str(), "-ffreestanding"];
            all.extend(flags);
            common::compiler::object_file("aggregates32-printed", &all, &printed(&object, &tag));
        }
    }
}
