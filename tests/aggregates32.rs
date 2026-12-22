use crate::common;

use std::path::Path;
use std::process::Command;

use vlk::service::Binary;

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
    let mut binary = Binary::open(object).expect("open object");
    let mut code = String::new();
    for function in FUNCTIONS {
        let address = binary.find(function).expect("function exists").addr;
        let printed = binary.decompile(address, None, None).expect("decompile");
        assert!(!printed.contains("unsupported"), "{tag}: {printed}");
        code.push_str(&printed);
    }
    let source = std::fs::read_to_string(common::root().join("tests/cases/aggregates32.c"))
        .expect("read case");
    let declared = declarations(&source);
    assert_eq!(declared.len(), FUNCTIONS.len());
    for declaration in declared {
        assert!(code.contains(declaration), "{tag}: {declaration}\n{code}");
    }
    vlk::render::combine(&code)
}

fn compile(target: &str, flags: &[&str], level: &str, case: &Path, object: &Path) -> bool {
    let mut compiler = Command::new("clang");
    compiler
        .arg(format!("--target={target}"))
        .args([
            "-c",
            "-g",
            "-fno-pic",
            "-fno-inline",
            "-ffp-contract=off",
            level,
        ])
        .args(flags)
        .arg(case)
        .arg("-o")
        .arg(object);
    common::compiler::run(&mut compiler, None).status.success()
}

/// Structures and unions passed to and returned from 32-bit ARM functions
/// travel as the words their storage holds: in core registers, split
/// between the last of them and the stack, in consecutive VFP registers
/// for a homogeneous float aggregate in the VFP variant, or, for a result
/// too large for r0, in memory at an address the caller passes. The
/// printed C declares the structures as the source does, and calls between
/// the functions pass and receive them whole, computing what the source
/// computes.
#[test]
fn arm_aggregates_pass_and_return_as_the_source_declares() {
    let scratch = common::root().join("target/aggregates32-tests");
    std::fs::create_dir_all(&scratch).expect("create scratch directory");
    let case = common::root().join("tests/cases/aggregates32.c");
    let source = std::fs::read_to_string(&case).expect("read case");
    let prelude = "#include <stdio.h>\n";
    let reference = scratch.join("reference.c");
    std::fs::write(&reference, format!("{prelude}{source}{DRIVER}")).expect("write reference");
    let expected = run(&reference, &scratch.join("reference"));
    let mut compiled = 0;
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
    ] {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{}{level}", flags.join(""));
            let object = scratch.join(format!("{tag}.o"));
            if !compile(target, flags, level, &case, &object) {
                vlk_base::skip_test(format!("no compiler for {target} on PATH"));
                continue;
            }
            let code = printed(&object, &tag);
            let printed = scratch.join(format!("{tag}.c"));
            std::fs::write(&printed, format!("{prelude}{code}{DRIVER}")).expect("write printed C");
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
        vlk_base::skip_test("no compiler for a 32-bit ARM target on PATH");
    }
}

/// On a big-endian target the words hold the bytes of a value most
/// significant first, so a member's bits sit at the other end of its word.
/// The printed C, which reads the members of the structures, compiles for
/// that target; this host reads memory the other way, so it cannot run it.
#[test]
fn big_endian_arm_aggregates_compile_for_their_target() {
    let scratch = common::root().join("target/aggregates32-be-tests");
    std::fs::create_dir_all(&scratch).expect("create scratch directory");
    let case = common::root().join("tests/cases/aggregates32.c");
    let mut compiled = 0;
    for (target, flags) in [
        (
            "armebv7a-unknown-linux-gnueabihf",
            &["-marm", "-mfloat-abi=hard"][..],
        ),
        (
            "armebv7a-unknown-linux-gnueabi",
            &["-marm", "-mfloat-abi=soft"],
        ),
    ] {
        for level in ["-O0", "-O2"] {
            let tag = format!("{target}{}{level}", flags.join(""));
            let object = scratch.join(format!("{tag}.o"));
            if !compile(target, flags, level, &case, &object) {
                vlk_base::skip_test(format!("no compiler for {target} on PATH"));
                continue;
            }
            // The linker swaps the instructions to the little-endian order
            // ARMv7 runs them in.
            let linked = scratch.join(format!("{tag}.elf"));
            let output = common::compiler::run(
                Command::new("ld.lld")
                    .args(["-m", "armelfb", "--be8", "--entry=0"])
                    .args(["--unresolved-symbols=ignore-all", "-o"])
                    .arg(&linked)
                    .arg(&object),
                None,
            );
            if !output.status.success() {
                vlk_base::skip_test("no ld.lld for big-endian ARM on PATH");
                continue;
            }
            let code = printed(&linked, &tag);
            let printed = scratch.join(format!("{tag}.c"));
            std::fs::write(&printed, &code).expect("write printed C");
            let output = common::compiler::run(
                Command::new("clang")
                    .arg(format!("--target={target}"))
                    .args(["-std=c17", "-ffreestanding", "-fsyntax-only"])
                    .args(flags)
                    .arg(&printed),
                None,
            );
            assert!(
                output.status.success(),
                "{tag}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            compiled += 1;
        }
    }
    if compiled == 0 {
        vlk_base::skip_test("no compiler for a big-endian 32-bit ARM target on PATH");
    }
}
