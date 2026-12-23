use rustc_hash::FxHashSet;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

use vlk_eval::eval;
use vlk_ir::ir::FunctionIr;

const SYSTEM: &str = "alpine:3.20";
const EMULATOR: &str = "qemu-riscv32";

fn compiler_available() -> bool {
    let probe = Command::new("clang")
        .args([
            "--target=riscv32-linux-gnu",
            "-march=rv32gc_zba_zbb_zbs",
            "--print-supported-cpus",
        ])
        .output();
    match probe {
        Ok(output) if output.status.success() => true,
        other => {
            vlk_base::skip_test(format!(
                "the RV32 hardware check: no RISC-V compiler: {other:?}"
            ));
            false
        }
    }
}

fn compile(assembly: &Path, executable: &Path) {
    let build = Command::new("clang")
        .args([
            "--target=riscv32-linux-gnu",
            "-march=rv32gc_zba_zbb_zbs",
            "-mabi=ilp32d",
            "-fuse-ld=lld",
            "-nostdlib",
            "-static",
            "-Wl,-e,_start",
        ])
        .arg(assembly)
        .arg("-o")
        .arg(executable)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
}

/// Runs the program under the user-mode emulator, installed in a container
/// when the host has none; None when neither can be had.
fn run(directory: &Path, executable: &str) -> Option<Vec<u8>> {
    if let Ok(output) = Command::new(EMULATOR)
        .arg(directory.join(executable))
        .output()
    {
        assert!(
            output.status.success(),
            "{EMULATOR}: {:?}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        return Some(output.stdout);
    }
    let output = Command::new("docker")
        .args(["run", "--rm", "-v"])
        .arg(format!("{}:/check:ro", directory.display()))
        .args([
            SYSTEM,
            "sh",
            "-c",
            &format!(
                "apk add -q --no-progress {EMULATOR} >/dev/null 2>&1 && {EMULATOR} /check/{executable}"
            ),
        ])
        .output();
    match output {
        Ok(output) if output.status.success() => Some(output.stdout),
        other => {
            vlk_base::skip_test(format!("the RV32 hardware check: no emulator: {other:?}"));
            None
        }
    }
}

const SINGLE: &str = "fmv.w.x fa0, a0\nfmv.w.x fa1, a1\n";
/// fa0 holds a1:a0 and fa1 holds a0:a1, high word first.
const DOUBLE: &str = "addi sp, sp, -16\nsw a0, 0(sp)\nsw a1, 4(sp)\nsw a1, 8(sp)\nsw a0, 12(sp)\nfld fa0, 0(sp)\nfld fa1, 8(sp)\naddi sp, sp, 16\n";
/// A NaN result reads as all ones: the processor's NaNs need not match the
/// interpreter's bit for bit.
const SINGLE_RESULT: &str = "fmv.x.w a0, fa0\nfeq.s t0, fa0, fa0\nbnez t0, 1f\nli a0, -1\n1:";

/// The low and the high word of the double in fa0, a NaN as all ones.
fn double_results() -> [String; 2] {
    [0, 4].map(|offset| {
        format!(
            "addi sp, sp, -16\nfsd fa0, 0(sp)\nlw a0, {offset}(sp)\naddi sp, sp, 16\nfeq.d t0, fa0, fa0\nbnez t0, 1f\nli a0, -1\n1:"
        )
    })
}

/// The cases: the code of each takes a0 and a1 and leaves its result in a0.
fn cases() -> Vec<String> {
    let mut cases: Vec<String> = Vec::new();
    let mut case = |code: String| cases.push(code);
    for name in [
        "sh1add", "sh2add", "sh3add", "andn", "orn", "xnor", "min", "minu", "max", "maxu", "rol",
        "ror", "bclr", "bext", "binv", "bset",
    ] {
        case(format!("{name} a0, a0, a1"));
    }
    for name in [
        "clz", "ctz", "cpop", "sext.b", "sext.h", "zext.h", "orc.b", "rev8",
    ] {
        case(format!("{name} a0, a0"));
    }
    for (name, amount) in [
        ("rori", 13),
        ("bclri", 7),
        ("bexti", 31),
        ("binvi", 0),
        ("bseti", 30),
    ] {
        case(format!("{name} a0, a0, {amount}"));
    }
    for name in [
        "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh",
        "mulhsu", "mulhu", "div", "divu", "rem", "remu",
    ] {
        case(format!("{name} a0, a0, a1"));
    }
    for (name, immediate) in [
        ("addi", "-5"),
        ("addi", "2047"),
        ("addi", "0"),
        ("slti", "-1"),
        ("slti", "100"),
        ("sltiu", "1"),
        ("sltiu", "-1"),
        ("xori", "-1"),
        ("xori", "0x555"),
        ("ori", "0x70f"),
        ("andi", "0xff"),
        ("andi", "-16"),
        ("slli", "1"),
        ("slli", "13"),
        ("slli", "31"),
        ("srli", "1"),
        ("srli", "31"),
        ("srai", "7"),
        ("srai", "31"),
    ] {
        case(format!("{name} a0, a0, {immediate}"));
    }
    case("lui a0, 0x12345".to_owned());
    case("lui a0, 0xfffff".to_owned());
    case("lui a2, 0x80000\nadd a0, a0, a2".to_owned());
    case("mv a0, a1".to_owned());
    case("neg a0, a1".to_owned());
    case("add a0, zero, zero".to_owned());
    case("add zero, a0, a1".to_owned());
    for (load, store) in [
        ("lb", "sb"),
        ("lbu", "sb"),
        ("lh", "sh"),
        ("lhu", "sh"),
        ("lw", "sw"),
    ] {
        case(format!(
            "addi sp, sp, -32\nsw a1, 8(sp)\n{store} a0, 8(sp)\n{load} a0, 8(sp)\naddi sp, sp, 32"
        ));
    }
    for branch in ["beq", "bne", "blt", "bge", "bltu", "bgeu"] {
        case(format!("{branch} a0, a1, 1f\nli a0, 0\nret\n1:\nli a0, 1"));
    }
    case("beqz a0, 1f\nmv a0, a1\n1:".to_owned());
    case("bgtz a1, 1f\nneg a1, a1\n1:\nadd a0, a0, a1".to_owned());
    case("jal a2, 1f\n1:\nli a0, 3".to_owned());
    case(
        "2:\nauipc a2, %pcrel_hi(1f)\njalr zero, %pcrel_lo(2b)(a2)\nli a0, 9\n1:\naddi a0, a0, 1"
            .to_owned(),
    );
    for name in [
        "amoswap", "amoadd", "amoxor", "amoand", "amoor", "amomin", "amomax", "amominu", "amomaxu",
    ] {
        case(format!(
            "addi sp, sp, -32\nsw a0, 8(sp)\naddi a2, sp, 8\n{name}.w a3, a1, (a2)\nlw a0, 8(sp)\nxor a0, a0, a3\naddi sp, sp, 32"
        ));
        case(format!(
            "addi sp, sp, -32\nsw a0, 8(sp)\naddi a2, sp, 8\n{name}.w a0, a1, (a2)\naddi sp, sp, 32"
        ));
    }
    for name in ["fcvt.w", "fcvt.wu"] {
        for mode in ["rtz", "rne", "rdn", "rup", "rmm"] {
            case(format!("{DOUBLE}{name}.d a0, fa0, {mode}"));
            case(format!("{SINGLE}{name}.s a0, fa0, {mode}"));
        }
    }
    for compare in ["feq", "flt", "fle"] {
        case(format!("{DOUBLE}{compare}.d a0, fa0, fa1"));
        case(format!("{SINGLE}{compare}.s a0, fa0, fa1"));
    }
    case(format!("{SINGLE}fmv.x.w a0, fa1"));
    case(
        "addi sp, sp, -16\nfmv.w.x fa0, a0\nfsw fa0, 4(sp)\nlw a0, 4(sp)\naddi sp, sp, 16"
            .to_owned(),
    );
    case(
        "addi sp, sp, -16\nsw a0, 4(sp)\nflw fa0, 4(sp)\nfmv.x.w a0, fa0\naddi sp, sp, 16"
            .to_owned(),
    );
    let [low, high] = double_results();
    let double = |operation: &str| {
        [low.as_str(), high.as_str()].map(|result| format!("{DOUBLE}{operation}\n{result}"))
    };
    let mut doubles = Vec::new();
    for sign in ["fsgnj", "fsgnjn", "fsgnjx"] {
        doubles.extend(double(&format!("{sign}.d fa0, fa0, fa1")));
        case(format!("{SINGLE}{sign}.s fa0, fa0, fa1\nfmv.x.w a0, fa0"));
    }
    for extreme in ["fmin", "fmax"] {
        doubles.extend(double(&format!("{extreme}.d fa0, fa0, fa1")));
        case(format!(
            "{SINGLE}{extreme}.s fa0, fa0, fa1\nfmv.x.w a0, fa0"
        ));
    }
    for register in ["fa0", "fa1"] {
        case(format!("{DOUBLE}fclass.d a0, {register}"));
        case(format!("{SINGLE}fclass.s a0, {register}"));
    }
    for unary in ["fmv", "fneg", "fabs"] {
        doubles.extend(double(&format!("{unary}.d fa0, fa1")));
        case(format!("{SINGLE}{unary}.s fa0, fa1\nfmv.x.w a0, fa0"));
    }
    for name in ["fadd", "fsub", "fmul", "fdiv"] {
        doubles.extend(double(&format!("{name}.d fa0, fa0, fa1")));
        case(format!("{SINGLE}{name}.s fa0, fa0, fa1\n{SINGLE_RESULT}"));
    }
    for name in ["fmadd", "fmsub", "fnmsub", "fnmadd"] {
        doubles.extend(double(&format!(
            "fmv.d fa2, fa1\n{name}.d fa0, fa0, fa1, fa2"
        )));
        case(format!(
            "{SINGLE}fmv.w.x fa2, a1\n{name}.s fa0, fa0, fa1, fa2\n{SINGLE_RESULT}"
        ));
    }
    doubles.extend(double("fsqrt.d fa0, fa0"));
    case(format!("{SINGLE}fsqrt.s fa0, fa0\n{SINGLE_RESULT}"));
    case(format!("{DOUBLE}fcvt.s.d fa0, fa0\n{SINGLE_RESULT}"));
    for result in [&low, &high] {
        doubles.push(format!("{SINGLE}fcvt.d.s fa0, fa0\n{result}"));
        for source in ["w", "wu"] {
            doubles.push(format!("fcvt.d.{source} fa0, a0\n{result}"));
        }
    }
    for source in ["w", "wu"] {
        case(format!("fcvt.s.{source} fa0, a0\n{SINGLE_RESULT}"));
    }
    cases.extend(doubles);
    cases
}

const EDGES: [u32; 32] = [
    0,
    1,
    2,
    7,
    31,
    32,
    33,
    255,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_fffe,
    0xffff_ffff,
    0x0123_4567,
    0x89ab_cdef,
    // 1.0, -2.5 and 2^31 as singles; then a signalling NaN, a NaN, an
    // infinity and a subnormal.
    0x3f80_0000,
    0xc020_0000,
    0x4f00_0000,
    0x7f80_0001,
    0x7fc0_0000,
    0xff80_0000,
    // The high words of 1.0, -1.5, 2^31, -2^31 and of an infinity and a
    // NaN, as doubles.
    0x3ff0_0000,
    0xbff8_0000,
    0x41e0_0000,
    0xc1e0_0000,
    0x7ff0_0000,
    0x7ff8_0000,
    // About the ends of the integer types: -2^31, 2^32 and -0.5 as singles,
    // the high words of 2^32 and -0.5 and of the double below 2^31.
    0xcf00_0000,
    0x4f80_0000,
    0xbf00_0000,
    0x41f0_0000,
    0xbfe0_0000,
    0x41df_ffff,
];

#[test]
fn instructions_match_rv32_linux() {
    if !compiler_available() {
        return;
    }
    let scratch =
        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join("target/riscv32-hardware");
    fs::create_dir_all(&scratch).unwrap();
    let cases = cases();
    let size = cases.len() * EDGES.len() * EDGES.len() * 4;
    let mut source = format!(
        ".text\n.global _start\n.type _start, %function\n_start:\n.option push\n.option norelax\nla gp, __global_pointer$\n.option pop\nla s0, cases\nla s1, results\nli s2, {}\n",
        cases.len()
    );
    writeln!(
        source,
        "each_case:\nlw s3, 0(s0)\nla s4, edges\nli s5, {count}\neach_left:\nla s6, edges\nli s7, {count}\neach_right:\nlw a0, 0(s4)\nlw a1, 0(s6)\njalr s3\nsw a0, 0(s1)\naddi s1, s1, 4\naddi s6, s6, 4\naddi s7, s7, -1\nbnez s7, each_right\naddi s4, s4, 4\naddi s5, s5, -1\nbnez s5, each_left\naddi s0, s0, 4\naddi s2, s2, -1\nbnez s2, each_case\nla s1, results\nli s2, {size}\nwrite_more:\nli a0, 1\nmv a1, s1\nmv a2, s2\nli a7, 64\necall\nblez a0, done\nadd s1, s1, a0\nsub s2, s2, a0\nbnez s2, write_more\ndone:\nli a0, 0\nli a7, 93\necall",
        count = EDGES.len()
    )
    .unwrap();
    for (index, code) in cases.iter().enumerate() {
        writeln!(
            source,
            ".balign 4\n.type case_{index}, %function\ncase_{index}:\n{code}\nret\n.size case_{index}, .-case_{index}"
        )
        .unwrap();
    }
    source.push_str(".section .rodata\n.balign 4\ncases:\n");
    for index in 0..cases.len() {
        writeln!(source, ".word case_{index}").unwrap();
    }
    source.push_str("edges:\n");
    for edge in EDGES {
        writeln!(source, ".word {edge:#x}").unwrap();
    }
    writeln!(source, ".bss\n.balign 4\nresults: .space {size}").unwrap();
    let assembly = scratch.join("cases.s");
    let executable = scratch.join("cases.elf");
    fs::write(&assembly, source).unwrap();
    compile(&assembly, &executable);
    let Some(output) = run(&scratch, "cases.elf") else {
        return;
    };
    assert_eq!(output.len(), size);
    let program = vlk_program::program::Program::new(crate::lift::load(&executable).unwrap());
    assert_eq!(program.image().isa, vlk_base::target::Isa::RiscV32);
    let (results, remainder) = output.as_chunks::<4>();
    assert!(remainder.is_empty());
    let mut results = results.iter();
    let mut compared = 0;
    let mut undefined = 0;
    let mut differences = Vec::new();
    for (index, code) in cases.iter().enumerate() {
        let name = format!("case_{index}");
        let function = program
            .image()
            .functions
            .values()
            .find(|function| function.name.as_deref() == Some(&name))
            .unwrap();
        let mut ir = FunctionIr::single_block(program.image().isa, Vec::new());
        ir.blocks = match super::lift(
            &program,
            function.addr,
            function.size.unwrap(),
            &FxHashSet::default(),
        ) {
            Ok(blocks) => blocks,
            Err(error) => panic!("{code}: not lifted: {error}"),
        };
        assert_eq!(super::unsupported(&ir), None, "{code}: {}", ir.render());
        let mut reported = false;
        for left in EDGES {
            for right in EDGES {
                let expected = u32::from_le_bytes(*results.next().unwrap());
                let registers = [
                    (0, u64::from(left)),
                    (1, u64::from(right)),
                    (vlk_arch::arch::riscv64::SP, 0x7fff_0000),
                ];
                match eval::run(&ir, &super::setup(&registers)) {
                    // Registers hold their value zero-extended.
                    eval::Outcome::Return { value, .. } if value == u64::from(expected) => {
                        compared += 1
                    }
                    eval::Outcome::Unknown("division by zero") => undefined += 1,
                    outcome => {
                        if !reported {
                            reported = true;
                            differences.push(format!(
                                "{code}\n  ({left:#x}, {right:#x}): processor {expected:#x}, IR {outcome:?}\n{}",
                                ir.render()
                            ));
                        }
                    }
                }
            }
        }
    }
    assert!(
        differences.is_empty(),
        "{} cases differ\n\n{}",
        differences.len(),
        differences.join("\n\n")
    );
    eprintln!(
        "{compared} RV32 Linux results agree; {undefined} divide by zero, which the IR leaves undefined"
    );
}
