use rustc_hash::FxHashSet;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

use vlk_eval::eval;
use vlk_ir::ir::FunctionIr;

const SYSTEM: &str = "alpine:3.20";

fn compiler_available() -> bool {
    let probe = Command::new("clang")
        .args(["--target=powerpc-linux-gnu", "--print-supported-cpus"])
        .output();
    match probe {
        Ok(output) if output.status.success() => true,
        other => {
            vlk_base::skip_test(format!(
                "the PowerPC hardware check: no PowerPC compiler: {other:?}"
            ));
            false
        }
    }
}

fn compile(assembly: &Path, executable: &Path) {
    let build = Command::new("clang")
        .args([
            "--target=powerpc-linux-gnu",
            "-fno-pic",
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

/// Runs the program under a user-mode emulator installed in a container;
/// None when the container or the emulator cannot be had.
fn run(directory: &Path, executable: &str) -> Option<Vec<u8>> {
    if let Ok(output) = Command::new("qemu-ppc")
        .arg(directory.join(executable))
        .output()
    {
        assert!(
            output.status.success(),
            "qemu-ppc: {:?}: {}",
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
            &format!("apk add -q --no-progress qemu-ppc >/dev/null 2>&1 && ulimit -c 0 && qemu-ppc /check/{executable}"),
        ])
        .output();
    match output {
        Ok(output) if output.status.success() => Some(output.stdout),
        other => {
            vlk_base::skip_test(format!(
                "the PowerPC hardware check: no emulator: {other:?}"
            ));
            None
        }
    }
}

/// Clears the carry, overflow and summary overflow bits and the condition
/// register, which a case may read.
const CLEAR: &str = "li 12, 0\nmtxer 12\nmtcrf 255, 12\n";
/// A frame for cases that go through memory; the words of r3 and r4 are
/// at 8 and 12 and the case leaves its result at 16.
const ENTER: &str = "stwu 1, -32(1)\nstw 3, 8(1)\nstw 4, 12(1)\n";
const LEAVE: &str = "lwz 3, 16(1)\naddi 1, 1, 32\n";

/// The cases: the code of each takes r3 and r4 and leaves its result in
/// r3.
fn cases() -> Vec<String> {
    let mut cases: Vec<String> = Vec::new();
    let mut case = |code: &str| cases.push(format!("{CLEAR}{code}"));
    for name in [
        "add", "subf", "and", "andc", "or", "orc", "xor", "nand", "nor", "eqv", "slw", "srw",
        "sraw", "mullw", "mulhw", "mulhwu", "divw", "divwu",
    ] {
        case(&format!("{name} 3, 3, 4"));
        // The record form, and the whole condition register after it.
        case(&format!("{name}. 3, 3, 4\nmfcr 3"));
    }
    for name in ["neg", "extsb", "extsh", "cntlzw"] {
        case(&format!("{name} 3, 3"));
        case(&format!("{name}. 3, 3\nmfcr 3"));
    }
    // The carry, read by adding it to zero.
    for name in ["addc", "subfc"] {
        case(&format!(
            "{name} 3, 3, 4\nli 5, 0\naddze 5, 5\nslwi 5, 5, 8\nxor 3, 3, 5"
        ));
    }
    for name in ["adde", "subfe"] {
        for carry in ["addic 5, 4, -1", "li 5, 0\naddic 5, 5, 0"] {
            case(&format!(
                "{carry}\n{name} 3, 3, 4\nli 5, 0\naddze 5, 5\nslwi 5, 5, 8\nxor 3, 3, 5"
            ));
        }
    }
    for name in ["addze", "addme", "subfze", "subfme"] {
        case(&format!(
            "addic 5, 4, -1\n{name} 3, 3\nli 5, 0\naddze 5, 5\nslwi 5, 5, 8\nxor 3, 3, 5"
        ));
    }
    for (name, immediate) in [
        ("addic", "-1"),
        ("addic", "100"),
        ("subfic", "0"),
        ("subfic", "-7"),
    ] {
        case(&format!(
            "{name} 3, 3, {immediate}\nli 5, 0\naddze 5, 5\nslwi 5, 5, 8\nxor 3, 3, 5"
        ));
    }
    case("addic. 3, 3, -1\nmfcr 3");
    for amount in [0, 1, 13, 31] {
        case(&format!(
            "srawi 3, 3, {amount}\nli 5, 0\naddze 5, 5\nslwi 5, 5, 8\nxor 3, 3, 5"
        ));
    }
    case("sraw 3, 3, 4\nli 5, 0\naddze 5, 5\nslwi 5, 5, 8\nxor 3, 3, 5");
    // A trap on any difference of a register from itself does not happen.
    for conditions in [3, 11, 19, 24, 27] {
        case(&format!("tw {conditions}, 3, 3"));
    }
    // The overflow forms set summary overflow, which cr0 copies.
    for name in ["addo", "subfo", "mullwo"] {
        case(&format!("{name}. 3, 3, 4\nmfcr 3"));
    }
    case("nego. 3, 3\nmfcr 3");
    for (name, immediate) in [
        ("addi", "-5"),
        ("addis", "0x7fff"),
        ("mulli", "-3"),
        ("ori", "0x8001"),
        ("oris", "0x8001"),
        ("xori", "0xffff"),
        ("xoris", "0xffff"),
        ("andi.", "0xff0f"),
        ("andis.", "0x8001"),
    ] {
        case(&format!("{name} 3, 3, {immediate}"));
    }
    case("andi. 3, 3, 0x8000\nmfcr 3");
    for (shift, begin, end) in [
        (0, 0, 31),
        (5, 3, 20),
        (31, 31, 31),
        (8, 24, 7),
        (16, 16, 15),
    ] {
        case(&format!("rlwinm 3, 3, {shift}, {begin}, {end}"));
        case(&format!("rlwimi 3, 4, {shift}, {begin}, {end}"));
        case(&format!("rlwnm 3, 3, 4, {begin}, {end}"));
    }
    case("rlwinm. 3, 3, 1, 0, 0\nmfcr 3");
    for (load, store) in [
        ("lbz", "stb"),
        ("lhz", "sth"),
        ("lha", "sth"),
        ("lwz", "stw"),
    ] {
        case(&format!(
            "{ENTER}stw 4, 16(1)\n{store} 3, 16(1)\n{load} 3, 16(1)\nstw 3, 16(1)\n{LEAVE}"
        ));
    }
    for (load, store) in [
        ("lbzx", "stbx"),
        ("lhzx", "sthx"),
        ("lhax", "sthx"),
        ("lwzx", "stwx"),
    ] {
        case(&format!(
            "{ENTER}stw 4, 16(1)\nli 5, 16\n{store} 3, 1, 5\n{load} 3, 1, 5\nstw 3, 16(1)\n{LEAVE}"
        ));
    }
    case(&format!(
        "{ENTER}li 5, 16\nstwbrx 3, 1, 5\nlhbrx 6, 1, 5\nlwz 3, 16(1)\nxor 3, 3, 6\nstw 3, 16(1)\n{LEAVE}"
    ));
    case(&format!(
        "{ENTER}stw 4, 16(1)\nli 5, 16\nlwbrx 3, 1, 5\nstw 3, 16(1)\n{LEAVE}"
    ));
    // The update forms leave the address in the base register.
    case(&format!(
        "{ENTER}addi 5, 1, 4\nlwzu 3, 4(5)\nstwu 4, 8(5)\nsubf 5, 1, 5\nlwz 6, 16(1)\nxor 3, 3, 6\nadd 3, 3, 5\nstw 3, 16(1)\n{LEAVE}"
    ));
    case(&format!(
        "{ENTER}stw 3, 16(1)\naddi 5, 1, 12\nli 6, -2\nlbzux 3, 5, 6\nli 6, 6\nsthux 4, 5, 6\nsubf 5, 1, 5\nlwz 6, 16(1)\nxor 3, 3, 6\nadd 3, 3, 5\nstw 3, 16(1)\n{LEAVE}"
    ));
    case(&format!(
        "{ENTER}stw 4, 20(1)\nstw 3, 24(1)\nmr 29, 4\nmr 30, 3\nmr 31, 4\nstmw 29, 8(1)\nlmw 28, 12(1)\nxor 3, 28, 29\nslwi 30, 30, 1\nadd 3, 3, 30\nsubf 3, 31, 3\nstw 3, 16(1)\n{LEAVE}"
    ));
    // Compares into every field, read back whole and as single bits.
    for (compare, field) in [("cmpw", 0), ("cmplw", 3), ("cmpw", 7), ("cmplw", 1)] {
        case(&format!("{compare} {field}, 3, 4\nmfcr 3"));
    }
    case("cmpwi 5, 3, -1\ncmplwi 6, 4, 0x8000\nmfcr 3");
    case("cmpw 3, 4\nmfcr 3\nrlwinm 3, 3, 1, 31, 31");
    case("cmpw 2, 3, 4\nmfcr 3\nrlwinm 3, 3, 11, 31, 31");
    for logic in [
        "crand", "crandc", "cror", "crorc", "crxor", "crnand", "crnor", "creqv",
    ] {
        case(&format!(
            "cmpw 3, 4\ncmplw 1, 4, 3\n{logic} 9, 0, 5\nmfcr 3"
        ));
    }
    case("cmpw 3, 4\nmcrf 6, 0\nmfcr 3");
    case("mtcrf 255, 3\nmfcr 3");
    case("mtcrf 0x81, 3\nmfcr 3");
    case("mtxer 3\nli 3, 0\naddze 3, 3\nmfcr 4\nslwi 4, 4, 1\nor 3, 3, 4");
    case("mtxer 3\nmr. 3, 4\nmfcr 3");
    case("mtctr 3\nmfctr 3");
    case("mflr 5\nmtlr 4\nmflr 3\nmtlr 5");
    // Branches on condition bits and on the count.
    for branch in ["beq", "bne", "blt", "bge", "bgt", "ble", "bso", "bns"] {
        case(&format!(
            "cmpw 3, 4\n{branch} 1f\nli 3, 5\nblr\n1:\nli 3, 9"
        ));
    }
    case("cmplw 6, 3, 4\nblt 6, 1f\nli 3, 5\nblr\n1:\nli 3, 9");
    case("andi. 4, 4, 7\naddi 4, 4, 1\nmtctr 4\n1:\naddi 3, 3, 3\nbdnz 1b");
    case(
        "andi. 4, 4, 7\naddi 4, 4, 1\nmtctr 4\ncmpwi 3, 0\nli 3, 0\n1:\naddi 3, 3, 1\nbdnzt 2, 1b",
    );
    case("cmpwi 3, 0\nli 5, 3\nmtctr 5\nli 3, 0\n1:\naddi 3, 3, 1\nbdzf 2, 1b");
    // Conditional returns.
    case("cmpw 3, 4\nmr 3, 4\nbltlr\nli 3, 9");
    case("cmplw 3, 4\nli 3, 0\nbgtlr\nli 3, 9");
    case("mflr 6\nbcl 20, 31, 1f\n1:\nmflr 5\nbcl 20, 31, 2f\n2:\nmflr 3\nmtlr 6\nsubf 3, 5, 3");
    float_cases(&mut case);
    case("b 1f\naddi 3, 3, 3\n1:\nadd 3, 3, 4");
    cases
}

/// A single takes its bits from r3 and r4; a double takes r3 as the high
/// word of the first and r4 as the low word, and r4 and r3 for the second.
/// A NaN result is given as one fixed value: the IR does not model which
/// NaN an operation gives.
fn float_cases(case: &mut impl FnMut(&str)) {
    const SINGLES: &str = "lfs 1, 8(1)\nlfs 2, 12(1)\n";
    const DOUBLES: &str = "lfd 1, 8(1)\nstw 4, 16(1)\nstw 3, 20(1)\nlfd 2, 16(1)\n";
    const SINGLE_RESULT: &str =
        "stfs 4, 16(1)\nfcmpu 7, 4, 4\nbnu 7, 9f\nlis 5, 0x7fc0\nstw 5, 16(1)\n9:\n";
    const DOUBLE_RESULT: &str = "stfd 4, 20(1)\nlwz 5, 20(1)\nlwz 6, 24(1)\nxor 5, 5, 6\nstw 5, 16(1)\nfcmpu 7, 4, 4\nbnu 7, 9f\nlis 5, 0x7ff8\nstw 5, 16(1)\n9:\n";
    let mut float = |body: &str| case(&format!("{ENTER}{body}{LEAVE}"));
    for name in ["fadd", "fsub", "fdiv"] {
        float(&format!("{SINGLES}{name}s 4, 1, 2\n{SINGLE_RESULT}"));
        float(&format!("{DOUBLES}{name} 4, 1, 2\n{DOUBLE_RESULT}"));
    }
    float(&format!("{SINGLES}fmuls 4, 1, 2\n{SINGLE_RESULT}"));
    float(&format!("{DOUBLES}fmul 4, 1, 2\n{DOUBLE_RESULT}"));
    for name in ["fmadd", "fmsub", "fnmadd", "fnmsub"] {
        float(&format!("{SINGLES}{name}s 4, 1, 2, 1\n{SINGLE_RESULT}"));
        float(&format!("{DOUBLES}{name} 4, 1, 2, 2\n{DOUBLE_RESULT}"));
    }
    for name in ["fneg", "fabs", "fnabs", "fmr"] {
        float(&format!("{SINGLES}{name} 4, 1\n{SINGLE_RESULT}"));
        float(&format!("{DOUBLES}{name} 4, 1\n{DOUBLE_RESULT}"));
    }
    // The sign of a NaN is its own.
    float(&format!("{SINGLES}fneg 4, 1\nstfs 4, 16(1)\n"));
    float(&format!("{SINGLES}fabs 4, 1\nstfs 4, 16(1)\n"));
    float(&format!("{DOUBLES}frsp 4, 1\n{SINGLE_RESULT}"));
    float(&format!("{SINGLES}fsel 4, 1, 2, 1\n{SINGLE_RESULT}"));
    float(&format!("{DOUBLES}fsel 4, 2, 1, 2\n{DOUBLE_RESULT}"));
    for name in ["fctiwz", "fctiw"] {
        float(&format!(
            "{SINGLES}{name} 4, 1\nstfd 4, 16(1)\nlwz 5, 20(1)\nstw 5, 16(1)\n"
        ));
        float(&format!(
            "{DOUBLES}{name} 4, 2\nstfd 4, 16(1)\nlwz 5, 20(1)\nstw 5, 16(1)\n"
        ));
    }
    // A word converted to a double the way compilers do it, through the
    // bits of 2**52 plus the word.
    float(&format!(
        "lis 5, 0x4330\nstw 5, 16(1)\nxoris 3, 3, 0x8000\nstw 3, 20(1)\nlfd 1, 16(1)\nlis 3, 0x8000\nstw 3, 20(1)\nlfd 2, 16(1)\nfsub 4, 1, 2\n{DOUBLE_RESULT}"
    ));
    for unordered in [true, false] {
        let compare = if unordered { "fcmpu" } else { "fcmpo" };
        float(&format!(
            "{SINGLES}{compare} 3, 1, 2\nmfcr 5\nstw 5, 16(1)\n"
        ));
        float(&format!(
            "{DOUBLES}{compare} 0, 2, 1\nmfcr 5\nstw 5, 16(1)\n"
        ));
    }
    float(&format!(
        "{SINGLES}fcmpu 1, 1, 2\ncror 2, 4, 6\nmfcr 5\nstw 5, 16(1)\n"
    ));
    float(&format!(
        "{SINGLES}fadds 4, 1, 2\nfmuls 4, 4, 1\nfsubs 4, 4, 2\nstfs 4, 16(1)\nfcmpu 7, 4, 4\nbnu 7, 9f\nlis 5, 0x7fc0\nstw 5, 16(1)\n9:\n"
    ));
    float(&format!(
        "{SINGLES}li 5, 8\nlfsx 3, 1, 5\nli 5, 16\nstfsx 3, 1, 5\nstfiwx 2, 1, 5\nlwz 6, 16(1)\nxor 6, 6, 3\nstw 6, 16(1)\n"
    ));
    float(
        "addi 5, 1, 4\nlfsu 1, 4(5)\nstfsu 1, 8(5)\nsubf 5, 1, 5\nlwz 6, 16(1)\nadd 6, 6, 5\nstw 6, 16(1)\n",
    );
    float(
        "addi 5, 1, 0\nlfdu 1, 8(5)\nstfdu 1, 8(5)\nsubf 5, 1, 5\nlwz 6, 16(1)\nlwz 7, 20(1)\nxor 6, 6, 7\nadd 6, 6, 5\nstw 6, 16(1)\n",
    );
}

const EDGES: [u32; 38] = [
    0,
    1,
    2,
    7,
    31,
    32,
    33,
    255,
    256,
    0x7f,
    0x80,
    0x7fff,
    0x8000,
    0xffff,
    0x1_0000,
    0x1234_5678,
    0x7fff_ffff,
    0x8000_0000,
    0x8000_0001,
    0xffff_fffe,
    0xffff_ffff,
    0xdead_beef,
    // Floats: 1, -1, pi, the infinities, a NaN, and the values about the
    // range of a word as singles and as the high words of doubles.
    0x3f80_0000,
    0xbf80_0000,
    0x4049_0fdb,
    0x7f80_0000,
    0xff80_0000,
    0x7fc0_0000,
    0x4f00_0000,
    0xcf00_0000,
    0xcf00_0001,
    0x3fe0_0000,
    0x3ff0_0000,
    0xc1e0_0000,
    0xc1e0_0000 | 0x0000_0001,
    0x41df_ffff,
    0x41e0_0000,
    0x0020_0000,
];

#[test]
fn instructions_match_powerpc_linux() {
    if !compiler_available() {
        return;
    }
    let scratch =
        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join("target/powerpc-hardware");
    fs::create_dir_all(&scratch).unwrap();
    let cases = cases();
    let size = cases.len() * EDGES.len() * EDGES.len() * 4;
    let mut source = format!(
        ".text\n.globl _start\n_start:\nlis 14, cases@ha\naddi 14, 14, cases@l\nlis 15, results@ha\naddi 15, 15, results@l\nli 16, {}\n",
        cases.len()
    );
    writeln!(
        source,
        "each_case:\nlwz 17, 0(14)\nlis 18, edges@ha\naddi 18, 18, edges@l\nli 19, {count}\neach_left:\nlis 20, edges@ha\naddi 20, 20, edges@l\nli 21, {count}\neach_right:\nlwz 3, 0(18)\nlwz 4, 0(20)\nmtctr 17\nbctrl\nstw 3, 0(15)\naddi 15, 15, 4\naddi 20, 20, 4\naddi 21, 21, -1\ncmpwi 21, 0\nbne each_right\naddi 18, 18, 4\naddi 19, 19, -1\ncmpwi 19, 0\nbne each_left\naddi 14, 14, 4\naddi 16, 16, -1\ncmpwi 16, 0\nbne each_case\nlis 15, results@ha\naddi 15, 15, results@l\nlis 16, {size}@h\nori 16, 16, {size}@l\nwrite_more:\nli 0, 4\nli 3, 1\nmr 4, 15\nmr 5, 16\nsc\nbso done\ncmpwi 3, 0\nble done\nadd 15, 15, 3\nsubf 16, 3, 16\ncmpwi 16, 0\nbne write_more\ndone:\nli 0, 1\nli 3, 0\nsc",
        count = EDGES.len()
    )
    .unwrap();
    for (index, code) in cases.iter().enumerate() {
        writeln!(
            source,
            ".balign 4\n.type case_{index}, @function\ncase_{index}:\n{code}\nblr\n.size case_{index}, .-case_{index}"
        )
        .unwrap();
    }
    source.push_str(".section .rodata\n.balign 4\ncases:\n");
    for index in 0..cases.len() {
        writeln!(source, ".long case_{index}").unwrap();
    }
    source.push_str("edges:\n");
    for edge in EDGES {
        writeln!(source, ".long {edge:#x}").unwrap();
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
        ir.big_endian = true;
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
                let expected = u32::from_be_bytes(*results.next().unwrap());
                // The processor leaves the result of a division by zero,
                // and of the lowest number by minus one, undefined.
                if code.contains("divw")
                    && (right == 0 || (left == 0x8000_0000 && right == u32::MAX))
                {
                    undefined += 1;
                    continue;
                }
                let registers = [
                    (0, u64::from(left)),
                    (1, u64::from(right)),
                    (vlk_arch::arch::powerpc::SP, 0x7fff_0000),
                ];
                match eval::run(&ir, &super::setup(&registers)) {
                    eval::Outcome::Return { value, .. } if value as u32 == expected => {
                        compared += 1
                    }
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
        "{compared} PowerPC Linux results agree; {undefined} are divisions the processor leaves undefined"
    );
}
