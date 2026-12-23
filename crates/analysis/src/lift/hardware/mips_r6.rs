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
        .args(["--target=mipsisa32r6el-linux-gnu", "--print-supported-cpus"])
        .output();
    match probe {
        Ok(output) if output.status.success() => true,
        other => {
            vlk_base::skip_test(format!(
                "the MIPS release 6 hardware check: no MIPS compiler: {other:?}"
            ));
            false
        }
    }
}

/// The program the cases run in: MIPS32 or MIPS64, either byte order.
#[derive(Clone, Copy)]
struct Build {
    wide: bool,
    big: bool,
}

impl Build {
    fn target(self) -> &'static str {
        match (self.wide, self.big) {
            (false, false) => "--target=mipsisa32r6el-linux-gnu",
            (false, true) => "--target=mipsisa32r6-linux-gnu",
            (true, false) => "--target=mipsisa64r6el-linux-gnuabi64",
            (true, true) => "--target=mipsisa64r6-linux-gnuabi64",
        }
    }

    fn emulator(self) -> (&'static str, &'static str) {
        match (self.wide, self.big) {
            (false, false) => ("qemu-mipsel", "mips32r6-generic"),
            (false, true) => ("qemu-mips", "mips32r6-generic"),
            (true, false) => ("qemu-mips64el", "I6400"),
            (true, true) => ("qemu-mips64", "I6400"),
        }
    }

    fn name(self) -> String {
        format!(
            "mips{}r6{}",
            if self.wide { 64 } else { 32 },
            if self.big { "-big" } else { "" }
        )
    }
}

fn compile(assembly: &Path, executable: &Path, build: Build) {
    let output = Command::new("clang")
        .arg(build.target())
        .args(if build.wide {
            ["-march=mips64r6", "-mabi=64"]
        } else {
            ["-march=mips32r6", "-mabi=32"]
        })
        .args([
            "-mhard-float",
            "-fno-pic",
            "-mno-abicalls",
            "-fuse-ld=lld",
            "-nostdlib",
            "-static",
            "-Wl,-e,__start",
        ])
        .arg(assembly)
        .arg("-o")
        .arg(executable)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Runs the program under a user-mode emulator for a release 6 processor,
/// installed in a container; None when the container or the emulator
/// cannot be had.
fn run(directory: &Path, executable: &str, build: Build) -> Option<Vec<u8>> {
    let (emulator, cpu) = build.emulator();
    if let Ok(output) = Command::new(emulator)
        .args(["-cpu", cpu])
        .arg(directory.join(executable))
        .output()
    {
        assert!(
            output.status.success(),
            "{emulator}: {:?}: {}",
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
                "apk add -q --no-progress {emulator} >/dev/null 2>&1 && {emulator} -cpu {cpu} /check/{executable}"
            ),
        ])
        .output();
    match output {
        Ok(output) if output.status.success() => Some(output.stdout),
        other => {
            vlk_base::skip_test(format!(
                "the MIPS release 6 hardware check: no emulator: {other:?}"
            ));
            None
        }
    }
}

/// The comparison conditions, and the negated ones the assembler does not
/// name, as their codes.
const CONDITIONS: [&str; 16] = [
    "af", "un", "eq", "ueq", "lt", "ult", "le", "ule", "saf", "sun", "seq", "sueq", "slt", "sult",
    "sle", "sule",
];
const NEGATED: [u32; 6] = [17, 18, 19, 25, 26, 27];

/// The cases: the code of each takes a0 and a1 and leaves its result in
/// v0. Delay slots are written out; a compact branch has none.
fn cases(wide: bool) -> Vec<String> {
    let mut cases: Vec<String> = Vec::new();
    let mut case = |code: &str| cases.push(code.to_owned());
    let (add, frame) = if wide {
        ("daddu", "daddiu")
    } else {
        ("addu", "addiu")
    };
    let mut names = vec![
        "addu", "subu", "slt", "sltu", "seleqz", "selnez", "mul", "muh", "mulu", "muhu", "div",
        "mod", "divu", "modu",
    ];
    if wide {
        names.extend([
            "daddu", "dmul", "dmuh", "dmulu", "dmuhu", "ddiv", "dmod", "ddivu", "dmodu",
        ]);
    }
    for name in names {
        case(&format!("{name} $v0, $a0, $a1"));
    }
    let mut unary = vec!["clz", "clo", "bitswap", "wsbh", "seb", "seh"];
    if wide {
        unary.extend(["dclz", "dclo", "dbitswap", "dsbh", "dshd"]);
    }
    for name in unary {
        case(&format!("{name} $v0, $a0"));
    }
    for amount in 1..=4 {
        case(&format!("lsa $v0, $a0, $a1, {amount}"));
        if wide {
            case(&format!("dlsa $v0, $a0, $a1, {amount}"));
        }
    }
    for bytes in 0..4 {
        case(&format!("align $v0, $a0, $a1, {bytes}"));
    }
    if wide {
        for bytes in 0..8 {
            case(&format!("dalign $v0, $a0, $a1, {bytes}"));
        }
    }
    for immediate in ["0x1234", "0xffff", "0x8000"] {
        case(&format!("aui $v0, $a0, {immediate}"));
        if wide {
            case(&format!("daui $v0, $a0, {immediate}"));
            case(&format!("move $v0, $a0\ndahi $v0, $v0, {immediate}"));
            case(&format!("move $v0, $a0\ndati $v0, $v0, {immediate}"));
        }
    }
    case("lui $v0, 0x1234\nori $v0, $v0, 0x5678");
    // The address the instruction runs at, and its upper half.
    case("addiupc $v0, 16");
    case("addiupc $v0, -4");
    case("auipc $v0, 0x10");
    case("aluipc $v0, 0x10");
    // A compact branch runs the instruction after it only when not taken.
    for branch in [
        "beqc $a0, $a1",
        "bnec $a0, $a1",
        "bltc $a0, $a1",
        "bgec $a0, $a1",
        "bltuc $a0, $a1",
        "bgeuc $a0, $a1",
        "bovc $a0, $a1",
        "bnvc $a0, $a1",
        "bovc $a0, $zero",
        "bnvc $a1, $zero",
        "beqzc $a0",
        "bnezc $a0",
        "blezc $a0",
        "bgezc $a0",
        "bgtzc $a0",
        "bltzc $a0",
    ] {
        case(&format!(
            "{branch}, 1f\n{frame} $v0, $a1, 3\njrc $ra\n1:\n{frame} $v0, $a0, 0x100\njrc $ra"
        ));
    }
    case(&format!(
        "bc 1f\n{frame} $a0, $a0, 3\nli $a0, 9\n1:\n{add} $v0, $a0, $a1"
    ));
    case("li $v0, 7\njrc $ra");
    for (load, store) in [
        ("lb", "sb"),
        ("lbu", "sb"),
        ("lh", "sh"),
        ("lhu", "sh"),
        ("lw", "sw"),
    ] {
        case(&format!(
            "{frame} $sp, $sp, -16\nsw $a1, 4($sp)\n{store} $a0, 4($sp)\n{load} $v0, 4($sp)\n{frame} $sp, $sp, 16"
        ));
    }
    float_cases(&mut case, wide);
    cases
}

/// A single takes its bits from a0 and a1. On MIPS32 a double takes a0 as
/// the high word of the first and the low word of the second; on MIPS64 the
/// whole of each. A NaN result is given as one fixed value: the IR does not
/// model which NaN an operation gives.
fn float_cases(case: &mut impl FnMut(&str), wide: bool) {
    const SINGLES: &str = "mtc1 $a0, $f0\nmtc1 $a1, $f2\n";
    const SINGLE_RESULT: &str =
        "cmp.un.s $f6, $f4, $f4\nmfc1 $v0, $f4\nbc1eqz $f6, 9f\nnop\nlui $v0, 0x7fc0\n9:";
    let (doubles, double_result, double_value) = if wide {
        (
            "dmtc1 $a0, $f0\ndmtc1 $a1, $f2\n",
            "cmp.un.d $f6, $f4, $f4\ndmfc1 $v0, $f4\nbc1eqz $f6, 9f\nnop\nlui $v0, 0x7ff8\ndsll32 $v0, $v0, 0\n9:",
            "dmfc1 $v0, $f4",
        )
    } else {
        (
            "mtc1 $a1, $f0\nmthc1 $a0, $f0\nmtc1 $a0, $f2\nmthc1 $a1, $f2\n",
            "cmp.un.d $f6, $f4, $f4\nmfc1 $v0, $f4\nmfhc1 $t0, $f4\nbc1eqz $f6, 9f\nxor $v0, $v0, $t0\nlui $v0, 0x7ff8\n9:",
            "mfc1 $v0, $f4\nmfhc1 $t0, $f4\nxor $v0, $v0, $t0",
        )
    };
    let moved = if wide { "dmfc1" } else { "mfc1" };
    for name in ["add", "sub", "mul", "div"] {
        case(&format!("{SINGLES}{name}.s $f4, $f0, $f2\n{SINGLE_RESULT}"));
        case(&format!("{doubles}{name}.d $f4, $f0, $f2\n{double_result}"));
    }
    for name in ["sqrt", "abs", "neg", "mov", "rint", "recip", "rsqrt"] {
        case(&format!("{SINGLES}{name}.s $f4, $f0\n{SINGLE_RESULT}"));
        case(&format!("{doubles}{name}.d $f4, $f0\n{double_result}"));
    }
    for name in ["min", "max", "mina", "maxa"] {
        case(&format!("{SINGLES}{name}.s $f4, $f0, $f2\n{SINGLE_RESULT}"));
        case(&format!("{doubles}{name}.d $f4, $f0, $f2\n{double_result}"));
    }
    // The addend is the destination's own value.
    for name in ["maddf", "msubf"] {
        case(&format!(
            "{SINGLES}mov.s $f4, $f2\n{name}.s $f4, $f0, $f2\n{SINGLE_RESULT}"
        ));
        case(&format!(
            "{doubles}mov.d $f4, $f0\n{name}.d $f4, $f0, $f2\n{double_result}"
        ));
    }
    case(&format!("{SINGLES}class.s $f4, $f0\nmfc1 $v0, $f4"));
    case(&format!("{doubles}class.d $f4, $f2\n{moved} $v0, $f4"));
    for condition in CONDITIONS {
        case(&format!(
            "{SINGLES}cmp.{condition}.s $f4, $f0, $f2\nmfc1 $v0, $f4"
        ));
        case(&format!(
            "{doubles}cmp.{condition}.d $f4, $f0, $f2\n{double_value}"
        ));
    }
    // ft $f2, fs $f0, fd $f4.
    for condition in NEGATED {
        let single = 0x4680_0000 | 2 << 16 | 4 << 6 | condition;
        let double = single | 1 << 21;
        case(&format!("{SINGLES}.word {single:#x}\nmfc1 $v0, $f4"));
        case(&format!("{doubles}.word {double:#x}\n{double_value}"));
    }
    // The selections test bit 0 of the destination, or of ft.
    case(&format!(
        "{SINGLES}mtc1 $a0, $f4\nsel.s $f4, $f0, $f2\nmfc1 $v0, $f4"
    ));
    case(&format!(
        "{doubles}mov.d $f4, $f2\nsel.d $f4, $f0, $f2\n{double_value}"
    ));
    for name in ["seleqz", "selnez"] {
        case(&format!("{SINGLES}{name}.s $f4, $f0, $f2\nmfc1 $v0, $f4"));
        case(&format!("{doubles}{name}.d $f4, $f0, $f2\n{double_value}"));
    }
    // The branches on bit 0; the delay slot of the second compares again
    // after the branch has read the register.
    case(&format!(
        "{SINGLES}cmp.lt.s $f4, $f0, $f2\nli $v0, 5\nbc1nez $f4, 1f\nnop\nli $v0, 9\n1:"
    ));
    case(&format!(
        "{SINGLES}cmp.lt.s $f4, $f0, $f2\nli $v0, 5\nbc1eqz $f4, 1f\ncmp.lt.s $f4, $f2, $f0\nli $v0, 9\n1:\nmfc1 $t0, $f4\naddu $v0, $v0, $t0"
    ));
    case(&format!("{SINGLES}cvt.d.s $f4, $f0\n{double_result}"));
    case(&format!("{doubles}cvt.s.d $f4, $f0\n{SINGLE_RESULT}"));
    case(&format!("{SINGLES}cvt.s.w $f4, $f0\n{SINGLE_RESULT}"));
    case(&format!("{SINGLES}cvt.d.w $f4, $f2\n{double_result}"));
    case(&format!("{doubles}cvt.s.l $f4, $f0\n{SINGLE_RESULT}"));
    case(&format!("{doubles}cvt.d.l $f4, $f2\n{double_result}"));
    for name in ["round", "trunc", "ceil", "floor", "cvt"] {
        case(&format!("{SINGLES}{name}.w.s $f4, $f0\nmfc1 $v0, $f4"));
        case(&format!("{doubles}{name}.w.d $f4, $f0\nmfc1 $v0, $f4"));
        case(&format!("{doubles}{name}.l.d $f4, $f2\n{double_value}"));
    }
    if !wide {
        // Each register holds a double by itself, the odd ones too, and a
        // single written to one leaves the next alone.
        case(
            "mtc1 $a0, $f1\nmthc1 $a1, $f1\nmov.d $f3, $f1\nmtc1 $zero, $f2\nmtc1 $zero, $f4\nmfc1 $v0, $f3\nmfhc1 $t0, $f3\nxor $v0, $v0, $t0\nmfc1 $t0, $f1\nsll $t0, $t0, 1\nxor $v0, $v0, $t0",
        );
        case(
            "addiu $sp, $sp, -16\nsw $a0, 0($sp)\nsw $a1, 4($sp)\nldc1 $f1, 0($sp)\nsdc1 $f1, 8($sp)\nlwc1 $f3, 4($sp)\nlw $v0, 12($sp)\nlw $t0, 8($sp)\nsll $t0, $t0, 1\nxor $v0, $v0, $t0\nmfc1 $t0, $f3\nsll $t0, $t0, 2\nxor $v0, $v0, $t0\naddiu $sp, $sp, 16",
        );
    }
}

/// The instructions whose result the architecture leaves undefined on
/// MIPS64 when a register they read holds no word sign-extended.
const WORD_OPERANDS: [&str; 10] = [
    "mul", "muh", "mulu", "muhu", "div", "mod", "divu", "modu", "clz", "clo",
];

/// Singles and doubles the edges of release 2 leave out: signaling and
/// negative quiet NaNs, as the 2008 NaN mode reads them.
const NANS32: [u32; 4] = [0x7fa0_0000, 0xffc0_0000, 0x7ff4_0000, 0xfff8_0000];
const NANS64: [u64; 3] = [0x7fa0_0000, 0x7ff4_0000_0000_0000, 0xfff8_0000_0000_0000];

#[test]
fn instructions_match_mips32r6_linux() {
    if !compiler_available() {
        return;
    }
    matches_linux(Build {
        wide: false,
        big: false,
    });
}

#[test]
fn instructions_match_big_endian_mips32r6_linux() {
    if !compiler_available() {
        return;
    }
    matches_linux(Build {
        wide: false,
        big: true,
    });
}

#[test]
fn instructions_match_mips64r6_linux() {
    if !compiler_available() {
        return;
    }
    matches_linux(Build {
        wide: true,
        big: false,
    });
}

#[test]
fn instructions_match_big_endian_mips64r6_linux() {
    if !compiler_available() {
        return;
    }
    matches_linux(Build {
        wide: true,
        big: true,
    });
}

/// The driver calls each case with each pair of edges and writes the
/// results to standard output.
fn driver(build: Build, cases: usize, edges: usize, size: usize) -> String {
    let mut source =
        String::from(".set noreorder\n.set noat\n.text\n.globl __start\n.ent __start\n__start:\n");
    if build.wide {
        writeln!(
            source,
            "dla $s0, cases\ndla $s1, results\nli $s2, {cases}\neach_case:\nld $s3, 0($s0)\ndla $s4, edges\nli $s5, {edges}\neach_left:\ndla $s6, edges\nli $s7, {edges}\neach_right:\nld $a0, 0($s4)\nld $a1, 0($s6)\njalr $s3\nnop\nsd $v0, 0($s1)\ndaddiu $s1, $s1, 8\ndaddiu $s6, $s6, 8\naddiu $s7, $s7, -1\nbnez $s7, each_right\nnop\ndaddiu $s4, $s4, 8\naddiu $s5, $s5, -1\nbnez $s5, each_left\nnop\ndaddiu $s0, $s0, 8\naddiu $s2, $s2, -1\nbnez $s2, each_case\nnop\ndla $s1, results\nli $s2, {size}\nwrite_more:\nli $v0, 5001\nli $a0, 1\nmove $a1, $s1\nmove $a2, $s2\nsyscall\nbnez $a3, done\nnop\nblez $v0, done\nnop\ndaddu $s1, $s1, $v0\ndsubu $s2, $s2, $v0\nbnez $s2, write_more\nnop\ndone:\nli $v0, 5058\nli $a0, 0\nsyscall\n.end __start"
        )
        .unwrap();
    } else {
        writeln!(
            source,
            "lui $s0, %hi(cases)\naddiu $s0, $s0, %lo(cases)\nlui $s1, %hi(results)\naddiu $s1, $s1, %lo(results)\nli $s2, {cases}\neach_case:\nlw $s3, 0($s0)\nlui $s4, %hi(edges)\naddiu $s4, $s4, %lo(edges)\nli $s5, {edges}\neach_left:\nlui $s6, %hi(edges)\naddiu $s6, $s6, %lo(edges)\nli $s7, {edges}\neach_right:\nlw $a0, 0($s4)\nlw $a1, 0($s6)\njalr $s3\nnop\nsw $v0, 0($s1)\naddiu $s1, $s1, 4\naddiu $s6, $s6, 4\naddiu $s7, $s7, -1\nbnez $s7, each_right\nnop\naddiu $s4, $s4, 4\naddiu $s5, $s5, -1\nbnez $s5, each_left\nnop\naddiu $s0, $s0, 4\naddiu $s2, $s2, -1\nbnez $s2, each_case\nnop\nlui $s1, %hi(results)\naddiu $s1, $s1, %lo(results)\nli $s2, {size}\nwrite_more:\nli $v0, 4004\nli $a0, 1\nmove $a1, $s1\nmove $a2, $s2\nsyscall\nbnez $a3, done\nnop\nblez $v0, done\nnop\naddu $s1, $s1, $v0\nsubu $s2, $s2, $v0\nbnez $s2, write_more\nnop\ndone:\nli $v0, 4001\nli $a0, 0\nsyscall\n.end __start"
        )
        .unwrap();
    }
    source
}

fn matches_linux(build: Build) {
    let wide = build.wide;
    let scratch = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .join(format!("target/{}-hardware", build.name()));
    fs::create_dir_all(&scratch).unwrap();
    let cases = cases(wide);
    let edges: Vec<u64> = if wide {
        super::mips64::EDGES
            .iter()
            .chain(&NANS64)
            .copied()
            .collect()
    } else {
        super::mips32::EDGES
            .iter()
            .chain(&NANS32)
            .map(|edge| u64::from(*edge))
            .collect()
    };
    let bytes = if wide { 8 } else { 4 };
    let size = cases.len() * edges.len() * edges.len() * bytes;
    let mut source = driver(build, cases.len(), edges.len(), size);
    for (index, code) in cases.iter().enumerate() {
        // A case that leaves by itself ends with its own return.
        let tail = if code.ends_with("jrc $ra") {
            ""
        } else {
            "jr $ra\nnop\n"
        };
        writeln!(
            source,
            ".balign 4\n.type case_{index}, %function\ncase_{index}:\n{code}\n{tail}.size case_{index}, .-case_{index}"
        )
        .unwrap();
    }
    let word = if wide { ".dword" } else { ".word" };
    writeln!(source, ".section .rodata\n.balign {bytes}\ncases:").unwrap();
    for index in 0..cases.len() {
        writeln!(source, "{word} case_{index}").unwrap();
    }
    source.push_str("edges:\n");
    for edge in &edges {
        writeln!(source, "{word} {edge:#x}").unwrap();
    }
    writeln!(source, ".bss\n.balign {bytes}\nresults: .space {size}").unwrap();
    let assembly = scratch.join("cases.s");
    let executable = scratch.join("cases.elf");
    fs::write(&assembly, source).unwrap();
    compile(&assembly, &executable, build);
    let Some(output) = run(&scratch, "cases.elf", build) else {
        return;
    };
    assert_eq!(output.len(), size);
    let program = vlk_program::program::Program::new(crate::lift::load(&executable).unwrap());
    assert!(program.image().mips_r6);
    let mut results = output.chunks_exact(bytes).map(|chunk| {
        let mut value = [0; 8];
        if build.big {
            value[8 - bytes..].copy_from_slice(chunk);
            u64::from_be_bytes(value)
        } else {
            value[..bytes].copy_from_slice(chunk);
            u64::from_le_bytes(value)
        }
    });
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
        ir.big_endian = build.big;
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
        let first = code.split([' ', '\n']).next().unwrap_or_default();
        let mut reported = false;
        for &left in &edges {
            for &right in &edges {
                let expected = results.next().unwrap();
                // The processor leaves the quotient of the lowest number by
                // minus one undefined, and its remainder.
                let lowest = if first.starts_with('d') {
                    left == 1 << 63
                } else {
                    left as u32 == 0x8000_0000
                };
                if matches!(first, "div" | "mod" | "ddiv" | "dmod")
                    && lowest
                    && (right == u64::MAX || (!first.starts_with('d') && right as u32 == u32::MAX))
                {
                    undefined += 1;
                    continue;
                }
                let sign_extended = |value: u64| value as i32 as i64 as u64 == value;
                if wide
                    && WORD_OPERANDS.contains(&first)
                    && !(sign_extended(left) && sign_extended(right))
                {
                    undefined += 1;
                    continue;
                }
                let registers = [
                    (2, left),
                    (3, right),
                    (vlk_arch::arch::mips32::SP, 0x7fff_0000),
                ];
                let ones = if wide { u64::MAX } else { 0xffff_ffff };
                match eval::run(&ir, &super::setup(&registers)) {
                    eval::Outcome::Return { value, .. } if value & ones == expected => {
                        compared += 1;
                    }
                    eval::Outcome::Unknown("division by zero") => undefined += 1,
                    outcome => {
                        if !reported {
                            reported = true;
                            differences.push(format!(
                                "{code}\n  ({left:#x}, {right:#x}): processor {expected:#x}, IR {outcome:x?}\n{}",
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
        "{compared} {} Linux results agree; {undefined} are divisions or operands the processor or the IR leaves undefined",
        build.name()
    );
}
