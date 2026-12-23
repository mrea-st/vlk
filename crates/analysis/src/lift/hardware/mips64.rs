use super::pairs::{Defined, Family, Target, check};

/// The cases: the code of each takes a0 and a1 and leaves its result in
/// v0. Delay slots are written out.
fn cases() -> Vec<String> {
    let mut cases: Vec<String> = Vec::new();
    let mut case = |code: &str| cases.push(code.to_owned());
    for name in [
        "addu", "subu", "and", "or", "xor", "nor", "slt", "sltu", "sllv", "srlv", "srav", "rotrv",
        "mul", "daddu", "dsubu", "dsllv", "dsrlv", "dsrav", "drotrv",
    ] {
        case(&format!("{name} $v0, $a0, $a1"));
    }
    for (name, immediate) in [
        ("addiu", "-5"),
        ("addiu", "32767"),
        ("daddiu", "-5"),
        ("daddiu", "32767"),
        ("slti", "-1"),
        ("slti", "100"),
        ("sltiu", "1"),
        ("sltiu", "-1"),
        ("andi", "0xff0f"),
        ("ori", "0x8001"),
        ("xori", "0xffff"),
    ] {
        case(&format!("{name} $v0, $a0, {immediate}"));
    }
    for name in ["sll", "srl", "sra", "rotr"] {
        for amount in [0, 1, 13, 31] {
            case(&format!("{name} $v0, $a0, {amount}"));
        }
    }
    for name in ["dsll", "dsrl", "dsra", "drotr"] {
        for amount in [0, 1, 13, 31] {
            case(&format!("{name} $v0, $a0, {amount}"));
            case(&format!("{name}32 $v0, $a0, {amount}"));
        }
    }
    case("lui $v0, 0x1234");
    case("lui $v0, 0xffff\ndaddu $v0, $v0, $a0");
    for name in ["mult", "multu", "dmult", "dmultu"] {
        case(&format!("{name} $a0, $a1\nmflo $v0"));
        case(&format!("{name} $a0, $a1\nmfhi $v0"));
    }
    for name in ["madd", "maddu", "msub", "msubu"] {
        case(&format!("mthi $a1\nmtlo $a0\n{name} $a0, $a1\nmflo $v0"));
        case(&format!("mthi $a1\nmtlo $a0\n{name} $a0, $a1\nmfhi $v0"));
    }
    for name in ["div", "divu", "ddiv", "ddivu"] {
        case(&format!("{name} $zero, $a0, $a1\nmflo $v0"));
        case(&format!("{name} $zero, $a0, $a1\nmfhi $v0"));
    }
    case("move $v0, $a0\nmovz $v0, $a1, $a0");
    case("move $v0, $a0\nmovn $v0, $a1, $a0");
    for name in [
        "clz", "clo", "dclz", "dclo", "seb", "seh", "wsbh", "dsbh", "dshd",
    ] {
        case(&format!("{name} $v0, $a0"));
    }
    for (position, size) in [(0, 1), (4, 4), (7, 25), (31, 1), (0, 32)] {
        case(&format!("ext $v0, $a0, {position}, {size}"));
        case(&format!("move $v0, $a1\nins $v0, $a0, {position}, {size}"));
    }
    for (position, size) in [
        (0, 1),
        (4, 4),
        (7, 25),
        (31, 1),
        (0, 32),
        (3, 40),
        (32, 1),
        (40, 24),
        (0, 64),
    ] {
        case(&format!("dext $v0, $a0, {position}, {size}"));
        case(&format!("move $v0, $a1\ndins $v0, $a0, {position}, {size}"));
    }
    for (load, store) in [
        ("lb", "sb"),
        ("lbu", "sb"),
        ("lh", "sh"),
        ("lhu", "sh"),
        ("lw", "sw"),
        ("lwu", "sw"),
        ("ld", "sd"),
    ] {
        case(&format!(
            "daddiu $sp, $sp, -16\nsd $a1, 0($sp)\n{store} $a0, 0($sp)\n{load} $v0, 0($sp)\ndaddiu $sp, $sp, 16"
        ));
    }
    // Each half of an unaligned access alone, at every place in a word and
    // a doubleword, and both halves together.
    for offset in 0..4 {
        for half in ["lwl", "lwr"] {
            case(&format!(
                "daddiu $sp, $sp, -16\nsd $a0, 0($sp)\nmove $v0, $a1\n{half} $v0, {offset}($sp)\ndaddiu $sp, $sp, 16"
            ));
        }
        for half in ["swl", "swr"] {
            case(&format!(
                "daddiu $sp, $sp, -16\nsd $a0, 0($sp)\n{half} $a1, {offset}($sp)\nld $v0, 0($sp)\ndaddiu $sp, $sp, 16"
            ));
        }
    }
    for offset in 0..8 {
        for half in ["ldl", "ldr"] {
            case(&format!(
                "daddiu $sp, $sp, -16\nsd $a0, 0($sp)\nmove $v0, $a1\n{half} $v0, {offset}($sp)\ndaddiu $sp, $sp, 16"
            ));
        }
        for half in ["sdl", "sdr"] {
            case(&format!(
                "daddiu $sp, $sp, -16\nsd $a0, 0($sp)\n{half} $a1, {offset}($sp)\nld $v0, 0($sp)\ndaddiu $sp, $sp, 16"
            ));
        }
    }
    case(
        "daddiu $sp, $sp, -32\nsd $a0, 0($sp)\nsd $a1, 8($sp)\nldl $v0, 10($sp)\nldr $v0, 3($sp)\ndaddiu $sp, $sp, 32",
    );
    case(
        "daddiu $sp, $sp, -32\nsd $a1, 0($sp)\nsd $a1, 8($sp)\nsdl $a0, 10($sp)\nsdr $a0, 3($sp)\nld $v0, 0($sp)\nld $t0, 8($sp)\nxor $v0, $v0, $t0\ndaddiu $sp, $sp, 32",
    );
    for branch in ["beq $a0, $a1", "bne $a0, $a1"] {
        case(&format!(
            "{branch}, 1f\ndaddiu $a0, $a0, 1\nli $v0, 0\njr $ra\ndaddu $v0, $v0, $a0\n1:\nli $v0, 0x1000\njr $ra\ndaddu $v0, $v0, $a0"
        ));
    }
    for branch in ["blez", "bgtz", "bltz", "bgez"] {
        case(&format!(
            "{branch} $a0, 1f\nxori $a0, $a0, 0xffff\nli $v0, 0\njr $ra\ndaddu $v0, $v0, $a0\n1:\nli $v0, 0x1000\njr $ra\ndaddu $v0, $v0, $a0"
        ));
    }
    for branch in [
        "beql $a0, $a1",
        "bnel $a0, $a1",
        "blezl $a0",
        "bgtzl $a0",
        "bltzl $a0",
        "bgezl $a0",
    ] {
        case(&format!(
            "{branch}, 1f\ndaddiu $a0, $a0, 5\njr $ra\ndaddu $v0, $a0, $a1\n1:\ndaddiu $v0, $a0, 100"
        ));
    }
    float_cases(&mut case);
    case("b 1f\ndaddiu $a0, $a0, 3\nli $a0, 9\n1:\ndaddu $v0, $a0, $a1");
    case("li $v0, 7\njr $ra\ndaddu $v0, $v0, $a0");
    cases
}

/// A single takes its bits from the low halves of a0 and a1, a double the
/// whole of each. A NaN result is given as one fixed value: the IR does
/// not model which NaN an operation gives.
fn float_cases(case: &mut impl FnMut(&str)) {
    const SINGLES: &str = "mtc1 $a0, $f0\nmtc1 $a1, $f2\n";
    const DOUBLES: &str = "dmtc1 $a0, $f0\ndmtc1 $a1, $f2\n";
    const SINGLE_RESULT: &str = "c.un.s $f4, $f4\nmfc1 $v0, $f4\nbc1f 9f\nnop\nlui $v0, 0x7fc0\n9:";
    const DOUBLE_RESULT: &str =
        "c.un.d $f4, $f4\ndmfc1 $v0, $f4\nbc1f 9f\nnop\nlui $v0, 0x7ff8\ndsll32 $v0, $v0, 0\n9:";
    for name in ["add", "sub", "mul", "div"] {
        case(&format!("{SINGLES}{name}.s $f4, $f0, $f2\n{SINGLE_RESULT}"));
        case(&format!("{DOUBLES}{name}.d $f4, $f0, $f2\n{DOUBLE_RESULT}"));
    }
    for name in ["sqrt", "abs", "neg", "mov", "recip", "rsqrt"] {
        case(&format!("{SINGLES}{name}.s $f4, $f0\n{SINGLE_RESULT}"));
        case(&format!("{DOUBLES}{name}.d $f4, $f0\n{DOUBLE_RESULT}"));
    }
    for name in ["madd", "msub", "nmadd", "nmsub"] {
        case(&format!(
            "{SINGLES}{name}.s $f4, $f0, $f2, $f0\n{SINGLE_RESULT}"
        ));
        case(&format!(
            "{DOUBLES}{name}.d $f4, $f2, $f0, $f2\n{DOUBLE_RESULT}"
        ));
    }
    case(&format!("{SINGLES}cvt.d.s $f4, $f0\n{DOUBLE_RESULT}"));
    case(&format!("{DOUBLES}cvt.s.d $f4, $f0\n{SINGLE_RESULT}"));
    case(&format!("{SINGLES}cvt.s.w $f4, $f0\n{SINGLE_RESULT}"));
    case(&format!("{SINGLES}cvt.d.w $f4, $f2\n{DOUBLE_RESULT}"));
    case(&format!("{DOUBLES}cvt.s.l $f4, $f0\n{SINGLE_RESULT}"));
    case(&format!("{DOUBLES}cvt.d.l $f4, $f2\n{DOUBLE_RESULT}"));
    for name in ["round", "trunc", "ceil", "floor", "cvt"] {
        case(&format!("{SINGLES}{name}.w.s $f4, $f0\nmfc1 $v0, $f4"));
        case(&format!("{DOUBLES}{name}.w.d $f4, $f0\nmfc1 $v0, $f4"));
        case(&format!("{SINGLES}{name}.l.s $f4, $f0\ndmfc1 $v0, $f4"));
        case(&format!("{DOUBLES}{name}.l.d $f4, $f2\ndmfc1 $v0, $f4"));
    }
    for condition in [
        "f", "un", "eq", "ueq", "olt", "ult", "ole", "ule", "sf", "ngle", "seq", "ngl", "lt",
        "nge", "le", "ngt",
    ] {
        case(&format!(
            "{SINGLES}c.{condition}.s $f0, $f2\nli $v0, 5\nmovt $v0, $a0, $fcc0"
        ));
        case(&format!(
            "{DOUBLES}c.{condition}.d $f0, $f2\nli $v0, 5\nmovf $v0, $a1, $fcc0"
        ));
    }
    case(&format!(
        "{SINGLES}c.lt.s $fcc3, $f0, $f2\nli $v0, 5\nbc1t $fcc3, 1f\nnop\nli $v0, 9\n1:"
    ));
    for name in ["movz", "movn"] {
        case(&format!("{SINGLES}{name}.s $f0, $f2, $a0\nmfc1 $v0, $f0"));
        case(&format!("{DOUBLES}{name}.d $f0, $f2, $a1\ndmfc1 $v0, $f0"));
    }
    // The halves of one register: a single written leaves the high half,
    // which mfhc1 and mthc1 reach.
    case("dmtc1 $a0, $f0\nmtc1 $a1, $f0\ndmfc1 $v0, $f0");
    case("dmtc1 $a0, $f0\nmfhc1 $v0, $f0");
    case("dmtc1 $a0, $f0\nmthc1 $a1, $f0\ndmfc1 $v0, $f0");
    case(
        "daddiu $sp, $sp, -16\nsd $a0, 0($sp)\nlwc1 $f0, 4($sp)\nldc1 $f2, 0($sp)\nswc1 $f0, 0($sp)\nmfc1 $v0, $f0\ndmfc1 $t0, $f2\nxor $v0, $v0, $t0\nld $t0, 0($sp)\ndaddu $v0, $v0, $t0\ndaddiu $sp, $sp, 16",
    );
    case(
        "daddiu $sp, $sp, -32\nsd $a0, 8($sp)\nli $t1, 8\nlwxc1 $f0, $t1($sp)\nldxc1 $f2, $t1($sp)\nli $t1, 16\nsdxc1 $f2, $t1($sp)\nswxc1 $f0, $t1($sp)\nld $v0, 16($sp)\nmfc1 $t0, $f0\nxor $v0, $v0, $t0\ndaddiu $sp, $sp, 32",
    );
}

/// The instructions whose result the architecture leaves undefined when a
/// register they read holds no word sign-extended.
const WORD_OPERANDS: [&str; 8] = [
    "sra", "srav", "madd", "maddu", "msub", "msubu", "mthi", "mtlo",
];

pub(super) const EDGES: [u64; 40] = [
    0,
    1,
    2,
    7,
    31,
    63,
    64,
    255,
    0x7fff,
    0x8000,
    0xffff,
    0x1234_5678,
    0x7fff_ffff,
    0xffff_ffff_8000_0000,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_dead_beef,
    // Values that are not words sign-extended.
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0x8000_0000_0000_0001,
    0x0123_4567_89ab_cdef,
    0xfedc_ba98_7654_3210,
    // Singles in the low half: 1, -1, pi, an infinity, a NaN and the
    // edges of the range of a word.
    0x3f80_0000,
    0xffff_ffff_bf80_0000,
    0x4049_0fdb,
    0x7f80_0000,
    0x7fc0_0000,
    0x4f00_0000,
    0xffff_ffff_cf00_0000,
    // Doubles: 1, -1, an infinity, a NaN, and the edges of the ranges of
    // a word and a doubleword.
    0x3ff0_0000_0000_0000,
    0xbff0_0000_0000_0000,
    0x7ff0_0000_0000_0000,
    0x7ff8_0000_0000_0000,
    0x41e0_0000_0000_0000,
    0xc1e0_0000_0000_0001,
    0x43e0_0000_0000_0000,
    0xc3e0_0000_0000_0000,
    0x0000_0000_0000_0001,
];

const LITTLE: Target = Target {
    name: "mips64",
    family: Family::Mips,
    triple: "--target=mips64el-linux-gnuabi64",
    flags: &[
        "-march=mips64r2",
        "-mabi=64",
        "-mhard-float",
        "-fno-pic",
        "-mno-abicalls",
    ],
    emulator: "qemu-mips64el",
    processor: None,
    word: 8,
    big_endian: false,
};

fn matches(target: &Target) {
    let cases = cases();
    check(target, &cases, &EDGES, |index, left, right| {
        let code = &cases[index];
        // The processor leaves the result of dividing the lowest number by minus one
        // undefined.
        let overflows = if code.starts_with("ddiv $") {
            left == 1 << 63 && right == u64::MAX
        } else {
            code.starts_with("div $") && left as u32 == 0x8000_0000 && right as u32 == u32::MAX
        };
        // A word operation's operands must be words sign-extended: the processor leaves
        // the result undefined for others.
        let word = |value: u64| value as i32 as i64 as u64 == value;
        let of_words = code.lines().any(|line| {
            line.split(' ')
                .next()
                .is_some_and(|name| WORD_OPERANDS.contains(&name))
        });
        (!overflows && (!of_words || word(left) && word(right))).then_some(Defined::Bits(u64::MAX))
    });
}

#[test]
fn instructions_match_mips64_linux() {
    matches(&LITTLE);
}

#[test]
fn instructions_match_big_endian_mips64_linux() {
    matches(&Target {
        name: "mips64-big",
        triple: "--target=mips64-linux-gnuabi64",
        emulator: "qemu-mips64",
        big_endian: true,
        ..LITTLE
    });
}
