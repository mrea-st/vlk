use super::pairs::{Defined, Family, Target, check};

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

const NARROW: Target = Target {
    name: "mips32r6",
    family: Family::Mips,
    triple: "--target=mipsisa32r6el-linux-gnu",
    flags: &[
        "-march=mips32r6",
        "-mabi=32",
        "-mhard-float",
        "-fno-pic",
        "-mno-abicalls",
    ],
    emulator: "qemu-mipsel",
    processor: Some("mips32r6-generic"),
    word: 4,
    big_endian: false,
};

const WIDE: Target = Target {
    name: "mips64r6",
    triple: "--target=mipsisa64r6el-linux-gnuabi64",
    flags: &[
        "-march=mips64r6",
        "-mabi=64",
        "-mhard-float",
        "-fno-pic",
        "-mno-abicalls",
    ],
    emulator: "qemu-mips64el",
    processor: Some("I6400"),
    word: 8,
    ..NARROW
};

fn matches(target: &Target) {
    let wide = target.word == 8;
    let cases = cases(wide);
    let edges: Vec<u64> = if wide {
        [super::mips64::EDGES.as_slice(), &NANS64].concat()
    } else {
        [super::mips32::EDGES.as_slice(), &NANS32]
            .concat()
            .into_iter()
            .map(u64::from)
            .collect()
    };
    check(target, &cases, &edges, |index, left, right| {
        let name = cases[index].split([' ', '\n']).next().unwrap_or_default();
        // The processor leaves the quotient of the lowest number by minus one undefined,
        // and its remainder.
        let overflows = match name {
            "div" | "mod" => left as u32 == 0x8000_0000 && right as u32 == u32::MAX,
            "ddiv" | "dmod" => left == 1 << 63 && right == u64::MAX,
            _ => false,
        };
        let word = |value: u64| value as i32 as i64 as u64 == value;
        let extended = !wide || !WORD_OPERANDS.contains(&name) || word(left) && word(right);
        let ones = if wide { u64::MAX } else { u64::from(u32::MAX) };
        (!overflows && extended).then_some(Defined::Bits(ones))
    });
}

#[test]
fn instructions_match_mips32r6_linux() {
    matches(&NARROW);
}

#[test]
fn instructions_match_big_endian_mips32r6_linux() {
    matches(&Target {
        name: "mips32r6-big",
        triple: "--target=mipsisa32r6-linux-gnu",
        emulator: "qemu-mips",
        big_endian: true,
        ..NARROW
    });
}

#[test]
fn instructions_match_mips64r6_linux() {
    matches(&WIDE);
}

#[test]
fn instructions_match_big_endian_mips64r6_linux() {
    matches(&Target {
        name: "mips64r6-big",
        triple: "--target=mipsisa64r6-linux-gnuabi64",
        emulator: "qemu-mips64",
        big_endian: true,
        ..WIDE
    });
}
