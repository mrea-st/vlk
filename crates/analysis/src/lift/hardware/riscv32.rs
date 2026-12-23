use super::pairs::{Defined, Family, Target, check};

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
    let target = Target {
        name: "riscv32",
        family: Family::RiscV,
        triple: "--target=riscv32-linux-gnu",
        flags: &["-march=rv32gc_zba_zbb_zbs", "-mabi=ilp32d"],
        emulator: "qemu-riscv32",
        processor: None,
        word: 4,
        big_endian: false,
    };
    // Registers hold their value zero-extended.
    check(&target, &cases(), &EDGES.map(u64::from), |_, _, _| {
        Some(Defined::Bits(u64::MAX))
    });
}
