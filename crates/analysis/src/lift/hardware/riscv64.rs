use super::pairs::{Defined, Family, Target, check};

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Integer,
    /// A double: any two NaNs are alike.
    Double,
    /// A single in the low half: any two NaNs are alike.
    Single,
}

const DOUBLE: &str = "fmv.d.x fa0, a0\nfmv.d.x fa1, a1\n";
const SINGLE: &str = "fmv.w.x fa0, a0\nfmv.w.x fa1, a1\n";

/// The cases: the code of each takes a0 and a1 and leaves its result in a0.
fn cases() -> Vec<(String, Kind)> {
    let mut cases: Vec<(String, Kind)> = Vec::new();
    let mut integer = |code: &str| cases.push((code.to_owned(), Kind::Integer));
    for name in [
        "sh1add",
        "sh2add",
        "sh3add",
        "andn",
        "orn",
        "xnor",
        "min",
        "minu",
        "max",
        "maxu",
        "rol",
        "ror",
        "bclr",
        "bext",
        "binv",
        "bset",
        "add.uw",
        "sh1add.uw",
        "sh2add.uw",
        "sh3add.uw",
        "rolw",
        "rorw",
    ] {
        integer(&format!("{name} a0, a0, a1"));
    }
    for name in [
        "clz", "ctz", "cpop", "sext.b", "sext.h", "zext.h", "orc.b", "rev8", "clzw", "ctzw",
        "cpopw", "zext.w",
    ] {
        integer(&format!("{name} a0, a0"));
    }
    for (name, amount) in [
        ("rori", 13),
        ("bclri", 7),
        ("bexti", 31),
        ("binvi", 0),
        ("bseti", 30),
        ("rori", 40),
        ("bseti", 63),
        ("roriw", 9),
        ("slli.uw", 3),
        ("slli.uw", 40),
    ] {
        integer(&format!("{name} a0, a0, {amount}"));
    }
    for name in [
        "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh",
        "mulhsu", "mulhu", "div", "divu", "rem", "remu", "addw", "subw", "sllw", "srlw", "sraw",
        "mulw", "divw", "divuw", "remw", "remuw",
    ] {
        integer(&format!("{name} a0, a0, a1"));
    }
    for (name, immediate) in [
        ("addi", "-5"),
        ("addi", "2047"),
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
        ("slli", "63"),
        ("srli", "1"),
        ("srli", "32"),
        ("srai", "7"),
        ("srai", "63"),
        ("addiw", "0"),
        ("addiw", "-1"),
        ("slliw", "3"),
        ("slliw", "31"),
        ("srliw", "4"),
        ("srliw", "31"),
        ("sraiw", "9"),
    ] {
        integer(&format!("{name} a0, a0, {immediate}"));
    }
    integer("lui a0, 0x12345");
    integer("lui a0, 0xfffff");
    integer("lui a2, 0x80000\nadd a0, a0, a2");
    integer("mv a0, a1");
    integer("neg a0, a1");
    integer("add a0, zero, zero");
    integer("add zero, a0, a1");
    for (load, width) in [
        ("lb", "sb"),
        ("lbu", "sb"),
        ("lh", "sh"),
        ("lhu", "sh"),
        ("lw", "sw"),
        ("lwu", "sw"),
        ("ld", "sd"),
    ] {
        integer(&format!(
            "addi sp, sp, -32\nsd a1, 8(sp)\n{width} a0, 8(sp)\n{load} a0, 8(sp)\naddi sp, sp, 32"
        ));
    }
    for branch in ["beq", "bne", "blt", "bge", "bltu", "bgeu"] {
        integer(&format!("{branch} a0, a1, 1f\nli a0, 0\nret\n1:\nli a0, 1"));
    }
    integer("beqz a0, 1f\nmv a0, a1\n1:");
    integer("bgtz a1, 1f\nneg a1, a1\n1:\nadd a0, a0, a1");
    integer("jal a2, 1f\n1:\nli a0, 3");
    integer(
        "2:\nauipc a2, %pcrel_hi(1f)\njalr zero, %pcrel_lo(2b)(a2)\nli a0, 9\n1:\naddi a0, a0, 1",
    );
    for width in ["w", "d"] {
        for name in [
            "amoswap", "amoadd", "amoxor", "amoand", "amoor", "amomin", "amomax", "amominu",
            "amomaxu",
        ] {
            integer(&format!(
                "addi sp, sp, -32\nsd a0, 8(sp)\naddi a2, sp, 8\n{name}.{width} a3, a1, (a2)\nld a0, 8(sp)\nxor a0, a0, a3\naddi sp, sp, 32"
            ));
            integer(&format!(
                "addi sp, sp, -32\nsd a0, 8(sp)\naddi a2, sp, 8\n{name}.{width} a0, a1, (a2)\naddi sp, sp, 32"
            ));
        }
    }
    for (name, suffix) in [
        ("fcvt.w", ""),
        ("fcvt.wu", ""),
        ("fcvt.l", ""),
        ("fcvt.lu", ""),
    ] {
        for mode in ["rtz", "rne", "rdn", "rup", "rmm"] {
            integer(&format!("{DOUBLE}{name}.d{suffix} a0, fa0, {mode}"));
            integer(&format!("{SINGLE}{name}.s{suffix} a0, fa0, {mode}"));
        }
    }
    for compare in ["feq", "flt", "fle"] {
        integer(&format!("{DOUBLE}{compare}.d a0, fa0, fa1"));
        integer(&format!("{SINGLE}{compare}.s a0, fa0, fa1"));
    }
    integer(&format!("{SINGLE}fmv.x.w a0, fa0"));
    integer(&format!("{SINGLE}fmv.x.d a0, fa0"));
    integer("addi sp, sp, -16\nfmv.w.x fa0, a0\nfsw fa0, 4(sp)\nlw a0, 4(sp)\naddi sp, sp, 16");
    integer("addi sp, sp, -16\nsw a0, 4(sp)\nflw fa0, 4(sp)\nfmv.x.d a0, fa0\naddi sp, sp, 16");
    integer("addi sp, sp, -16\nfmv.d.x fa0, a0\nfsd fa0, 8(sp)\nld a0, 8(sp)\naddi sp, sp, 16");
    integer("addi sp, sp, -16\nsd a0, 8(sp)\nfld fa0, 8(sp)\nfmv.x.d a0, fa0\naddi sp, sp, 16");
    for sign in ["fsgnj", "fsgnjn", "fsgnjx"] {
        integer(&format!("{DOUBLE}{sign}.d fa0, fa0, fa1\nfmv.x.d a0, fa0"));
        integer(&format!("{SINGLE}{sign}.s fa0, fa0, fa1\nfmv.x.d a0, fa0"));
    }
    for extreme in ["fmin", "fmax"] {
        integer(&format!(
            "{DOUBLE}{extreme}.d fa0, fa0, fa1\nfmv.x.d a0, fa0"
        ));
        integer(&format!(
            "{SINGLE}{extreme}.s fa0, fa0, fa1\nfmv.x.d a0, fa0"
        ));
    }
    integer(&format!("{DOUBLE}fclass.d a0, fa0"));
    integer(&format!("{SINGLE}fclass.s a0, fa0"));
    integer(&format!("{DOUBLE}fclass.d a0, fa1"));
    integer(&format!("{SINGLE}fclass.s a0, fa1"));
    for unary in ["fmv", "fneg", "fabs"] {
        integer(&format!("{DOUBLE}{unary}.d fa0, fa1\nfmv.x.d a0, fa0"));
        integer(&format!("{SINGLE}{unary}.s fa0, fa1\nfmv.x.d a0, fa0"));
    }
    let mut float = |code: String, kind: Kind| cases.push((code, kind));
    for name in ["fadd", "fsub", "fmul", "fdiv"] {
        float(
            format!("{DOUBLE}{name}.d fa0, fa0, fa1\nfmv.x.d a0, fa0"),
            Kind::Double,
        );
        float(
            format!("{SINGLE}{name}.s fa0, fa0, fa1\nfmv.x.d a0, fa0"),
            Kind::Single,
        );
    }
    for name in ["fmadd", "fmsub", "fnmsub", "fnmadd"] {
        float(
            format!("{DOUBLE}fmv.d.x fa2, a0\n{name}.d fa0, fa0, fa1, fa2\nfmv.x.d a0, fa0"),
            Kind::Double,
        );
        float(
            format!("{SINGLE}fmv.w.x fa2, a1\n{name}.s fa0, fa0, fa1, fa2\nfmv.x.d a0, fa0"),
            Kind::Single,
        );
    }
    float(
        format!("{DOUBLE}fsqrt.d fa0, fa0\nfmv.x.d a0, fa0"),
        Kind::Double,
    );
    float(
        format!("{SINGLE}fsqrt.s fa0, fa0\nfmv.x.d a0, fa0"),
        Kind::Single,
    );
    float(
        format!("{DOUBLE}fcvt.s.d fa0, fa0\nfmv.x.d a0, fa0"),
        Kind::Single,
    );
    float(
        format!("{SINGLE}fcvt.d.s fa0, fa0\nfmv.x.d a0, fa0"),
        Kind::Double,
    );
    for source in ["w", "wu", "l", "lu"] {
        float(
            format!("fcvt.d.{source} fa0, a0\nfmv.x.d a0, fa0"),
            Kind::Double,
        );
        float(
            format!("fcvt.s.{source} fa0, a0\nfmv.x.d a0, fa0"),
            Kind::Single,
        );
    }
    cases
}

const EDGES: [u64; 50] = [
    0,
    1,
    2,
    7,
    31,
    32,
    33,
    63,
    64,
    255,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0xffff_ffff_8000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0xffff_ffff_ffff_fffe,
    u64::MAX,
    0x0123_4567_89ab_cdef,
    // 1.0, -1.5, 2.5, 0.5, 2^31, 2^63, -2^63, infinities, a NaN and a
    // subnormal, as doubles.
    0x3ff0_0000_0000_0000,
    0xbff8_0000_0000_0000,
    0x4004_0000_0000_0000,
    0x3fe0_0000_0000_0000,
    0x41e0_0000_0000_0000,
    0x43e0_0000_0000_0000,
    0xc3e0_0000_0000_0000,
    0x7ff0_0000_0000_0000,
    0xfff0_0000_0000_0000,
    0x7ff8_0000_0000_0000,
    0x0000_0000_0000_0001,
    // A signalling NaN and a negative NaN, as doubles.
    0x7ff0_0000_0000_0001,
    0xfff8_0000_0000_0000,
    // 1.0, -2.5 and 2^31 as singles in the low half; then a signalling
    // NaN, a NaN, an infinity and a subnormal.
    0x3f80_0000,
    0xc020_0000,
    0x4f00_0000,
    0x7f80_0001,
    0x7fc0_0000,
    0xff80_0000,
    0x0000_0002,
    // About the ends of the integer types: 2^31 - 1, -2^31 - 1, 2^32, 2^64
    // and -0.5 as doubles, and -2^31, 2^32, 2^63, -2^63 and -0.5 as singles.
    0x41df_ffff_ffc0_0000,
    0xc1e0_0000_0020_0000,
    0x41f0_0000_0000_0000,
    0x43f0_0000_0000_0000,
    0xbfe0_0000_0000_0000,
    0xcf00_0000,
    0x4f80_0000,
    0x5f00_0000,
    0xdf00_0000,
    0xbf00_0000,
];

#[test]
fn instructions_match_riscv_linux() {
    let target = Target {
        name: "riscv64",
        family: Family::RiscV,
        triple: "--target=riscv64-linux-gnu",
        flags: &["-march=rv64gc_zba_zbb_zbs"],
        emulator: "qemu-riscv64",
        processor: None,
        word: 8,
        big_endian: false,
    };
    let (cases, kinds): (Vec<String>, Vec<Kind>) = cases().into_iter().unzip();
    check(&target, &cases, &EDGES, |index, _, _| {
        Some(match kinds[index] {
            Kind::Integer => Defined::Bits(u64::MAX),
            Kind::Double => Defined::Double,
            Kind::Single => Defined::Single,
        })
    });
}
