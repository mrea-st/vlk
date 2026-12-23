use super::pairs::{Defined, Family, Target, check};

/// Clears the carry, overflow and summary overflow bits and the condition
/// register, which a case may read.
const CLEAR: &str = "li 12, 0\nmtxer 12\nmtcrf 255, 12\n";
/// A frame for cases that go through memory: r3 and r4 are at 32 and 40,
/// and also at 48 and 56, where the case leaves its result.
const ENTER: &str = "stdu 1, -80(1)\nstd 3, 32(1)\nstd 4, 40(1)\nstd 3, 48(1)\nstd 4, 56(1)\n";
const LEAVE: &str = "ld 3, 48(1)\naddi 1, 1, 80\n";
/// Reads the carry into bit 8 of the result.
const CARRY: &str = "li 5, 0\naddze 5, 5\nsldi 5, 5, 8\nxor 3, 3, 5";
/// v2 holds r3 and then r4, v3 r4 and then r3.
const VECTORS: &str =
    "mtvsrd 34, 3\nmtvsrd 35, 4\nxxmrghd 36, 34, 35\nxxmrghd 35, 35, 34\nvmr 2, 4\n";
/// Both doublewords of v4 folded into r3.
const FOLD: &str = "mfvsrd 3, 36\nxxswapd 36, 36\nmfvsrd 5, 36\nrotldi 5, 5, 1\nxor 3, 3, 5";

/// The cases: the code of each takes r3 and r4 and leaves its result in
/// r3.
fn cases() -> Vec<String> {
    let mut cases: Vec<String> = Vec::new();
    let mut case = |code: &str| cases.push(format!("{CLEAR}{code}"));
    for name in [
        "add", "subf", "and", "andc", "or", "orc", "xor", "nand", "nor", "eqv", "slw", "srw",
        "sraw", "sld", "srd", "srad", "mullw", "mulhw", "mulhwu", "mulld", "mulhd", "mulhdu",
        "divw", "divwu", "divd", "divdu",
    ] {
        case(&format!("{name} 3, 3, 4"));
        // The record form, and the whole condition register after it.
        case(&format!("{name}. 3, 3, 4\nmfcr 3"));
    }
    for name in ["neg", "extsb", "extsh", "extsw", "cntlzw", "cntlzd"] {
        case(&format!("{name} 3, 3"));
        case(&format!("{name}. 3, 3\nmfcr 3"));
    }
    for name in ["popcntb", "popcntw", "popcntd", "cnttzw", "cnttzd"] {
        case(&format!("{name} 3, 3"));
    }
    for name in ["cmpb", "modsw", "moduw", "modsd", "modud"] {
        case(&format!("{name} 3, 3, 4"));
    }
    for amount in [0, 5, 40] {
        case(&format!("extswsli 3, 3, {amount}"));
    }
    for name in ["addc", "subfc"] {
        case(&format!("{name} 3, 3, 4\n{CARRY}"));
    }
    for name in ["adde", "subfe"] {
        for carry in ["addic 5, 4, -1", "li 5, 0\naddic 5, 5, 0"] {
            case(&format!("{carry}\n{name} 3, 3, 4\n{CARRY}"));
        }
    }
    for name in ["addze", "addme", "subfze", "subfme"] {
        case(&format!("addic 5, 4, -1\n{name} 3, 3\n{CARRY}"));
    }
    for (name, immediate) in [("addic", "-1"), ("addic", "100"), ("subfic", "-7")] {
        case(&format!("{name} 3, 3, {immediate}\n{CARRY}"));
    }
    for amount in [0, 1, 31, 32, 63] {
        case(&format!("sradi 3, 3, {amount}\n{CARRY}"));
        case(&format!("sradi. 3, 3, {amount}\nmfcr 3"));
    }
    for amount in [0, 1, 31] {
        case(&format!("srawi 3, 3, {amount}\n{CARRY}"));
    }
    case(&format!("sraw 3, 3, 4\n{CARRY}"));
    case(&format!("srad 3, 3, 4\n{CARRY}"));
    for name in ["addo", "subfo", "mullwo", "mulldo"] {
        case(&format!("{name}. 3, 3, 4\nmfcr 3"));
    }
    case("nego. 3, 3\nmfcr 3");
    for (name, immediate) in [
        ("addi", "-5"),
        ("addis", "0x7fff"),
        ("addis", "-1"),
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
    // In 64-bit code a word rotate whose mask wraps fills the high word
    // with a copy of the rotated low word.
    for (shift, begin, end) in [(0, 0, 31), (5, 3, 20), (8, 24, 7), (16, 16, 15)] {
        case(&format!("rlwinm 3, 3, {shift}, {begin}, {end}"));
        case(&format!("rlwimi 3, 4, {shift}, {begin}, {end}"));
        case(&format!("rlwnm 3, 3, 4, {begin}, {end}"));
    }
    for (shift, mask) in [(0, 0), (0, 32), (1, 0), (13, 7), (32, 32), (63, 1), (60, 4)] {
        case(&format!("rldicl 3, 3, {shift}, {mask}"));
        case(&format!("rldicr 3, 3, {shift}, {mask}"));
        case(&format!("rldic 3, 3, {shift}, {mask}"));
        case(&format!("rldimi 3, 4, {shift}, {mask}"));
        case(&format!("rldcl 3, 3, 4, {mask}"));
        case(&format!("rldcr 3, 3, 4, {mask}"));
    }
    case("rldicl. 3, 3, 0, 32\nmfcr 3");
    for (compare, field) in [("cmpd", 0), ("cmpld", 3), ("cmpw", 7), ("cmplw", 1)] {
        case(&format!("{compare} {field}, 3, 4\nmfcr 3"));
    }
    case("cmpdi 5, 3, -1\ncmpldi 6, 4, 0x8000\ncmpwi 7, 3, 0\nmfcr 3");
    case("cmpd 3, 4\nisel 3, 3, 4, 0");
    case("cmpd 3, 4\nisel 3, 0, 4, 2");
    case("tdi 0, 3, 0\ntd 0, 3, 4");
    case("mtxer 3\nli 3, 0\naddze 3, 3\nmfcr 4\nsldi 4, 4, 1\nor 3, 3, 4");
    case("mtctr 3\nmfctr 3");
    case("mflr 5\nmtlr 4\nmflr 3\nmtlr 5");
    for branch in ["beq", "bne", "blt", "bge", "bgt", "ble"] {
        case(&format!(
            "cmpd 3, 4\n{branch} 1f\nli 3, 5\nblr\n1:\nli 3, 9"
        ));
    }
    case("andi. 4, 4, 7\naddi 4, 4, 1\nmtctr 4\n1:\naddi 3, 3, 3\nbdnz 1b");
    case("mflr 6\nbcl 20, 31, 1f\n1:\nmflr 5\nbcl 20, 31, 2f\n2:\nmflr 3\nmtlr 6\nsubf 3, 5, 3");
    memory_cases(&mut case);
    float_cases(&mut case);
    vector_cases(&mut case);
    cases
}

fn memory_cases(case: &mut impl FnMut(&str)) {
    let mut memory = |body: &str| case(&format!("{ENTER}{body}{LEAVE}"));
    for (load, store) in [
        ("lbz", "stb"),
        ("lhz", "sth"),
        ("lha", "sth"),
        ("lwz", "stw"),
        ("lwa", "stw"),
        ("ld", "std"),
    ] {
        memory(&format!(
            "std 4, 48(1)\n{store} 3, 48(1)\n{load} 3, 48(1)\nstd 3, 48(1)\n"
        ));
    }
    for (load, store) in [
        ("lwzx", "stwx"),
        ("lwax", "stwx"),
        ("ldx", "stdx"),
        ("ldbrx", "stdx"),
        ("ldx", "stdbrx"),
        ("lwbrx", "stwx"),
    ] {
        memory(&format!(
            "std 4, 48(1)\nli 5, 48\n{store} 3, 1, 5\n{load} 3, 1, 5\nstd 3, 48(1)\n"
        ));
    }
    // The update forms leave the address in the base register.
    memory(
        "addi 5, 1, 24\nldu 3, 8(5)\nstdu 4, 8(5)\nsubf 5, 1, 5\nld 6, 40(1)\nxor 3, 3, 6\nadd 3, 3, 5\nstd 3, 48(1)\n",
    );
}

/// A double comes from r3, a single from its low word; the second
/// operand from r4 alike. A NaN result is given as one fixed value: the
/// IR does not model which NaN an operation gives.
fn float_cases(case: &mut impl FnMut(&str)) {
    const DOUBLES: &str = "lfd 1, 32(1)\nlfd 2, 40(1)\nli 5, 32\nlxsdx 33, 1, 5\n";
    const SINGLES: &str = "lfs 1, 32(1)\nlfs 2, 40(1)\nli 5, 32\nlxsspx 33, 1, 5\n";
    const RESULT: &str =
        "stfd 4, 48(1)\nfcmpu 7, 4, 4\nbnu 7, 9f\nli 5, 0x7ff8\nsldi 5, 5, 48\nstd 5, 48(1)\n9:\n";
    let mut float = |body: &str| case(&format!("{ENTER}{body}{LEAVE}"));
    for (loads, precision) in [(DOUBLES, "dp"), (SINGLES, "sp")] {
        for name in ["xsadd", "xssub", "xsmul", "xsdiv"] {
            float(&format!("{loads}{name}{precision} 4, 1, 2\n{RESULT}"));
        }
        for name in [
            "xsmadda", "xsmaddm", "xsmsuba", "xsmsubm", "xsnmadda", "xsnmaddm", "xsnmsuba",
            "xsnmsubm",
        ] {
            float(&format!(
                "{loads}fmr 4, 2\n{name}{precision} 4, 1, 33\n{RESULT}"
            ));
        }
        float(&format!("{loads}xssqrt{precision} 4, 1\n{RESULT}"));
    }
    for name in [
        "xsabsdp",
        "xsnabsdp",
        "xsnegdp",
        "xsrsp",
        "xsrdpi",
        "xsrdpiz",
        "xsrdpip",
        "xsrdpim",
        "frin",
        "friz",
        "frip",
        "frim",
        "xscvspdpn",
    ] {
        float(&format!("{DOUBLES}{name} 4, 1\n{RESULT}"));
    }
    // Defined only for a double that is the value of a single.
    float(&format!("{SINGLES}xscvdpspn 4, 1\n{RESULT}"));
    float(&format!("{DOUBLES}xscpsgndp 4, 1, 2\nstfd 4, 48(1)\n"));
    for compare in ["xscmpudp", "xscmpodp"] {
        float(&format!(
            "{DOUBLES}{compare} 3, 1, 2\nmfcr 5\nstd 5, 48(1)\n"
        ));
    }
    for name in ["xscvdpsxws", "xscvdpuxws"] {
        float(&format!(
            "{DOUBLES}{name} 4, 1\nmffprd 5, 4\nclrldi 5, 5, 32\nstd 5, 48(1)\n"
        ));
    }
    for name in ["xscvdpsxds", "xscvdpuxds"] {
        float(&format!(
            "{DOUBLES}{name} 36, 33\nmfvsrd 5, 36\nstd 5, 48(1)\n"
        ));
    }
    for name in ["xscvsxddp", "xscvuxddp", "xscvsxdsp", "xscvuxdsp"] {
        float(&format!("mtvsrd 1, 3\n{name} 4, 1\n{RESULT}"));
    }
    // The word conversions leave the high word undefined.
    for name in ["fctiw", "fctiwz", "fctiwu", "fctiwuz"] {
        float(&format!("{DOUBLES}{name} 4, 1\nli 5, 48\nstfiwx 4, 1, 5\n"));
    }
    for name in ["fctid", "fctidz", "fctidu", "fctiduz"] {
        float(&format!("{DOUBLES}{name} 4, 1\nstfd 4, 48(1)\n"));
    }
    for name in ["fcfid", "fcfidu", "fcfids", "fcfidus"] {
        float(&format!("mtvsrd 1, 3\n{name} 4, 1\n{RESULT}"));
    }
    for name in ["lfiwax", "lfiwzx"] {
        float(&format!("li 5, 32\n{name} 4, 1, 5\nstfd 4, 48(1)\n"));
    }
    for name in ["lxsiwax", "lxsiwzx"] {
        float(&format!(
            "li 5, 32\n{name} 36, 1, 5\nmfvsrd 5, 36\nstd 5, 48(1)\n"
        ));
    }
    float(&format!("{SINGLES}li 5, 48\nstxsspx 33, 1, 5\n"));
    float("li 5, 40\nlxsdx 34, 1, 5\nli 5, 48\nstxsdx 34, 1, 5\n");
    float("li 5, 40\nlfd 3, 40(1)\nli 5, 48\nstxsiwx 3, 1, 5\n");
    float("mtvsrwa 4, 3\nmffprd 5, 4\nmtvsrwz 36, 4\nmfvsrwz 6, 36\nxor 5, 5, 6\nstd 5, 48(1)\n");
}

fn vector_cases(case: &mut impl FnMut(&str)) {
    let mut vector = |body: &str| case(&format!("{VECTORS}{body}\n{FOLD}"));
    for size in ["b", "h", "w", "d"] {
        vector(&format!("vaddu{size}m 4, 2, 3"));
        vector(&format!("vsubu{size}m 4, 2, 3"));
        for name in ["vmaxs", "vmaxu", "vmins", "vminu"] {
            vector(&format!("{name}{size} 4, 2, 3"));
        }
        for name in ["vsl", "vsr", "vsra", "vrl"] {
            vector(&format!("{name}{size} 4, 2, 3"));
            vector(&format!("{name}{size} 4, 3, 3"));
        }
    }
    // vsl and vsr are defined only where every byte holds the same count.
    for name in ["vsl", "vsr", "vslo", "vsro"] {
        vector(&format!("vspltb 5, 3, 15\n{name} 4, 2, 5"));
    }
    for start in [0, 1, 7, 8, 9, 15] {
        vector(&format!("vsldoi 4, 2, 3, {start}"));
    }
    for start in 0..4 {
        vector(&format!("xxsldwi 36, 34, 35, {start}"));
    }
    vector("vmuluwm 4, 2, 3");
    vector("xsaddqp 4, 2, 3");
    for name in ["vslv", "vsrv", "vrlwnm", "vrldnm"] {
        vector(&format!("{name} 4, 2, 3"));
        vector(&format!("{name} 4, 3, 2"));
    }
    vector("vxor 4, 2, 3\nvrlwmi 4, 2, 3");
    // The emulator clears the bits of the target that vrldmi keeps, so that they are zeros
    // here; the test of the lifter has others.
    vector("vxor 4, 4, 4\nvrldmi 4, 2, 3");
    for name in ["xvmadd", "xvmsub", "xvnmadd", "xvnmsub"] {
        for form in ["a", "m"] {
            vector(&format!("xxlxor 36, 34, 35\n{name}{form}dp 36, 34, 35"));
        }
    }
    // Each byte of the choice names one of the 32 of the two sources.
    vector("vperm 4, 2, 3, 2");
    vector("vperm 4, 3, 2, 3");
    for (store, load) in [
        ("stvx 2, 0, 6", "lvx 4, 0, 6"),
        ("stxv 34, 0(6)", "lxv 36, 0(6)"),
        ("stxv 34, 0(6)", "lxvd2x 36, 0, 6"),
        ("stxvd2x 34, 0, 6", "lvx 4, 0, 6"),
    ] {
        vector(&format!("addi 6, 1, -64\n{store}\n{load}"));
    }
    for name in [
        "vand", "vandc", "vor", "vorc", "vxor", "vnor", "vnand", "veqv",
    ] {
        vector(&format!("{name} 4, 2, 3"));
    }
    for name in [
        "xxland", "xxlandc", "xxlor", "xxlorc", "xxlxor", "xxlnor", "xxlnand", "xxleqv",
    ] {
        vector(&format!("{name} 36, 34, 35"));
    }
    for size in ["h", "w", "d"] {
        vector(&format!("vpku{size}um 4, 2, 3"));
    }
    for (size, elements) in [("b", 16), ("h", 8), ("w", 4)] {
        for element in [0, elements / 2 - 1, elements - 1] {
            vector(&format!("vsplt{size} 4, 2, {element}"));
        }
        vector(&format!("vspltis{size} 4, -3"));
    }
    for element in 0..4 {
        vector(&format!("xxspltw 36, 34, {element}"));
    }
    for choice in 0..4 {
        vector(&format!("xxpermdi 36, 34, 35, {choice}"));
    }
    vector("xxmrghw 36, 34, 35");
    vector("xxmrglw 36, 34, 35");
    vector("xxswapd 36, 34");
    for name in ["xvcvsxwdp", "xvcvuxwdp", "xvcvsxddp", "xvcvuxddp"] {
        vector(&format!("{name} 36, 34"));
    }
    for name in ["xvadddp", "xvsubdp", "xvmuldp", "xvdivdp"] {
        // A NaN result is made zero.
        vector(&format!(
            "{name} 36, 34, 35\nxvcmpeqdp 37, 36, 36\nxxland 36, 36, 37"
        ));
    }
    // Memory in both orders, doublewords and words, and the record forms
    // of the compares.
    for test in ["eq", "gt", "ge"] {
        vector(&format!("xvcmp{test}dp 36, 34, 35"));
        vector(&format!(
            "xvcmp{test}dp. 36, 34, 35\nmfcr 6\nmtvsrd 37, 6\nxxspltd 37, 37, 0\nxxlxor 36, 36, 37"
        ));
    }
    let mut memory = |body: &str| {
        case(&format!(
            "{ENTER}{VECTORS}{body}\n{FOLD}\nstd 3, 48(1)\n{LEAVE}"
        ))
    };
    for (load, store) in [
        ("lxvd2x", "stxvd2x"),
        ("lxvw4x", "stxvw4x"),
        ("lxvd2x", "stxvw4x"),
        ("lxvw4x", "stxvd2x"),
        ("lxvdsx", "stxvd2x"),
    ] {
        memory(&format!(
            "li 5, 32\n{store} 34, 1, 5\nli 5, 36\n{load} 36, 1, 5"
        ));
    }
}

const EDGES: [u64; 30] = [
    0,
    1,
    7,
    31,
    32,
    63,
    64,
    0x7f,
    0x80,
    0xffff,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    0x1_0000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0xffff_ffff_ffff_fffe,
    u64::MAX,
    0x1234_5678_9abc_def0,
    // Doubles: 1, -1.5, 2.5, the infinities, a NaN, the ends of the
    // integer ranges and a subnormal; and singles in the low word.
    0x3ff0_0000_0000_0000,
    0xbff8_0000_0000_0000,
    0x4004_0000_0000_0000,
    0x7ff0_0000_0000_0000,
    0xfff0_0000_0000_0000,
    0x7ff8_0000_0000_0000,
    0x41e0_0000_0000_0000,
    0xc3e0_0000_0000_0000,
    0x43f0_0000_0000_0000,
    0x0000_0000_0000_0001,
    0x4049_0fdb_bf80_0000,
];

#[test]
fn instructions_match_powerpc64_linux() {
    let target = Target {
        name: "powerpc64",
        family: Family::PowerPc,
        triple: "--target=powerpc64le-linux-gnu",
        flags: &["-mcpu=pwr9", "-fno-pic"],
        emulator: "qemu-ppc64le",
        processor: None,
        word: 8,
        big_endian: false,
    };
    let cases = cases();
    check(&target, &cases, &EDGES, |index, left, right| {
        let division = cases[index]
            .lines()
            .filter_map(|line| line.split(' ').next())
            .find(|name| name.starts_with("div") || name.starts_with("mod"));
        let Some(name) = division else {
            return Some(Defined::Bits(u64::MAX));
        };
        // The processor leaves the result of a division by zero, and of the lowest number
        // by minus one, undefined; and the high word of a word division, which its record
        // form compares.
        let words = name.contains('w');
        let (zero, overflows, mask) = if words {
            (
                right as u32 == 0,
                left as u32 == 0x8000_0000 && right as u32 == u32::MAX,
                u64::from(u32::MAX),
            )
        } else {
            (right == 0, left == 1 << 63 && right == u64::MAX, u64::MAX)
        };
        let undefined = zero || !name.contains('u') && overflows || words && name.ends_with('.');
        (!undefined).then_some(Defined::Bits(mask))
    });
}
