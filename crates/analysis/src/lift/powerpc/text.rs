//! Listing text for PowerPC instructions, with the simplified mnemonics the
//! toolchain's disassembler prints. Registers are written by number.

use super::decode::{
    Arith, Barrier, ConditionLogic, ElementShift, FloatArith, FloatTest, FloatUnary, Instruction,
    LaneOp, Logic, Op, Rotate, Rounding, Second, Shift, Size, VectorMemory,
};

fn branch_suffix(instruction: &Instruction) -> &'static str {
    match (instruction.record(), instruction.absolute()) {
        (false, false) => "",
        (true, false) => "l",
        (false, true) => "a",
        (true, true) => "la",
    }
}

/// The simplified mnemonic of a conditional branch's BO field, and whether
/// it names the condition bit.
fn condition_mnemonic(bo: u8, bi: u8) -> Option<(&'static str, &'static str, bool)> {
    Some(match bo {
        0 => ("bdnzf", "", true),
        2 => ("bdzf", "", true),
        4 => ("bf", "", true),
        6 => ("bf", "-", true),
        7 => ("bf", "+", true),
        8 => ("bdnzt", "", true),
        10 => ("bdzt", "", true),
        12 => ("bt", "", true),
        14 => ("bt", "-", true),
        15 => ("bt", "+", true),
        16 if bi == 0 => ("bdnz", "", false),
        18 if bi == 0 => ("bdz", "", false),
        24 if bi == 0 => ("bdnz", "-", false),
        25 if bi == 0 => ("bdnz", "+", false),
        26 if bi == 0 => ("bdz", "-", false),
        27 if bi == 0 => ("bdz", "+", false),
        _ => return None,
    })
}

fn logic_name(op: Logic) -> &'static str {
    match op {
        Logic::And => "and",
        Logic::AndComplement => "andc",
        Logic::Or => "or",
        Logic::OrComplement => "orc",
        Logic::Xor => "xor",
        Logic::Nand => "nand",
        Logic::Nor => "nor",
        Logic::Equivalent => "eqv",
    }
}

fn arith_name(op: Arith) -> &'static str {
    match op {
        Arith::Add => "add",
        Arith::AddCarrying => "addc",
        Arith::AddExtended => "adde",
        Arith::AddToZero => "addze",
        Arith::AddToMinusOne => "addme",
        Arith::SubtractFrom => "subf",
        Arith::SubtractFromCarrying => "subfc",
        Arith::SubtractFromExtended => "subfe",
        Arith::SubtractFromZero => "subfze",
        Arith::SubtractFromMinusOne => "subfme",
        Arith::Negate => "neg",
        Arith::MultiplyLow => "mullw",
        Arith::MultiplyHigh => "mulhw",
        Arith::MultiplyHighUnsigned => "mulhwu",
        Arith::Divide => "divw",
        Arith::DivideUnsigned => "divwu",
        Arith::MultiplyLowDouble => "mulld",
        Arith::MultiplyHighDouble => "mulhd",
        Arith::MultiplyHighDoubleUnsigned => "mulhdu",
        Arith::DivideDouble => "divd",
        Arith::DivideDoubleUnsigned => "divdu",
    }
}

fn trap_condition(to: u8) -> Option<&'static str> {
    Some(match to {
        16 => "lt",
        4 => "eq",
        8 => "gt",
        24 => "ne",
        2 => "llt",
        1 => "lgt",
        31 => "u",
        _ => return None,
    })
}

fn float_name(op: FloatArith) -> &'static str {
    match op {
        FloatArith::Add => "fadd",
        FloatArith::Subtract => "fsub",
        FloatArith::Multiply => "fmul",
        FloatArith::Divide => "fdiv",
        FloatArith::SquareRoot => "fsqrt",
        FloatArith::MultiplyAdd => "fmadd",
        FloatArith::MultiplySubtract => "fmsub",
        FloatArith::NegativeMultiplyAdd => "fnmadd",
        FloatArith::NegativeMultiplySubtract => "fnmsub",
        FloatArith::Select => "fsel",
        FloatArith::Reciprocal => "fre",
        FloatArith::ReciprocalSquareRoot => "frsqrte",
    }
}

/// The listing text of the instruction at `pc`; `wide` for 64-bit code,
/// whose branch targets are not cut to 32 bits.
#[must_use]
pub fn text(instruction: &Instruction, pc: u64, wide: bool) -> String {
    let word = instruction.word;
    let (rt, ra, rb, rc) = (
        instruction.rt(),
        instruction.ra(),
        instruction.rb(),
        instruction.rc(),
    );
    let dot = if instruction.record() { "." } else { "" };
    let simm = instruction.signed_immediate();
    let uimm = instruction.unsigned_immediate();
    let target = || {
        instruction
            .target(pc, wide)
            .map_or_else(String::new, |target| format!("0x{target:x}"))
    };
    match instruction.op {
        _ if instruction.vector_scalar() => vector_text(instruction),
        Op::Illegal | Op::Unknown => format!(".long {:#x}", instruction.word),
        Op::AddImmediate { shifted } => match (shifted, ra) {
            (false, 0) => format!("li {rt}, {simm}"),
            (true, 0) => format!("lis {rt}, {simm}"),
            (false, _) => format!("addi {rt}, {ra}, {simm}"),
            (true, _) => format!("addis {rt}, {ra}, {simm}"),
        },
        Op::AddImmediateCarrying { record } => {
            format!("addic{} {rt}, {ra}, {simm}", if record { "." } else { "" })
        }
        Op::SubtractFromImmediate => format!("subfic {rt}, {ra}, {simm}"),
        Op::MultiplyImmediate => format!("mulli {rt}, {ra}, {simm}"),
        Op::Compare { signed, immediate } => {
            let size = if instruction.compares_doublewords() {
                "d"
            } else {
                "w"
            };
            let logical = if signed { "" } else { "l" };
            let field = match instruction.field_written() {
                0 => String::new(),
                field => format!("{field}, "),
            };
            if immediate {
                let value = if signed {
                    simm.to_string()
                } else {
                    uimm.to_string()
                };
                format!("cmp{logical}{size}i {field}{ra}, {value}")
            } else {
                format!("cmp{logical}{size} {field}{ra}, {rb}")
            }
        }
        Op::Trap { size, second } => {
            let trap = (size, second) == (Size::Word, Second::Register);
            let size = match size {
                Size::Word => "w",
                Size::Double => "d",
            };
            match (second, trap_condition(rt)) {
                _ if trap && rt == 31 && ra == 0 && rb == 0 => "trap".to_owned(),
                (Second::Immediate, Some(condition)) => format!("t{size}{condition}i {ra}, {simm}"),
                (Second::Immediate, None) => format!("t{size}i {rt}, {ra}, {simm}"),
                (Second::Register, Some(condition)) => format!("t{size}{condition} {ra}, {rb}"),
                (Second::Register, None) => format!("t{size} {rt}, {ra}, {rb}"),
            }
        }
        Op::LogicalImmediate { op, shifted } => {
            if word == 0x6000_0000 {
                return "nop".to_owned();
            }
            if word == 0x6800_0000 {
                return "xnop".to_owned();
            }
            let name = match (op, shifted) {
                (Logic::Or, false) => "ori",
                (Logic::Or, true) => "oris",
                (Logic::Xor, false) => "xori",
                (Logic::Xor, true) => "xoris",
                (_, false) => "andi.",
                (_, true) => "andis.",
            };
            format!("{name} {ra}, {rt}, {uimm}")
        }
        Op::Arith(op) => {
            let o = if instruction.overflow() { "o" } else { "" };
            match op {
                Arith::SubtractFrom | Arith::SubtractFromCarrying if o.is_empty() => {
                    let name = if op == Arith::SubtractFrom {
                        "sub"
                    } else {
                        "subc"
                    };
                    format!("{name}{dot} {rt}, {rb}, {ra}")
                }
                Arith::AddToZero
                | Arith::AddToMinusOne
                | Arith::SubtractFromZero
                | Arith::SubtractFromMinusOne
                | Arith::Negate => format!("{}{o}{dot} {rt}, {ra}", arith_name(op)),
                _ => format!("{}{o}{dot} {rt}, {ra}, {rb}", arith_name(op)),
            }
        }
        Op::Logical(op) => match op {
            Logic::Or if rt == rb => format!("mr{dot} {ra}, {rt}"),
            Logic::Nor if rt == rb => format!("not{dot} {ra}, {rt}"),
            _ => format!("{}{dot} {ra}, {rt}, {rb}", logic_name(op)),
        },
        Op::Shift(shift) => {
            let name = match shift {
                Shift::Left => "slw",
                Shift::Right => "srw",
                Shift::RightAlgebraic => "sraw",
                Shift::RightAlgebraicImmediate => "srawi",
                Shift::LeftDouble => "sld",
                Shift::RightDouble => "srd",
                Shift::RightAlgebraicDouble => "srad",
                Shift::RightAlgebraicDoubleImmediate => {
                    return format!("sradi{dot} {ra}, {rt}, {}", instruction.shift6());
                }
            };
            format!("{name}{dot} {ra}, {rt}, {rb}")
        }
        Op::Extend(bytes) => {
            let name = match bytes {
                1 => "extsb",
                2 => "extsh",
                _ => "extsw",
            };
            format!("{name}{dot} {ra}, {rt}")
        }
        Op::CountTrailingZeros { double } => {
            let name = if double { "cnttzd" } else { "cnttzw" };
            format!("{name}{dot} {ra}, {rt}")
        }
        Op::ExtendShift => format!("extswsli{dot} {ra}, {rt}, {}", instruction.shift6()),
        Op::Modulo { double, signed } => format!(
            "mod{}{} {rt}, {ra}, {rb}",
            if signed { 's' } else { 'u' },
            if double { 'd' } else { 'w' }
        ),
        Op::CompareBytes => format!("cmpb {ra}, {rt}, {rb}"),
        Op::TimeBase if instruction.special() == 269 => format!("mftbu {rt}"),
        Op::TimeBase => format!("mftb {rt}"),
        Op::ClearCacheBlock => format!("dcbz {ra}, {rb}"),
        Op::CountLeadingZeros { double } => {
            let name = if double { "cntlzd" } else { "cntlzw" };
            format!("{name}{dot} {ra}, {rt}")
        }
        Op::Rotate(rotate) => rotate_text(instruction, rotate),
        Op::Load { bytes, signed, .. } => {
            let name = match (bytes, signed) {
                (1, _) => "lbz",
                (2, false) => "lhz",
                (2, true) => "lha",
                (4, false) => "lwz",
                (4, true) => "lwa",
                _ => "ld",
            };
            memory_text(instruction, name)
        }
        Op::Store { bytes, .. } => {
            let name = match bytes {
                1 => "stb",
                2 => "sth",
                4 => "stw",
                _ => "std",
            };
            memory_text(instruction, name)
        }
        Op::LoadReversed { bytes } => {
            let name = match bytes {
                2 => "lhbrx",
                4 => "lwbrx",
                _ => "ldbrx",
            };
            format!("{name} {rt}, {ra}, {rb}")
        }
        Op::StoreReversed { bytes } => {
            let name = match bytes {
                2 => "sthbrx",
                4 => "stwbrx",
                _ => "stdbrx",
            };
            format!("{name} {rt}, {ra}, {rb}")
        }
        Op::LoadMultiple => memory_text(instruction, "lmw"),
        Op::StoreMultiple => memory_text(instruction, "stmw"),
        Op::LoadReserved { bytes } => {
            let name = match bytes {
                1 => "lbarx",
                2 => "lharx",
                4 => "lwarx",
                _ => "ldarx",
            };
            if instruction.record() {
                format!("{name} {rt}, {ra}, {rb}, 1")
            } else {
                format!("{name} {rt}, {ra}, {rb}")
            }
        }
        Op::StoreConditional { bytes } => {
            let name = match bytes {
                1 => "stbcx.",
                2 => "sthcx.",
                4 => "stwcx.",
                _ => "stdcx.",
            };
            format!("{name} {rt}, {ra}, {rb}")
        }
        Op::FloatLoad { double, .. } => {
            memory_text(instruction, if double { "lfd" } else { "lfs" })
        }
        Op::FloatStore { double, .. } => {
            memory_text(instruction, if double { "stfd" } else { "stfs" })
        }
        Op::StoreFloatWord => format!("stfiwx {rt}, {ra}, {rb}"),
        Op::Branch => {
            let name = if instruction.record() { "bl" } else { "b" };
            let absolute = if instruction.absolute() { "a" } else { "" };
            format!("{name}{absolute} {}", target())
        }
        Op::BranchConditional => {
            let suffix = branch_suffix(instruction);
            match condition_mnemonic(rt, ra) {
                Some((name, hint, true)) => format!("{name}{suffix}{hint} {ra}, {}", target()),
                Some((name, hint, false)) => format!("{name}{suffix}{hint} {}", target()),
                None => format!("bc{suffix} {rt}, {ra}, {}", target()),
            }
        }
        Op::BranchToLink | Op::BranchToCount => {
            let link = instruction.op == Op::BranchToLink;
            let hint = (word >> 11) & 3;
            let l = if instruction.record() { "l" } else { "" };
            let simplified = match (link, rt) {
                _ if ra != 0 || hint != 0 => None,
                (true, 16) => Some("bdnzlr"),
                (true, 18) => Some("bdzlr"),
                (true, 20) => Some("blr"),
                (true, 24) => Some("bdnzlr-"),
                (true, 25) => Some("bdnzlr+"),
                (true, 26) => Some("bdzlr-"),
                (true, 27) => Some("bdzlr+"),
                (false, 20) => Some("bctr"),
                _ => None,
            };
            match simplified {
                Some(name) => match name.find(['-', '+']) {
                    Some(at) => format!("{}{l}{}", &name[..at], &name[at..]),
                    None => format!("{name}{l}"),
                },
                None => {
                    let name = if link { "bclr" } else { "bcctr" };
                    if hint == 0 {
                        format!("{name}{l} {rt}, {ra}")
                    } else {
                        format!("{name}{l} {rt}, {ra}, {hint}")
                    }
                }
            }
        }
        Op::ConditionLogical(op) => {
            let name = match op {
                ConditionLogic::Nor if ra == rb => return format!("crnot {rt}, {ra}"),
                ConditionLogic::Or if ra == rb => return format!("crmove {rt}, {ra}"),
                ConditionLogic::Xor if rt == ra && ra == rb => return format!("crclr {rt}"),
                ConditionLogic::Equivalent if rt == ra && ra == rb => {
                    return format!("crset {rt}");
                }
                ConditionLogic::And => "crand",
                ConditionLogic::AndComplement => "crandc",
                ConditionLogic::Or => "cror",
                ConditionLogic::OrComplement => "crorc",
                ConditionLogic::Xor => "crxor",
                ConditionLogic::Nand => "crnand",
                ConditionLogic::Nor => "crnor",
                ConditionLogic::Equivalent => "creqv",
            };
            format!("{name} {rt}, {ra}, {rb}")
        }
        Op::MoveConditionField => format!(
            "mcrf {}, {}",
            instruction.field_written(),
            instruction.field_read()
        ),
        Op::MoveFromCondition => {
            if word & (1 << 20) == 0 {
                format!("mfcr {rt}")
            } else {
                format!("mfocrf {rt}, {}", instruction.field_mask())
            }
        }
        Op::MoveToCondition => {
            let mask = instruction.field_mask();
            match (word & (1 << 20) != 0, mask) {
                (true, _) => format!("mtocrf {mask}, {rt}"),
                (false, 0xff) => format!("mtcr {rt}"),
                (false, _) => format!("mtcrf {mask}, {rt}"),
            }
        }
        Op::MoveFromSpecial => match instruction.special() {
            1 => format!("mfxer {rt}"),
            8 => format!("mflr {rt}"),
            _ => format!("mfctr {rt}"),
        },
        Op::MoveToSpecial => match instruction.special() {
            1 => format!("mtxer {rt}"),
            8 => format!("mtlr {rt}"),
            _ => format!("mtctr {rt}"),
        },
        Op::SystemCall => "sc".to_owned(),
        Op::Barrier(Barrier::Sync) => match (word >> 21) & 3 {
            0 => "sync".to_owned(),
            1 => "lwsync".to_owned(),
            2 => "ptesync".to_owned(),
            level => format!("sync {level}"),
        },
        Op::Barrier(Barrier::InstructionSync) => "isync".to_owned(),
        Op::Barrier(Barrier::EnforceOrder) => "eieio".to_owned(),
        Op::CacheHint => {
            let name = match (word >> 1) & 1023 {
                54 => "dcbst",
                86 => "dcbf",
                246 => "dcbtst",
                278 => "dcbt",
                _ => "icbi",
            };
            format!("{name} {ra}, {rb}")
        }
        Op::Select => match rc {
            0 => format!("isellt {rt}, {ra}, {rb}"),
            1 => format!("iselgt {rt}, {ra}, {rb}"),
            2 => format!("iseleq {rt}, {ra}, {rb}"),
            _ => format!("isel {rt}, {ra}, {rb}, {rc}"),
        },
        Op::Float { op, single } => {
            let name = float_name(op);
            let s = if single { "s" } else { "" };
            match op {
                FloatArith::SquareRoot
                | FloatArith::Reciprocal
                | FloatArith::ReciprocalSquareRoot => {
                    format!("{name}{s}{dot} {rt}, {rb}")
                }
                FloatArith::Multiply => format!("{name}{s}{dot} {rt}, {ra}, {rc}"),
                FloatArith::Add | FloatArith::Subtract | FloatArith::Divide => {
                    format!("{name}{s}{dot} {rt}, {ra}, {rb}")
                }
                _ => format!("{name}{s}{dot} {rt}, {ra}, {rc}, {rb}"),
            }
        }
        Op::CopySign => format!("fcpsgn{dot} {rt}, {ra}, {rb}"),
        Op::FloatUnary(op) => {
            let name = match op {
                FloatUnary::Move => "fmr",
                FloatUnary::Negate => "fneg",
                FloatUnary::Absolute => "fabs",
                FloatUnary::NegativeAbsolute => "fnabs",
                FloatUnary::RoundToSingle => "frsp",
                FloatUnary::Round(rounding) => match rounding {
                    Rounding::TowardZero => "friz",
                    Rounding::Up => "frip",
                    Rounding::Down => "frim",
                    _ => "frin",
                },
            };
            format!("{name}{dot} {rt}, {rb}")
        }
        Op::FloatToInteger {
            double,
            toward_zero,
            unsigned,
        } => format!(
            "fcti{}{}{}{dot} {rt}, {rb}",
            if double { "d" } else { "w" },
            if unsigned { "u" } else { "" },
            if toward_zero { "z" } else { "" }
        ),
        Op::IntegerToFloat { unsigned, single } => format!(
            "fcfid{}{}{dot} {rt}, {rb}",
            if unsigned { "u" } else { "" },
            if single { "s" } else { "" }
        ),
        Op::FloatCompare { ordered } => format!(
            "{} {}, {ra}, {rb}",
            if ordered { "fcmpo" } else { "fcmpu" },
            instruction.field_written()
        ),
        Op::MoveFromFloatStatus => format!("mffs{dot} {rt}"),
        Op::MoveToFloatStatus => {
            format!("mtfsf{dot} {}, {rb}", instruction.float_status_mask())
        }
        Op::MoveToFloatStatusBit { set } => {
            format!("mtfsb{}{dot} {rt}", if set { 1 } else { 0 })
        }
        Op::MoveToFloatStatusImmediate => format!(
            "mtfsfi{dot} {}, {}",
            instruction.field_written(),
            (word >> 12) & 15
        ),
        Op::FloatLoadWord { signed } => {
            format!("lfiw{}x {rt}, {ra}, {rb}", if signed { "a" } else { "z" })
        }
        Op::PopCount { bytes } => {
            let name = match bytes {
                1 => "popcntb",
                4 => "popcntw",
                _ => "popcntd",
            };
            format!("{name} {ra}, {rt}")
        }
        _ => vector_text(instruction),
    }
}

fn vector_text(instruction: &Instruction) -> String {
    let (xt, xa, xb) = (instruction.xt(), instruction.xa(), instruction.xb());
    let (ra, rb) = (instruction.ra(), instruction.rb());
    let vector = instruction.names_vectors();
    // A vector instruction names its registers by vector register number.
    let (vt, va, vb) = if vector {
        (xt - 32, xa - 32, xb - 32)
    } else {
        (xt, xa, xb)
    };
    let three = |name: &str| format!("{name} {vt}, {va}, {vb}");
    let two = |name: &str| format!("{name} {xt}, {xb}");
    match instruction.op {
        Op::VectorElements(of) => super::elements::text(instruction, of),
        Op::VectorPermute => format!("vperm {vt}, {va}, {vb}, {}", instruction.rc()),
        Op::VectorLoad(VectorMemory::Quadword) => {
            format!("lxv {xt}, {}({ra})", instruction.displacement())
        }
        Op::VectorStore(VectorMemory::Quadword) => {
            format!("stxv {xt}, {}({ra})", instruction.displacement())
        }
        Op::VectorLoad(VectorMemory::Aligned) => format!("lvx {}, {ra}, {rb}", xt - 32),
        Op::VectorStore(VectorMemory::Aligned) => format!("stvx {}, {ra}, {rb}", xt - 32),
        Op::VectorLoad(memory) => {
            let name = match memory {
                VectorMemory::Double => "lxsdx",
                VectorMemory::Word { signed: true } => "lxsiwax",
                VectorMemory::Word { signed: false } => "lxsiwzx",
                VectorMemory::Single => "lxsspx",
                VectorMemory::Doublewords => "lxvd2x",
                VectorMemory::Words => "lxvw4x",
                VectorMemory::SplatDouble => "lxvdsx",
                VectorMemory::Aligned | VectorMemory::Quadword => unreachable!("named above"),
            };
            format!("{name} {xt}, {ra}, {rb}")
        }
        Op::VectorStore(memory) => {
            let name = match memory {
                VectorMemory::Double => "stxsdx",
                VectorMemory::Word { .. } => "stxsiwx",
                VectorMemory::Single => "stxsspx",
                VectorMemory::Words => "stxvw4x",
                VectorMemory::Doublewords | VectorMemory::SplatDouble => "stxvd2x",
                VectorMemory::Aligned | VectorMemory::Quadword => unreachable!("named above"),
            };
            format!("{name} {xt}, {ra}, {rb}")
        }
        Op::MoveFromVector { word } => {
            let kind = if xt < 32 { "fpr" } else { "vsr" };
            let size = if word { "wz" } else { "d" };
            format!("mf{kind}{size} {ra}, {xt}")
        }
        Op::MoveToVector { bytes, signed } => {
            let kind = if xt < 32 { "fpr" } else { "vsr" };
            let size = match (bytes, signed) {
                (8, _) => "d",
                (_, true) => "wa",
                _ => "wz",
            };
            format!("mt{kind}{size} {xt}, {ra}")
        }
        Op::Float { op, single } => {
            let precision = if single { "sp" } else { "dp" };
            let form = if instruction.word & 1 << 6 != 0 {
                "m"
            } else {
                "a"
            };
            let name = match op {
                FloatArith::Add => "xsadd",
                FloatArith::Subtract => "xssub",
                FloatArith::Multiply => "xsmul",
                FloatArith::Divide => "xsdiv",
                FloatArith::SquareRoot => return two(&format!("xssqrt{precision}")),
                FloatArith::MultiplyAdd => return three(&format!("xsmadd{form}{precision}")),
                FloatArith::MultiplySubtract => return three(&format!("xsmsub{form}{precision}")),
                FloatArith::NegativeMultiplyAdd => {
                    return three(&format!("xsnmadd{form}{precision}"));
                }
                _ => return three(&format!("xsnmsub{form}{precision}")),
            };
            three(&format!("{name}{precision}"))
        }
        Op::FloatUnary(op) => two(match op {
            FloatUnary::Absolute => "xsabsdp",
            FloatUnary::NegativeAbsolute => "xsnabsdp",
            FloatUnary::Negate => "xsnegdp",
            FloatUnary::Round(Rounding::NearestAway) => "xsrdpi",
            FloatUnary::Round(Rounding::TowardZero) => "xsrdpiz",
            FloatUnary::Round(Rounding::Up) => "xsrdpip",
            FloatUnary::Round(_) => "xsrdpim",
            _ => "xsrsp",
        }),
        Op::VectorScalarWord { to_word } => two(if to_word { "xscvdpspn" } else { "xscvspdpn" }),
        Op::FloatCompare { ordered } => format!(
            "{} {}, {xa}, {xb}",
            if ordered { "xscmpodp" } else { "xscmpudp" },
            instruction.field_written()
        ),
        Op::CopySign => three("xscpsgndp"),
        Op::FloatToInteger {
            double, unsigned, ..
        } => two(&format!(
            "xscvdp{}x{}s",
            if unsigned { "u" } else { "s" },
            if double { "d" } else { "w" }
        )),
        Op::IntegerToFloat { unsigned, single } => two(&format!(
            "xscv{}xd{}",
            if unsigned { "u" } else { "s" },
            if single { "sp" } else { "dp" }
        )),
        Op::QuadAdd => three("xsaddqp"),
        Op::VectorFloat(op) => {
            let form = if instruction.word & 1 << 6 != 0 {
                "m"
            } else {
                "a"
            };
            three(&match op {
                FloatArith::Add => "xvadddp".to_owned(),
                FloatArith::Subtract => "xvsubdp".to_owned(),
                FloatArith::Multiply => "xvmuldp".to_owned(),
                FloatArith::MultiplyAdd => format!("xvmadd{form}dp"),
                FloatArith::MultiplySubtract => format!("xvmsub{form}dp"),
                FloatArith::NegativeMultiplyAdd => format!("xvnmadd{form}dp"),
                FloatArith::NegativeMultiplySubtract => format!("xvnmsub{form}dp"),
                _ => "xvdivdp".to_owned(),
            })
        }
        Op::VectorFloatCompare { test, record } => three(&format!(
            "xvcmp{}dp{}",
            match test {
                FloatTest::Equal => "eq",
                FloatTest::Greater => "gt",
                FloatTest::GreaterEqual => "ge",
            },
            if record { "." } else { "" }
        )),
        Op::VectorFromInteger { unsigned, words } => two(&format!(
            "xvcv{}x{}dp",
            if unsigned { "u" } else { "s" },
            if words { "w" } else { "d" }
        )),
        Op::VectorLogical(op) => {
            let name = logic_name(op);
            match (vector, op) {
                (true, Logic::Or) if va == vb => format!("vmr {vt}, {va}"),
                (true, Logic::Nor) if va == vb => format!("vnot {vt}, {va}"),
                (true, _) => three(&format!("v{name}")),
                (false, _) => three(&format!("xxl{name}")),
            }
        }
        Op::VectorShiftWords => format!("xxsldwi {xt}, {xa}, {xb}, {}", instruction.element()),
        Op::VectorShiftBytes => format!("vsldoi {vt}, {va}, {vb}, {}", instruction.element()),
        Op::VectorShiftWhole { right, bytes } => three(match (right, bytes) {
            (false, false) => "vsl",
            (true, false) => "vsr",
            (false, true) => "vslo",
            (true, true) => "vsro",
        }),
        Op::VectorShift { shift, bits } => {
            let size = ["b", "h", "w", "d"][usize::from(bits.trailing_zeros() as u8 - 3)];
            let name = match shift {
                ElementShift::Left => "vsl",
                ElementShift::Right => "vsr",
                ElementShift::RightAlgebraic => "vsra",
                ElementShift::Rotate => "vrl",
            };
            three(&format!("{name}{size}"))
        }
        Op::VectorShiftVariable { right } => three(if right { "vsrv" } else { "vslv" }),
        Op::VectorRotateMask { insert, bits } => three(match (insert, bits) {
            (false, 32) => "vrlwnm",
            (false, _) => "vrldnm",
            (true, 32) => "vrlwmi",
            (true, _) => "vrldmi",
        }),
        Op::VectorPermuteDoublewords => match (instruction.element(), xa == xb) {
            (2, true) => format!("xxswapd {xt}, {xa}"),
            (0, true) => format!("xxspltd {xt}, {xa}, 0"),
            (3, true) => format!("xxspltd {xt}, {xa}, 1"),
            (0, false) => three("xxmrghd"),
            (3, false) => three("xxmrgld"),
            (choice, _) => format!("xxpermdi {xt}, {xa}, {xb}, {choice}"),
        },
        Op::VectorMergeWords { low } => three(if low { "xxmrglw" } else { "xxmrghw" }),
        Op::VectorSplat { bits } => {
            let element = instruction.element();
            if vector {
                let size = ["b", "h", "w"][usize::from(bits.trailing_zeros() as u8 - 3)];
                format!("vsplt{size} {vt}, {vb}, {element}")
            } else {
                format!("xxspltw {xt}, {xb}, {element}")
            }
        }
        Op::VectorSplatImmediate { bits } => {
            let size = ["b", "h", "w"][usize::from(bits.trailing_zeros() as u8 - 3)];
            format!("vspltis{size} {vt}, {}", i8::from_ne_bytes([ra << 3]) >> 3)
        }
        Op::VectorLanes { op, bits } => {
            let size = ["b", "h", "w", "d"][usize::from(bits.trailing_zeros() as u8 - 3)];
            let name = match op {
                LaneOp::Add => format!("vaddu{size}m"),
                LaneOp::Sub => format!("vsubu{size}m"),
                LaneOp::Mul => format!("vmulu{size}m"),
                LaneOp::MaxSigned => format!("vmaxs{size}"),
                LaneOp::MaxUnsigned => format!("vmaxu{size}"),
                LaneOp::MinSigned => format!("vmins{size}"),
                _ => format!("vminu{size}"),
            };
            three(&name)
        }
        Op::VectorPack { from } => {
            let size = ["h", "w", "d"][usize::from(from.trailing_zeros() as u8 - 4)];
            three(&format!("vpku{size}um"))
        }
        _ => String::new(),
    }
}

fn memory_text(instruction: &Instruction, name: &str) -> String {
    let (update, indexed) = match instruction.op {
        Op::Load {
            update, indexed, ..
        }
        | Op::Store {
            update, indexed, ..
        }
        | Op::FloatLoad {
            update, indexed, ..
        }
        | Op::FloatStore {
            update, indexed, ..
        } => (update, indexed),
        _ => (false, false),
    };
    let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
    let u = if update { "u" } else { "" };
    if indexed {
        format!("{name}{u}x {rt}, {ra}, {rb}")
    } else {
        format!("{name}{u} {rt}, {}({ra})", instruction.displacement())
    }
}

fn rotate_text(instruction: &Instruction, rotate: Rotate) -> String {
    let (rs, ra, sh, mb, me) = (
        instruction.rt(),
        instruction.ra(),
        instruction.rb(),
        instruction.rc(),
        instruction.me(),
    );
    let dot = if instruction.record() { "." } else { "" };
    match rotate {
        Rotate::WordImmediateMask => {
            if !instruction.record() {
                if mb == 0 && me == 31 - sh {
                    return format!("slwi {ra}, {rs}, {sh}");
                }
                if sh != 0 && mb == 32 - sh && me == 31 {
                    return format!("srwi {ra}, {rs}, {mb}");
                }
            }
            if mb == 0 && me == 31 {
                format!("rotlwi{dot} {ra}, {rs}, {sh}")
            } else if sh == 0 && me == 31 {
                format!("clrlwi{dot} {ra}, {rs}, {mb}")
            } else {
                format!("rlwinm{dot} {ra}, {rs}, {sh}, {mb}, {me}")
            }
        }
        Rotate::WordMask if mb == 0 && me == 31 => format!("rotlw{dot} {ra}, {rs}, {sh}"),
        Rotate::WordMask => format!("rlwnm{dot} {ra}, {rs}, {sh}, {mb}, {me}"),
        Rotate::WordImmediateInsert => format!("rlwimi{dot} {ra}, {rs}, {sh}, {mb}, {me}"),
        Rotate::DoubleClearLeft if instruction.shift6() == 0 => {
            format!("clrldi{dot} {ra}, {rs}, {}", instruction.mask6())
        }
        Rotate::DoubleClearLeft if instruction.mask6() == 0 => {
            format!("rotldi{dot} {ra}, {rs}, {}", instruction.shift6())
        }
        Rotate::DoubleClearRight
            if !instruction.record() && instruction.mask6() == 63 - instruction.shift6() =>
        {
            format!("sldi {ra}, {rs}, {}", instruction.shift6())
        }
        Rotate::DoubleClearLeft
        | Rotate::DoubleClearRight
        | Rotate::DoubleClear
        | Rotate::DoubleInsert => {
            let name = match rotate {
                Rotate::DoubleClearLeft => "rldicl",
                Rotate::DoubleClearRight => "rldicr",
                Rotate::DoubleClear => "rldic",
                _ => "rldimi",
            };
            format!(
                "{name}{dot} {ra}, {rs}, {}, {}",
                instruction.shift6(),
                instruction.mask6()
            )
        }
        Rotate::DoubleRegisterClearLeft | Rotate::DoubleRegisterClearRight => {
            let name = if rotate == Rotate::DoubleRegisterClearLeft {
                "rldcl"
            } else {
                "rldcr"
            };
            format!("{name}{dot} {ra}, {rs}, {sh}, {}", instruction.mask6())
        }
    }
}
