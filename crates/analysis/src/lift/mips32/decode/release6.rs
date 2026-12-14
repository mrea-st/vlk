//! Release 6, which removed the delay-slot branches that skip their slot,
//! the unaligned accesses, HI and LO, the float condition flags and the
//! multiply-add instructions, and gave most of their encodings to new
//! instructions: compact branches, PC-relative addressing, and three-operand
//! products and quotients.

use super::{Compare, Extreme, FloatChoice, Instruction, Op};

fn signed_field(word: u32, bits: u32) -> i64 {
    i64::from((word << (32 - bits)) as i32 >> (32 - bits))
}

pub(crate) fn decode_word(word: u32, wide: bool) -> Option<Instruction> {
    let rs = (word >> 21 & 31) as u8;
    let rt = (word >> 16 & 31) as u8;
    let rd = (word >> 11 & 31) as u8;
    let signed = signed_field(word, 16);
    let instruction = |op: Op, rs: u8, rt: u8, imm: i64| Instruction {
        op,
        rs,
        rt,
        rd,
        imm,
        word,
        wide,
    };
    let make = |op: Op, imm: i64| instruction(op, rs, rt, imm);
    // A compact branch compares `first` with `second`, either of which
    // may be zero.
    let compact = |compare: Compare, link: bool, first: u8, second: u8, offset: i64| {
        instruction(
            Op::CompactBranch {
                compare,
                link,
                guard: false,
            },
            first,
            second,
            offset * 4,
        )
    };
    let branch16 = |compare, link, first, second| compact(compare, link, first, second, signed);
    Some(match word >> 26 {
        0 => return special(word, wide),
        1 => match rt {
            0 | 1 => return super::decode_word(word, wide),
            // Of the branches that link, only those on $zero are left:
            // `nal` and `bal`.
            16 | 17 if rs == 0 => return super::decode_word(word, wide),
            6 if wide => instruction(
                Op::AddUpper {
                    shift: 32,
                    double: true,
                },
                rs,
                rs,
                signed,
            ),
            30 if wide => instruction(
                Op::AddUpper {
                    shift: 48,
                    double: true,
                },
                rs,
                rs,
                signed,
            ),
            31 => make(Op::Other, 0),
            _ => return None,
        },
        // POP06 and POP07: blez and bgtz when rt is zero.
        6 | 7 if rt == 0 => return super::decode_word(word, wide),
        6 if rs == 0 => branch16(Compare::LessEqual, true, rt, 0),
        6 if rs == rt => branch16(Compare::GreaterEqual, true, rt, 0),
        6 => branch16(Compare::AboveEqual, false, rs, rt),
        7 if rs == 0 => branch16(Compare::Greater, true, rt, 0),
        7 if rs == rt => branch16(Compare::Less, true, rt, 0),
        7 => branch16(Compare::Below, false, rs, rt),
        // POP10 and POP30: the overflow tests when rs is at least rt.
        8 if rs >= rt => branch16(Compare::Overflow, false, rs, rt),
        8 if rs == 0 => branch16(Compare::Equal, true, rt, 0),
        8 => branch16(Compare::Equal, false, rs, rt),
        24 if rs >= rt => branch16(Compare::NoOverflow, false, rs, rt),
        24 if rs == 0 => branch16(Compare::NotEqual, true, rt, 0),
        24 => branch16(Compare::NotEqual, false, rs, rt),
        // POP26 and POP27.
        22 | 23 if rt == 0 => return None,
        22 if rs == 0 => branch16(Compare::LessEqual, false, rt, 0),
        22 if rs == rt => branch16(Compare::GreaterEqual, false, rt, 0),
        22 => branch16(Compare::GreaterEqual, false, rs, rt),
        23 if rs == 0 => branch16(Compare::Greater, false, rt, 0),
        23 if rs == rt => branch16(Compare::Less, false, rt, 0),
        23 => branch16(Compare::Less, false, rs, rt),
        // POP66 and POP76: jic and jialc when rs is zero.
        54 | 62 if rs == 0 => make(
            Op::JumpIndexed {
                link: word >> 26 == 62,
            },
            signed,
        ),
        54 => compact(Compare::Equal, false, rs, 0, signed_field(word, 21)),
        62 => compact(Compare::NotEqual, false, rs, 0, signed_field(word, 21)),
        50 | 58 => make(
            Op::CompactJump {
                link: word >> 26 == 58,
            },
            signed_field(word, 26) * 4,
        ),
        59 => {
            let pc = |op| instruction(op, 0, rs, signed_field(word, 19) * 4);
            match word >> 19 & 3 {
                0 => pc(Op::AddPc { aligned: false }),
                1 => pc(Op::LoadPc {
                    bytes: 4,
                    signed: true,
                }),
                2 if wide => pc(Op::LoadPc {
                    bytes: 4,
                    signed: false,
                }),
                _ => match word >> 16 & 7 {
                    6 => instruction(Op::AddPc { aligned: false }, 0, rs, signed << 16),
                    7 => instruction(Op::AddPc { aligned: true }, 0, rs, signed << 16),
                    0..=3 if wide => instruction(
                        Op::LoadPc {
                            bytes: 8,
                            signed: false,
                        },
                        0,
                        rs,
                        signed_field(word, 18) * 8,
                    ),
                    _ => return None,
                },
            }
        }
        15 if rs != 0 => make(
            Op::AddUpper {
                shift: 16,
                double: false,
            },
            signed,
        ),
        29 if wide && rs != 0 => make(
            Op::AddUpper {
                shift: 16,
                double: true,
            },
            signed,
        ),
        17 => return float(word, wide),
        31 => return special3(word, wide),
        // Removed: the branches that skip their slot, the unaligned
        // accesses, the multiply-add and float-indexed groups, and the
        // linked accesses, cache and prefetch, which moved.
        19..=21 | 26..=28 | 34 | 38 | 42 | 44..=48 | 51 | 52 | 56 | 60 => return None,
        _ => return super::decode_word(word, wide),
    })
}

fn special(word: u32, wide: bool) -> Option<Instruction> {
    let rs = (word >> 21 & 31) as u8;
    let rt = (word >> 16 & 31) as u8;
    let rd = (word >> 11 & 31) as u8;
    let amount = word >> 6 & 31;
    let function = word & 63;
    let make = |op: Op, imm: i64| Instruction {
        op,
        rs,
        rt,
        rd,
        imm,
        word,
        wide,
    };
    let double = function & 4 != 0;
    Some(match function {
        5 | 21 if amount < 4 && (function == 5 || wide) => make(
            Op::ShiftAdd {
                double: function == 21,
            },
            i64::from(amount + 1),
        ),
        16 if rt == 0 && amount == 1 => make(Op::CountLeadingZeros, 0),
        17 if rt == 0 && amount == 1 => make(Op::CountLeadingOnes, 0),
        18 if wide && rt == 0 && amount == 1 => make(Op::DoubleCountLeadingZeros, 0),
        19 if wide && rt == 0 && amount == 1 => make(Op::DoubleCountLeadingOnes, 0),
        24..=31 if matches!(amount, 2 | 3) && (!double || wide) => {
            let high = amount == 3;
            let signed = function & 1 == 0;
            if function & 2 == 0 {
                make(
                    Op::Product {
                        high,
                        signed,
                        double,
                    },
                    0,
                )
            } else {
                make(
                    Op::Quotient {
                        remainder: high,
                        signed,
                        double,
                    },
                    0,
                )
            }
        }
        53 | 55 if amount == 0 => make(
            Op::SelectZero {
                zero: function == 53,
            },
            0,
        ),
        // Removed: movf and movt, movz and movn, and HI and LO with what
        // read and wrote them.
        1 | 10 | 11 | 16..=19 | 24..=31 => return None,
        _ => return super::decode_word(word, wide),
    })
}

fn special3(word: u32, wide: bool) -> Option<Instruction> {
    let rs = (word >> 21 & 31) as u8;
    let rt = (word >> 16 & 31) as u8;
    let rd = (word >> 11 & 31) as u8;
    let amount = word >> 6 & 31;
    let function = word & 63;
    let make = |op: Op, imm: i64| Instruction {
        op,
        rs,
        rt,
        rd,
        imm,
        word,
        wide,
    };
    // The linked accesses take a 9-bit offset.
    let offset = i64::from((word as i32) << 16 >> 23);
    Some(match function {
        32 if rs == 0 && amount == 0 => make(Op::BitSwap { double: false }, 0),
        32 if amount >> 2 == 2 => make(Op::Align { double: false }, i64::from(amount & 3)),
        36 if wide && rs == 0 && amount == 0 => make(Op::BitSwap { double: true }, 0),
        36 if wide && amount >> 3 == 1 => make(Op::Align { double: true }, i64::from(amount & 7)),
        54 if word & 0x40 == 0 => make(Op::LoadLinked { double: false }, offset),
        38 if word & 0x40 == 0 => make(Op::StoreConditional { double: false }, offset),
        55 if wide && word & 0x40 == 0 => make(Op::LoadLinked { double: true }, offset),
        39 if wide && word & 0x40 == 0 => make(Op::StoreConditional { double: true }, offset),
        // Cache control and prefetch hints.
        37 | 53 => make(Op::Other, 0),
        _ => return super::decode_word(word, wide),
    })
}

fn float(word: u32, wide: bool) -> Option<Instruction> {
    let rs = (word >> 21 & 31) as u8;
    let rt = (word >> 16 & 31) as u8;
    let rd = (word >> 11 & 31) as u8;
    let format = word >> 21 & 31;
    let fd = i64::from(word >> 6 & 31);
    let function = word & 63;
    let make = |op: Op, imm: i64| Instruction {
        op,
        rs,
        rt,
        rd,
        imm,
        word,
        wide,
    };
    let signed = signed_field(word, 16);
    let double = format & 1 == 1;
    Some(match format {
        // The branches and selections on condition flags are gone.
        8 => return None,
        9 | 13 => make(Op::FloatBitBranch { set: format == 13 }, signed * 4),
        16 | 17 => match function {
            16 => make(
                Op::FloatChoose {
                    choice: FloatChoice::Bit,
                    double,
                },
                fd,
            ),
            20 | 23 => make(
                Op::FloatChoose {
                    choice: if function == 20 {
                        FloatChoice::Zero
                    } else {
                        FloatChoice::NotZero
                    },
                    double,
                },
                fd,
            ),
            24 | 25 => make(
                Op::FloatFused {
                    subtract: function == 25,
                    double,
                },
                fd,
            ),
            26 if rt == 0 => make(Op::FloatRound { double }, fd),
            27 if rt == 0 => make(Op::FloatClass { double }, fd),
            28..=31 => make(
                Op::FloatExtreme {
                    extreme: match function {
                        28 => Extreme::Min,
                        29 => Extreme::MinMagnitude,
                        30 => Extreme::Max,
                        _ => Extreme::MaxMagnitude,
                    },
                    double,
                },
                fd,
            ),
            17..=19 | 48..=63 => return None,
            _ => {
                return super::float(
                    word,
                    &make,
                    signed,
                    super::Variant {
                        big: false,
                        wide,
                        r6: true,
                    },
                );
            }
        },
        // The word and doubleword formats name the comparisons of singles
        // and doubles. Bit 4 negates only the unordered, equal and
        // unordered-or-equal tests.
        20 | 21
            if function < 16 || (16..32).contains(&function) && matches!(function & 7, 1..=3) =>
        {
            make(
                Op::FloatCompareMask {
                    condition: function as u8,
                    double,
                },
                fd,
            )
        }
        _ => {
            return super::float(
                word,
                &make,
                signed,
                super::Variant {
                    big: false,
                    wide,
                    r6: true,
                },
            );
        }
    })
}
