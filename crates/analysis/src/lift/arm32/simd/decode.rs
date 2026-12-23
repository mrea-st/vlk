//! The encodings of the Advanced SIMD instructions, as the architecture
//! reference manual groups them. A T32 encoding is its A32 one with the
//! prefix 0b111U1111 for data processing and 0b11111001 for loads and stores
//! in place of 0b1111001U and 0b11110100; the transfers to and from the
//! general registers share the A32 encoding with the condition always.

use super::{
    Access, Compare, Float, Instruction, Long, Narrow, Op, Permute, Saturation, Scalar, Shift,
    Source, Structures, Unary, Writeback,
};
use vlk_ir::ir::LaneOp;

/// The instruction `word` encodes, `word` being an A32 encoding or the two
/// halfwords of a T32 one. None for one that is unallocated or
/// unpredictable, or that is not modeled.
pub(in crate::lift::arm32) fn decode(word: u32, thumb: bool) -> Option<Instruction> {
    let word = if thumb {
        match word >> 24 {
            0xef | 0xff => 0xf200_0000 | ((word >> 4) & 0x0100_0000) | (word & 0x00ff_ffff),
            0xf9 => 0xf400_0000 | (word & 0x00ff_ffff),
            _ if word >> 28 == 0xe => word,
            _ => return None,
        }
    } else {
        word
    };
    match word >> 24 {
        0xf2 | 0xf3 => data_processing(word),
        0xf4 if word & (1 << 20) == 0 => structures(word),
        _ if word >> 28 != 0xf => transfer(word),
        _ => None,
    }
}

/// D:Vd, the destination D register.
fn vd(word: u32) -> u8 {
    (((word >> 18) & 16) | ((word >> 12) & 15)) as u8
}

/// N:Vn.
fn vn(word: u32) -> u8 {
    (((word >> 3) & 16) | ((word >> 16) & 15)) as u8
}

/// M:Vm.
fn vm(word: u32) -> u8 {
    (((word >> 1) & 16) | (word & 15)) as u8
}

/// The D registers an operand spans: two, a Q register, when Q is set.
fn count(word: u32) -> u8 {
    if word & (1 << 6) == 0 { 1 } else { 2 }
}

/// Whether the registers name Q registers where they span two: a Q
/// register is an even-numbered pair.
fn paired(count: u8, registers: &[u8]) -> bool {
    count == 1 || registers.iter().all(|register| register % 2 == 0)
}

fn signed_or_unsigned(unsigned: bool, signed: LaneOp, other: LaneOp) -> LaneOp {
    if unsigned { other } else { signed }
}

fn data_processing(word: u32) -> Option<Instruction> {
    let unsigned = word & (1 << 24) != 0;
    if word & (1 << 23) == 0 {
        return same_length(word, unsigned);
    }
    if word & (1 << 4) != 0 {
        return if (word >> 19) & 7 == 0 && word & (1 << 7) == 0 {
            immediate(word)
        } else {
            shift(word, unsigned)
        };
    }
    if (word >> 20) & 3 != 3 {
        return if word & (1 << 6) == 0 {
            different_lengths(word, unsigned)
        } else {
            by_scalar(word, unsigned)
        };
    }
    if !unsigned {
        let (d, n, m, count) = (vd(word), vn(word), vm(word), count(word));
        let bytes = ((word >> 8) & 15) as u8;
        return (paired(count, &[d, n, m]) && u16::from(bytes) < 8 * u16::from(count)).then_some(
            Instruction::Extract {
                bytes,
                d,
                n,
                m,
                count,
            },
        );
    }
    if word & (1 << 11) == 0 {
        return miscellaneous(word);
    }
    if (word >> 10) & 3 == 2 && word & (1 << 4) == 0 {
        let (d, n, m) = (vd(word), vn(word), vm(word));
        let length = ((word >> 8) & 3) as u8 + 1;
        return (n + length <= 32).then_some(Instruction::Table {
            d,
            n,
            length,
            m,
            extend: word & (1 << 6) != 0,
        });
    }
    if (word >> 8) & 15 == 0b1100 && word & (1 << 7) == 0 {
        let imm4 = (word >> 16) & 15;
        let (bits, index) = match imm4.trailing_zeros() {
            0 => (8, imm4 >> 1),
            1 => (16, imm4 >> 2),
            2 => (32, imm4 >> 3),
            _ => return None,
        };
        let (d, count) = (vd(word), count(word));
        return paired(count, &[d]).then_some(Instruction::Duplicate {
            bits,
            d,
            count,
            lane: Scalar {
                register: vm(word),
                index: index as u8,
            },
        });
    }
    None
}

fn same_length(word: u32, unsigned: bool) -> Option<Instruction> {
    let (d, n, m, count) = (vd(word), vn(word), vm(word), count(word));
    if !paired(count, &[d, n, m]) {
        return None;
    }
    let size = (word >> 20) & 3;
    let bits = 8u8 << size;
    let narrow = size != 3;
    let second = word & (1 << 4) != 0;
    let pairwise = |op, bits| (count == 1).then_some(Instruction::Pairwise { op, bits, d, n, m });
    let op = match ((word >> 8) & 15, second) {
        (0 | 2, false) if narrow => Op::Halving {
            subtract: word & (1 << 9) != 0,
            round: false,
            signed: !unsigned,
        },
        (1, false) if narrow => Op::Halving {
            subtract: false,
            round: true,
            signed: !unsigned,
        },
        (0, true) => Op::Lane(signed_or_unsigned(
            unsigned,
            LaneOp::AddSaturatingSigned,
            LaneOp::AddSaturatingUnsigned,
        )),
        (2, true) => Op::Lane(signed_or_unsigned(
            unsigned,
            LaneOp::SubSaturatingSigned,
            LaneOp::SubSaturatingUnsigned,
        )),
        (1, true) => match (unsigned, size) {
            (false, 0) => Op::And,
            (false, 1) => Op::AndNot,
            (false, 2) => Op::Or,
            (false, _) => Op::OrNot,
            (true, 0) => Op::Xor,
            (true, 1) => Op::Select,
            (true, 2) => Op::Insert { where_set: true },
            (true, _) => Op::Insert { where_set: false },
        },
        (3, false) if narrow => Op::Lane(signed_or_unsigned(
            unsigned,
            LaneOp::GreaterSigned,
            LaneOp::GreaterUnsigned,
        )),
        (3, true) if narrow => Op::Lane(signed_or_unsigned(
            unsigned,
            LaneOp::GreaterEqualSigned,
            LaneOp::GreaterEqualUnsigned,
        )),
        (4 | 5, saturate) => Op::ShiftVariable {
            signed: !unsigned,
            round: (word >> 8) & 15 == 5,
            saturate,
        },
        (6, false) if narrow => Op::Lane(signed_or_unsigned(
            unsigned,
            LaneOp::MaxSigned,
            LaneOp::MaxUnsigned,
        )),
        (6, true) if narrow => Op::Lane(signed_or_unsigned(
            unsigned,
            LaneOp::MinSigned,
            LaneOp::MinUnsigned,
        )),
        (7, accumulate) if narrow => Op::AbsoluteDifference {
            signed: !unsigned,
            accumulate,
        },
        (8, false) => Op::Lane(if unsigned { LaneOp::Sub } else { LaneOp::Add }),
        (8, true) if narrow => {
            if unsigned {
                Op::Lane(LaneOp::Equal)
            } else {
                Op::Test
            }
        }
        (9, false) if narrow => {
            if unsigned {
                Op::MultiplySubtract
            } else {
                Op::MultiplyAdd
            }
        }
        (9, true) if narrow && !unsigned => Op::Lane(LaneOp::Mul),
        (9, true) if size == 0 => Op::PolynomialMultiply,
        (11, false) if size == 1 || size == 2 => Op::DoublingMultiplyHigh { round: unsigned },
        (10, minimum) if narrow => {
            return pairwise(
                Op::Lane(match (minimum, unsigned) {
                    (false, false) => LaneOp::MaxSigned,
                    (false, true) => LaneOp::MaxUnsigned,
                    (true, false) => LaneOp::MinSigned,
                    (true, true) => LaneOp::MinUnsigned,
                }),
                bits,
            );
        }
        (11, true) if narrow && !unsigned => return pairwise(Op::Lane(LaneOp::Add), bits),
        (12..=15, _) if size & 1 == 0 => {
            let other = size & 2 != 0;
            let float = match ((word >> 8) & 15, second, unsigned, other) {
                (13, false, false, false) => Float::Add,
                (13, false, false, true) => Float::Subtract,
                (13, false, true, false) => return pairwise(Op::Float(Float::Add), 32),
                (13, false, true, true) => Float::AbsoluteDifference,
                (13, true, false, false) => Float::MultiplyAdd,
                (13, true, false, true) => Float::MultiplySubtract,
                (13, true, true, false) => Float::Multiply,
                (14, false, false, false) => Float::Equal,
                (14, false, true, false) => Float::GreaterEqual,
                (14, false, true, true) => Float::Greater,
                (14, true, true, false) => Float::AbsoluteGreaterEqual,
                (14, true, true, true) => Float::AbsoluteGreater,
                (15, false, false, false) => Float::Max,
                (15, false, false, true) => Float::Min,
                (15, false, true, minimum) => {
                    return pairwise(Op::Float(if minimum { Float::Min } else { Float::Max }), 32);
                }
                (12, true, false, false) => Float::FusedMultiplyAdd,
                (12, true, false, true) => Float::FusedMultiplySubtract,
                (15, true, false, false) => Float::ReciprocalStep,
                (15, true, false, true) => Float::ReciprocalSquareRootStep,
                _ => return None,
            };
            return Some(Instruction::Lanes {
                op: Op::Float(float),
                bits: 32,
                d,
                n,
                m: Source::Register(m),
                count,
            });
        }
        _ => return None,
    };
    Some(Instruction::Lanes {
        op,
        bits,
        d,
        n,
        m: Source::Register(m),
        count,
    })
}

/// The 64 bits an 8-bit immediate expands to under `cmode` and `op`, or
/// None where that pair is unallocated.
fn expand_immediate(op: bool, cmode: u32, imm8: u64) -> Option<u64> {
    let words = |value: u64| value | value << 32;
    let halves = |value: u64| value * 0x0001_0001_0001_0001;
    Some(match cmode >> 1 {
        0..=3 => words(imm8 << (8 * (cmode >> 1))),
        4 | 5 => halves(imm8 << (8 * ((cmode >> 1) - 4))),
        6 if cmode & 1 == 0 => words(imm8 << 8 | 0xff),
        6 => words(imm8 << 16 | 0xffff),
        _ => match (cmode & 1, op) {
            (0, false) => imm8 * 0x0101_0101_0101_0101,
            (0, true) => (0..8)
                .filter(|bit| imm8 & (1 << bit) != 0)
                .fold(0, |value, bit| value | 0xff << (8 * bit)),
            (1, false) => words(super::super::float::expand_immediate(
                imm8 as u8,
                vlk_types::types::Precision::Single,
            )),
            _ => return None,
        },
    })
}

fn immediate(word: u32) -> Option<Instruction> {
    let (d, count) = (vd(word), count(word));
    if !paired(count, &[d]) {
        return None;
    }
    let imm8 = u64::from(((word >> 17) & 0x80) | ((word >> 12) & 0x70) | (word & 15));
    let cmode = (word >> 8) & 15;
    let op = word & (1 << 5) != 0;
    let value = expand_immediate(op, cmode, imm8)?;
    // Odd modes below 12 set or clear bits; the rest move the value or its
    // complement.
    let (kind, value) = match (op, cmode) {
        (false, 0..12) if cmode & 1 == 1 => (super::Immediate::Or, value),
        (true, 0..12) if cmode & 1 == 1 => (super::Immediate::Clear, !value),
        (true, 0..14) => (super::Immediate::Not, !value),
        _ => (super::Immediate::Move, value),
    };
    let element = match cmode {
        0..8 | 12 | 13 => ('i', 32),
        8..12 => ('i', 16),
        14 => ('i', if op { 64 } else { 8 }),
        _ => ('f', 32),
    };
    Some(Instruction::Immediate {
        kind,
        value,
        element,
        d,
        count,
    })
}

fn shift(word: u32, unsigned: bool) -> Option<Instruction> {
    let (d, m, count) = (vd(word), vm(word), count(word));
    let imm6 = ((word >> 16) & 63) as u8;
    let long = word & (1 << 7) != 0;
    let bits: u8 = match (long, imm6 >> 3) {
        (true, _) => 64,
        (false, 1) => 8,
        (false, 2 | 3) => 16,
        (false, _) => 32,
    };
    // A right shift counts down from twice the lane width, a left one up
    // from the width.
    let (right, left) = if long {
        (64 - imm6, imm6)
    } else {
        (2 * bits - imm6, imm6 - bits)
    };
    let shift = |op, amount| {
        paired(count, &[d, m]).then_some(Instruction::Shift {
            op,
            bits,
            amount,
            d,
            m,
            count,
        })
    };
    match (word >> 8) & 15 {
        a @ 0..=3 => shift(
            Shift::Right {
                signed: !unsigned,
                round: a & 2 != 0,
                accumulate: a & 1 != 0,
            },
            right,
        ),
        4 if unsigned => shift(Shift::InsertRight, right),
        5 if unsigned => shift(Shift::InsertLeft, left),
        5 => shift(Shift::Left, left),
        a @ (6 | 7) if unsigned || a == 7 => shift(
            Shift::SaturatingLeft(Saturation {
                signed: !unsigned || a == 6,
                unsigned,
            }),
            left,
        ),
        a @ (8 | 9) if !long && m % 2 == 0 => {
            let round = word & (1 << 6) != 0;
            let op = if a == 8 && !unsigned {
                Narrow::ShiftRight {
                    round,
                    amount: right,
                }
            } else {
                Narrow::Saturate {
                    lanes: Saturation {
                        signed: !unsigned || a == 8,
                        unsigned,
                    },
                    round,
                    amount: right,
                }
            };
            Some(Instruction::Narrow {
                op,
                bits,
                d,
                n: m,
                m,
            })
        }
        10 if !long && word & (1 << 6) == 0 && d % 2 == 0 => Some(Instruction::ShiftLong {
            bits,
            signed: !unsigned,
            amount: left,
            d,
            m,
        }),
        a @ (14 | 15) if !long && bits == 32 => {
            let op = if a == 14 {
                Unary::ToFloat {
                    signed: !unsigned,
                    fraction: right,
                }
            } else {
                Unary::ToInteger {
                    signed: !unsigned,
                    fraction: right,
                }
            };
            paired(count, &[d, m]).then_some(Instruction::Unary {
                op,
                bits,
                d,
                m,
                count,
            })
        }
        _ => None,
    }
}

fn different_lengths(word: u32, unsigned: bool) -> Option<Instruction> {
    let (d, n, m) = (vd(word), vn(word), vm(word));
    let bits = 8u8 << ((word >> 20) & 3);
    let long = |op, wide: bool| {
        (d % 2 == 0 && (!wide || n % 2 == 0)).then_some(Instruction::Long {
            op,
            bits,
            signed: !unsigned,
            d,
            n,
            m: Source::Register(m),
            wide,
        })
    };
    match (word >> 8) & 15 {
        a @ 0..=3 => long(
            if a & 2 == 0 {
                Long::Add
            } else {
                Long::Subtract
            },
            a & 1 != 0,
        ),
        a @ (4 | 6) => (n % 2 == 0 && m % 2 == 0).then_some(Instruction::Narrow {
            op: Narrow::High {
                subtract: a == 6,
                round: unsigned,
            },
            bits,
            d,
            n,
            m,
        }),
        a @ (5 | 7) => long(Long::AbsoluteDifference { accumulate: a == 5 }, false),
        8 => long(Long::MultiplyAdd, false),
        10 => long(Long::MultiplySubtract, false),
        12 => long(Long::Multiply, false),
        9 | 11 | 13 if !unsigned && bits != 8 => long(
            match (word >> 8) & 15 {
                9 => Long::DoublingMultiplyAdd,
                11 => Long::DoublingMultiplySubtract,
                _ => Long::DoublingMultiply,
            },
            false,
        ),
        14 if !unsigned && bits == 8 => (d % 2 == 0).then_some(Instruction::Long {
            op: Long::PolynomialMultiply,
            bits,
            signed: false,
            d,
            n,
            m: Source::Register(m),
            wide: false,
        }),
        _ => None,
    }
}

fn by_scalar(word: u32, unsigned: bool) -> Option<Instruction> {
    let size = (word >> 20) & 3;
    if size == 0 {
        return None;
    }
    let bits = 8u8 << size;
    let (d, n) = (vd(word), vn(word));
    let lane = if size == 1 {
        Scalar {
            register: (word & 7) as u8,
            index: (((word >> 4) & 2) | ((word >> 3) & 1)) as u8,
        }
    } else {
        Scalar {
            register: (word & 15) as u8,
            index: ((word >> 5) & 1) as u8,
        }
    };
    let long = |op| {
        (d % 2 == 0).then_some(Instruction::Long {
            op,
            bits,
            signed: !unsigned,
            d,
            n,
            m: Source::Scalar(lane),
            wide: false,
        })
    };
    let a = (word >> 8) & 15;
    let op = match a {
        0 => Op::MultiplyAdd,
        4 => Op::MultiplySubtract,
        8 => Op::Lane(LaneOp::Mul),
        1 => Op::Float(Float::MultiplyAdd),
        5 => Op::Float(Float::MultiplySubtract),
        9 => Op::Float(Float::Multiply),
        2 => return long(Long::MultiplyAdd),
        6 => return long(Long::MultiplySubtract),
        10 => return long(Long::Multiply),
        3 if !unsigned => return long(Long::DoublingMultiplyAdd),
        7 if !unsigned => return long(Long::DoublingMultiplySubtract),
        11 if !unsigned => return long(Long::DoublingMultiply),
        12 | 13 => Op::DoublingMultiplyHigh { round: a == 13 },
        _ => return None,
    };
    // Here the bit that elsewhere tells unsigned lanes from signed ones
    // chooses Q registers.
    let count = if unsigned { 2 } else { 1 };
    (paired(count, &[d, n]) && (!matches!(op, Op::Float(_)) || bits == 32)).then_some(
        Instruction::Lanes {
            op,
            bits,
            d,
            n,
            m: Source::Scalar(lane),
            count,
        },
    )
}

fn miscellaneous(word: u32) -> Option<Instruction> {
    let size = (word >> 18) & 3;
    let bits = 8u8 << size;
    let (d, m, count) = (vd(word), vm(word), count(word));
    let opcode = (word >> 7) & 15;
    let unary = |op| {
        paired(count, &[d, m]).then_some(Instruction::Unary {
            op,
            bits,
            d,
            m,
            count,
        })
    };
    let narrow = size != 3;
    match (word >> 16) & 3 {
        0 => match opcode {
            0..=2 => {
                let region = 64 >> opcode;
                if bits >= region {
                    return None;
                }
                unary(Unary::Reverse { region })
            }
            4 | 5 | 12 | 13 if narrow => unary(Unary::PairwiseAdd {
                signed: opcode & 1 == 0,
                accumulate: opcode >= 12,
            }),
            8 if narrow => unary(Unary::CountLeadingSigns),
            9 if narrow => unary(Unary::CountLeadingZeros),
            10 if size == 0 => unary(Unary::PopCount),
            11 if size == 0 => unary(Unary::Not),
            14 if narrow => unary(Unary::SaturatingAbsolute),
            15 if narrow => unary(Unary::SaturatingNegate),
            _ => None,
        },
        1 => {
            let float = opcode & 8 != 0;
            if (float && size != 2) || !narrow {
                return None;
            }
            let compare = |compare| {
                if float {
                    Unary::FloatCompare(compare)
                } else {
                    Unary::Compare(compare)
                }
            };
            unary(match opcode & 7 {
                0 => compare(Compare::Greater),
                1 => compare(Compare::GreaterEqual),
                2 => compare(Compare::Equal),
                3 => compare(Compare::LessEqual),
                4 => compare(Compare::Less),
                6 if float => Unary::FloatAbsolute,
                6 => Unary::Absolute,
                7 if float => Unary::FloatNegate,
                7 => Unary::Negate,
                _ => return None,
            })
        }
        2 => {
            let permute = |op| {
                (paired(count, &[d, m]) && (d != m || matches!(op, Permute::Swap))).then_some(
                    Instruction::Permute {
                        op,
                        bits,
                        d,
                        m,
                        count,
                    },
                )
            };
            match opcode {
                0 if size == 0 => permute(Permute::Swap),
                1 if narrow => permute(Permute::Transpose),
                2 | 3 if narrow && (count == 2 || size != 2) => permute(if opcode == 2 {
                    Permute::Unzip
                } else {
                    Permute::Zip
                }),
                4 | 5 if narrow && m % 2 == 0 => Some(Instruction::Narrow {
                    op: match (word >> 6) & 3 {
                        0 => Narrow::Truncate,
                        kind => Narrow::Saturate {
                            lanes: Saturation {
                                signed: kind != 3,
                                unsigned: kind != 2,
                            },
                            round: false,
                            amount: 0,
                        },
                    },
                    bits,
                    d,
                    n: m,
                    m,
                }),
                6 if narrow && word & (1 << 6) == 0 && d % 2 == 0 => Some(Instruction::ShiftLong {
                    bits,
                    signed: false,
                    amount: bits,
                    d,
                    m,
                }),
                12 | 14 if size == 1 && word & (1 << 6) == 0 => {
                    let to_half = opcode == 12;
                    (if to_half { m } else { d } % 2 == 0).then_some(Instruction::HalfConvert {
                        to_half,
                        d,
                        m,
                    })
                }
                _ => None,
            }
        }
        _ => {
            if size != 2 {
                return None;
            }
            if (word >> 9) & 3 == 2 {
                return unary(Unary::Estimate {
                    square_root: word & (1 << 7) != 0,
                    float: word & (1 << 8) != 0,
                });
            }
            if (word >> 9) & 3 != 3 {
                return None;
            }
            let signed = word & (1 << 7) == 0;
            unary(if word & (1 << 8) == 0 {
                Unary::ToFloat {
                    signed,
                    fraction: 0,
                }
            } else {
                Unary::ToInteger {
                    signed,
                    fraction: 0,
                }
            })
        }
    }
}

/// The element size and index that the two opc fields of a move between a
/// general register and a lane give.
fn lane_field(word: u32) -> Option<(u8, u8)> {
    let opc = ((word >> 19) & 0xc) | ((word >> 5) & 3);
    Some(if opc & 8 != 0 {
        (8, (opc & 7) as u8)
    } else if opc & 1 != 0 {
        (16, (opc >> 1) as u8 & 3)
    } else if opc & 2 == 0 {
        (32, (opc >> 2) as u8 & 1)
    } else {
        return None;
    })
}

fn transfer(word: u32) -> Option<Instruction> {
    let core = ((word >> 12) & 15) as u8;
    if (word >> 8) & 15 != 0b1011 || word & 15 != 0 || core == 15 {
        return None;
    }
    let register = vn(word);
    if word & 0x0f90_0f1f == 0x0e00_0b10 {
        let (bits, index) = lane_field(word)?;
        return Some(Instruction::ToLane {
            bits,
            lane: Scalar { register, index },
            core,
        });
    }
    if word & 0x0f10_0f1f == 0x0e10_0b10 {
        let (bits, index) = lane_field(word)?;
        let unsigned = word & (1 << 23) != 0;
        return (!unsigned || bits < 32).then_some(Instruction::FromLane {
            bits,
            signed: !unsigned,
            lane: Scalar { register, index },
            core,
        });
    }
    if word & 0x0f90_0f5f == 0x0e80_0b10 {
        let bits = match ((word >> 21) & 2) | ((word >> 5) & 1) {
            0 => 32,
            1 => 16,
            2 => 8,
            _ => return None,
        };
        let count = if word & (1 << 21) == 0 { 1 } else { 2 };
        return paired(count, &[register]).then_some(Instruction::DuplicateCore {
            bits,
            d: register,
            count,
            core,
        });
    }
    None
}

fn structures(word: u32) -> Option<Instruction> {
    let load = word & (1 << 21) != 0;
    let first = vd(word);
    let base = ((word >> 16) & 15) as u8;
    let writeback = match word & 15 {
        15 => Writeback::None,
        13 => Writeback::Transfer,
        register => Writeback::Register(register as u8),
    };
    if base == 15 {
        return None;
    }
    let (access, structures, registers, spacing, size, align) = if word & (1 << 23) == 0 {
        let size = (word >> 6) & 3;
        let align = (word >> 4) & 3;
        let narrow = size != 3;
        let (structures, registers, spacing) = match (word >> 8) & 15 {
            0b0111 if align & 2 == 0 => (1, 1, 1),
            0b1010 if align != 3 => (1, 2, 1),
            0b0110 if align & 2 == 0 => (1, 3, 1),
            0b0010 => (1, 4, 1),
            kind @ (0b1000 | 0b1001) if narrow && align != 3 => (2, 1, kind - 7),
            0b0011 if narrow => (2, 2, 2),
            kind @ (0b0100 | 0b0101) if narrow && align & 2 == 0 => (3, 1, kind - 3),
            kind @ (0b0000 | 0b0001) if narrow => (4, 1, kind + 1),
            _ => return None,
        };
        let align = if align == 0 { 0 } else { 32 << align };
        (
            Access::Multiple,
            structures,
            registers,
            spacing,
            size,
            align,
        )
    } else if (word >> 10) & 3 != 3 {
        let size = (word >> 10) & 3;
        let structures = ((word >> 8) & 3) + 1;
        let index_align = (word >> 4) & 15;
        let index = index_align >> (size + 1);
        // The bits below the index give the alignment and, from the second
        // structure size up, the spacing; those left over must be clear.
        let spacing = 1 + match (structures, size) {
            (1, 0) if index_align & 1 == 0 => 0,
            (1, 1) if index_align & 2 == 0 => 0,
            (1, 2) if matches!(index_align & 7, 0 | 3) => 0,
            (2, 0) | (4, 0) => 0,
            (3, 0) if index_align & 1 == 0 => 0,
            (2 | 4, 1) => (index_align >> 1) & 1,
            (3, 1) if index_align & 1 == 0 => (index_align >> 1) & 1,
            (2, 2) if index_align & 2 == 0 => (index_align >> 2) & 1,
            (3, 2) if index_align & 3 == 0 => (index_align >> 2) & 1,
            (4, 2) if index_align & 3 != 3 => (index_align >> 2) & 1,
            _ => return None,
        };
        let align = match (structures, size) {
            (1, 1) if index_align & 1 != 0 => 16,
            (1, 2) if index_align & 3 != 0 => 32,
            (2, _) if index_align & 1 != 0 => 16 << size,
            (4, 0 | 1) if index_align & 1 != 0 => 32 << size,
            (4, 2) if index_align & 3 != 0 => 32 << (index_align & 3),
            _ => 0,
        };
        (
            Access::Lane(index as u8),
            structures,
            1,
            spacing,
            size,
            align,
        )
    } else {
        let size = (word >> 6) & 3;
        let structures = ((word >> 8) & 3) + 1;
        let (t, a) = ((word >> 5) & 1, word & (1 << 4) != 0);
        let (registers, spacing, size) = match (structures, size) {
            (1, 0) if !a => (t + 1, 1, 0),
            (1, 1 | 2) => (t + 1, 1, size),
            (2, 0..3) => (1, t + 1, size),
            (3, 0..3) if !a => (1, t + 1, size),
            (4, 0..3) => (1, t + 1, size),
            (4, 3) if a => (1, t + 1, 2),
            _ => return None,
        };
        if !load {
            return None;
        }
        let align = match (structures, (word >> 6) & 3) {
            _ if !a => 0,
            (4, 2) => 64,
            (4, 3) => 128,
            (_, size) => (8 << size) * structures,
        };
        (
            Access::AllLanes,
            structures,
            registers,
            spacing,
            size,
            align,
        )
    };
    if u32::from(first) + (structures - 1) * spacing + registers > 32 {
        return None;
    }
    Some(Instruction::Structures(Structures {
        access,
        load,
        structures: structures as u8,
        registers: registers as u8,
        spacing: spacing as u8,
        bits: 8 << size,
        first,
        base,
        align: align as u16,
        writeback,
    }))
}
