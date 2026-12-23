//! Decoding of the MIPS32 and MIPS64 integer and floating-point
//! instructions of releases 2 and 6. Every instruction is one word; the
//! other coprocessors' instructions decode as `Other`, which the lifter does
//! not model. The doubleword instructions decode only for MIPS64.

mod release6;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Alu {
    Add,
    Sub,
    And,
    Or,
    Xor,
    Nor,
    Less,
    LessUnsigned,
    ShiftLeft,
    ShiftRight,
    ShiftRightArithmetic,
    Rotate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Branch {
    Equal,
    NotEqual,
    /// The four that compare `rs` with zero.
    LessEqualZero,
    GreaterZero,
    LessZero,
    GreaterEqualZero,
}

/// How a compact branch compares `rs` with `rt`; register 0 reads as
/// zero. The overflow tests ask whether the sum of the two overflows a word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compare {
    Equal,
    NotEqual,
    Less,
    GreaterEqual,
    LessEqual,
    Greater,
    Below,
    AboveEqual,
    Overflow,
    NoOverflow,
}

/// What a release 6 float selection tests: bit 0 of `fd`, choosing `ft`
/// when it is set and `fs` when not; or bit 0 of `ft`, choosing `fs` when
/// it is clear (or set) and zero otherwise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatChoice {
    Bit,
    Zero,
    NotZero,
}

/// The smaller or larger of two floats, or of their magnitudes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Extreme {
    Min,
    Max,
    MinMagnitude,
    MaxMagnitude,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Trap {
    GreaterEqual,
    GreaterEqualUnsigned,
    Less,
    LessUnsigned,
    Equal,
    NotEqual,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    Abs,
    Move,
    Negate,
    Reciprocal,
    ReciprocalSquareRoot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hint {
    Prefetch,
    PrefetchIndexed,
    SynchronizeInstructions,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rounding {
    Nearest,
    Zero,
    Up,
    Down,
    /// As the control register says when the instruction runs.
    Current,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatFormat {
    Single,
    Double,
    Word,
    Long,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatTest {
    /// The general register `rt` is zero, or is not.
    Zero,
    NotZero,
    /// A condition flag is set, or is clear.
    Flag {
        set: bool,
        flag: u8,
    },
}

/// What an instruction does. Register fields are `rs`, `rt` and `rd` as
/// the encoding names them; `imm` is the immediate, already extended, or
/// the shift amount or bit position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    /// `rd = rs op rt`; a shift by a register is `rd = rt op rs`.
    Register(Alu),
    /// `rt = rs op imm`
    Immediate(Alu),
    /// `rd = rt op imm`, a shift by a constant.
    Shift(Alu),
    /// The doubleword forms: an addition, subtraction or shift by a
    /// register, `rt = rs + imm`, and a shift by a constant up to 63.
    DoubleRegister(Alu),
    DoubleImmediate,
    DoubleShift(Alu),
    /// `rt = imm << 16`
    Lui,
    /// The product of `rs` and `rt`, twice as wide, to HI and LO.
    Multiply {
        signed: bool,
        double: bool,
    },
    /// The product added to, or taken from, HI and LO.
    MultiplyAdd {
        signed: bool,
        subtract: bool,
    },
    /// The quotient of `rs` by `rt` to LO and the remainder to HI.
    Divide {
        signed: bool,
        double: bool,
    },
    /// `rd = rs * rt`, the low 32 bits.
    MultiplyLow,
    MoveFromHi,
    MoveFromLo,
    MoveToHi,
    MoveToLo,
    /// `rd = rs` when `rt` is zero, or when it is not.
    MoveIfZero,
    MoveIfNotZero,
    CountLeading {
        ones: bool,
        double: bool,
    },
    /// `rt` = the `size` bits of `rs` from bit `imm`.
    Extract {
        size: u8,
        double: bool,
    },
    /// The low `size` bits of `rs` into `rt` at bit `imm`.
    Insert {
        size: u8,
        double: bool,
    },
    SignExtendByte,
    SignExtendHalf,
    /// The two bytes of each half of `rt` swapped, to `rd`.
    SwapBytesInHalves {
        double: bool,
    },
    /// The halves of the doubleword `rt` in the opposite order, to `rd`.
    SwapHalves,
    Load {
        bytes: u8,
        signed: bool,
    },
    Store {
        bytes: u8,
    },
    /// The unaligned accesses: the left or right part of a word, or of a
    /// doubleword.
    LoadLeft {
        double: bool,
    },
    LoadRight {
        double: bool,
    },
    StoreLeft {
        double: bool,
    },
    StoreRight {
        double: bool,
    },
    LoadLinked {
        double: bool,
    },
    StoreConditional {
        double: bool,
    },
    /// A jump to `imm`, an address in the 256 MB region of the delay slot.
    Jump {
        link: bool,
    },
    /// A jump to the address in `rs`; a link goes to `rd`.
    JumpRegister {
        link: bool,
    },
    /// A branch by `imm` from the delay slot. `likely` skips the delay
    /// slot when the branch is not taken; `link` sets `ra`.
    Branch {
        test: Branch,
        likely: bool,
        link: bool,
    },
    Syscall,
    Break,
    /// A trap when the comparison of `rs` with `rt`, or with `imm`, holds.
    Trap {
        test: Trap,
        immediate: bool,
    },
    Sync,
    /// A hardware register read to `rt`; `rd` names it.
    ReadHardware,
    /// The float instructions name `ft` in `rt` and `fs` in `rd`; `imm` is
    /// the destination `fd` where there is one. `fd = fs op ft`.
    FloatArithmetic {
        op: FloatOp,
        double: bool,
    },
    /// `fd` = the word `fs` rounds to.
    FloatToWord {
        rounding: Rounding,
        double: bool,
    },
    /// `fd` = the doubleword `fs` rounds to.
    FloatToLong {
        rounding: Rounding,
        double: bool,
    },
    /// `fd = fs`, converted to a single or a double.
    FloatConvert {
        from: FloatFormat,
        double: bool,
    },
    /// Sets a condition flag to whether `fs` and `ft` compare as the
    /// condition asks: bit 0 for unordered, bit 1 for equal, bit 2 for
    /// less. Bit 3 only asks for a signal on a quiet NaN.
    FloatCompare {
        condition: u8,
        double: bool,
        flag: u8,
    },
    /// `fd = fs` when the test holds.
    FloatSelect {
        test: FloatTest,
        double: bool,
    },
    /// `rd = rs` when a condition flag is set, or is clear.
    SelectOnFlag {
        set: bool,
        flag: u8,
    },
    /// A branch on a condition flag.
    FloatBranch {
        set: bool,
        likely: bool,
        flag: u8,
    },
    /// The low or high word of `fs` to or from the general register `rt`.
    FloatTransfer {
        to_float: bool,
        high: bool,
    },
    /// The whole of `fs` to or from `rt`.
    DoubleTransfer {
        to_float: bool,
    },
    /// The float control register `rd` to or from `rt`.
    FloatControl {
        write: bool,
    },
    /// `ft` loaded from or stored to `imm(rs)`.
    FloatLoad {
        double: bool,
    },
    FloatStore {
        double: bool,
    },
    /// `fd` loaded from, or `fs` stored to, the sum of `rs` and `rt`.
    FloatLoadIndexed {
        double: bool,
    },
    FloatStoreIndexed {
        double: bool,
    },
    /// `fd = fs * ft + fr`, with `fr` in `rs`; the addend taken away, or
    /// the whole negated. The product is rounded before the sum.
    FloatMultiplyAdd {
        subtract: bool,
        negate: bool,
        double: bool,
    },
    /// Release 6. A branch by `imm` from the next instruction, with no
    /// delay slot, when `rs` and `rt` compare as asked; `link` sets `ra`
    /// to the next instruction whether or not the branch is taken.
    CompactBranch {
        compare: Compare,
        link: bool,
    },
    /// `bc` and `balc`: always by `imm` from the next instruction.
    CompactJump {
        link: bool,
    },
    /// `jic` and `jialc`: to `rt` plus `imm`, with no delay slot.
    JumpIndexed {
        link: bool,
    },
    /// `rt` = the address of the instruction plus `imm`, its low 16 bits
    /// cleared when `aligned`.
    AddPc {
        aligned: bool,
    },
    /// `rt` loaded from the address of the instruction plus `imm`; a
    /// doubleword from that of its doubleword.
    LoadPc {
        bytes: u8,
        signed: bool,
    },
    /// `rt = rs + (imm << shift)`: a word for `aui`, a doubleword for
    /// `daui`, `dahi` and `dati`, which last two name `rs` in `rt` too.
    AddUpper {
        shift: u8,
        double: bool,
    },
    /// `rd = (rs << imm) + rt`
    ShiftAdd {
        double: bool,
    },
    /// `rd = rs` when `rt` is zero (or is not), and zero otherwise.
    SelectZero {
        zero: bool,
    },
    /// `rd` = the low or high half of the product of `rs` and `rt`.
    Product {
        high: bool,
        signed: bool,
        double: bool,
    },
    /// `rd` = the quotient of `rs` by `rt`, or the remainder.
    Quotient {
        remainder: bool,
        signed: bool,
        double: bool,
    },
    /// `rd` = `rt` shifted up by `imm` bytes, the bytes it leaves filled
    /// from the top of `rs`.
    Align {
        double: bool,
    },
    /// The bits of each byte of `rt` reversed, to `rd`.
    BitSwap {
        double: bool,
    },
    /// `fd` = all ones when `fs` and `ft` compare as the condition asks
    /// and zero otherwise: bits 0 to 2 as for `FloatCompare`, bit 3 only
    /// asks for a signal on a quiet NaN, and bit 4 negates the test.
    FloatCompareMask {
        condition: u8,
        double: bool,
    },
    /// A branch, with a delay slot, on bit 0 of the float register `rt`.
    FloatBitBranch {
        set: bool,
    },
    FloatChoose {
        choice: FloatChoice,
        double: bool,
    },
    /// `fd = fd + fs * ft`, or `fd - fs * ft`, rounded once.
    FloatFused {
        subtract: bool,
        double: bool,
    },
    FloatExtreme {
        extreme: Extreme,
        double: bool,
    },
    /// `fd` = `fs` rounded to an integral value as the control register
    /// says.
    FloatRound {
        double: bool,
    },
    /// `fd` = the class of `fs` as a mask: signaling and quiet NaN, then
    /// infinity, normal, subnormal and zero, negative and then positive.
    FloatClass {
        double: bool,
    },
    /// An instruction for the caches alone.
    Hint(Hint),
    /// A word that does not decode, such as another coprocessor's.
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Instruction {
    pub op: Op,
    pub rs: u8,
    pub rt: u8,
    pub rd: u8,
    pub imm: i64,
    /// The word itself, for the text of what is not modelled.
    pub word: u32,
    /// Whether the instruction runs on MIPS64, whose registers hold 64
    /// bits.
    pub wide: bool,
}

impl Instruction {
    /// A word that does not decode.
    pub(crate) fn unknown(word: u32, wide: bool) -> Self {
        Self {
            op: Op::Unknown,
            rs: 0,
            rt: 0,
            rd: 0,
            imm: 0,
            word,
            wide,
        }
    }

    /// Whether the instruction after this one runs before control leaves.
    pub(crate) fn has_delay_slot(&self) -> bool {
        matches!(
            self.op,
            Op::Jump { .. }
                | Op::JumpRegister { .. }
                | Op::Branch { .. }
                | Op::FloatBranch { .. }
                | Op::FloatBitBranch { .. }
        )
    }

    /// Whether this is a trap that compares a register with itself and so
    /// always happens.
    pub(crate) fn always_traps(&self) -> bool {
        self.rs == self.rt
            && matches!(
                self.op,
                Op::Trap {
                    test: Trap::Equal | Trap::GreaterEqual | Trap::GreaterEqualUnsigned,
                    immediate: false,
                }
            )
    }
}

/// How code is read: its words stored most significant byte first, as
/// MIPS64, and as release 6.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Variant {
    pub big: bool,
    pub wide: bool,
    pub r6: bool,
}

impl Variant {
    pub fn of(image: &vlk_loader::loader::Image) -> Self {
        Self {
            big: image.byte_order() == Some(object::Endianness::Big),
            wide: image.isa == vlk_base::target::Isa::Mips64,
            r6: image.mips_r6,
        }
    }
}

/// Decodes one word of code read as `variant` says.
pub fn decode(bytes: &[u8], variant: Variant) -> Option<Instruction> {
    let word = crate::lift::word(*bytes.first_chunk()?, variant.big);
    if variant.r6 {
        release6::decode_word(word, variant.wide)
    } else {
        decode_word(word, variant.wide)
    }
}

/// The fields of a word that most formats have.
#[derive(Clone, Copy)]
struct Fields {
    word: u32,
    wide: bool,
    rs: u8,
    rt: u8,
    rd: u8,
    amount: u32,
    function: u32,
    /// The low half, sign-extended.
    signed: i64,
}

impl Fields {
    fn of(word: u32, wide: bool) -> Self {
        let register = |low: u32| (word >> low & 31) as u8;
        Self {
            word,
            wide,
            rs: register(21),
            rt: register(16),
            rd: register(11),
            amount: word >> 6 & 31,
            function: word & 63,
            signed: i64::from(word as u16 as i16),
        }
    }

    fn make(&self, op: Op, imm: i64) -> Instruction {
        Instruction {
            op,
            rs: self.rs,
            rt: self.rt,
            rd: self.rd,
            imm,
            word: self.word,
            wide: self.wide,
        }
    }
}

pub(crate) fn decode_word(word: u32, wide: bool) -> Option<Instruction> {
    let fields = Fields::of(word, wide);
    let Fields {
        rs,
        rt,
        rd,
        amount,
        function,
        signed,
        ..
    } = fields;
    let make = |op, imm| fields.make(op, imm);
    let unsigned = i64::from(word as u16);
    let branch =
        |test, likely, link| make(Op::Branch { test, likely, link }, signed.wrapping_mul(4));
    let load = |bytes, signed_load| {
        make(
            Op::Load {
                bytes,
                signed: signed_load,
            },
            signed,
        )
    };
    Some(match word >> 26 {
        0 => match function {
            0 if rs == 0 => make(Op::Shift(Alu::ShiftLeft), i64::from(amount)),
            1 if amount == 0 && rt & 2 == 0 => make(
                Op::SelectOnFlag {
                    set: rt & 1 == 1,
                    flag: rt >> 2,
                },
                0,
            ),
            2 if rs == 0 => make(Op::Shift(Alu::ShiftRight), i64::from(amount)),
            2 if rs == 1 => make(Op::Shift(Alu::Rotate), i64::from(amount)),
            3 if rs == 0 => make(Op::Shift(Alu::ShiftRightArithmetic), i64::from(amount)),
            4 if amount == 0 => make(Op::Register(Alu::ShiftLeft), 0),
            6 if amount == 0 => make(Op::Register(Alu::ShiftRight), 0),
            6 if amount == 1 => make(Op::Register(Alu::Rotate), 0),
            7 if amount == 0 => make(Op::Register(Alu::ShiftRightArithmetic), 0),
            // The hint field is empty or asks for a hazard barrier.
            8 if rt == 0 && rd == 0 && matches!(amount, 0 | 16) => {
                make(Op::JumpRegister { link: false }, 0)
            }
            // A link register that is the target's own is not defined.
            9 if rt == 0 && (rd != rs || rd == 0) && matches!(amount, 0 | 16) => {
                make(Op::JumpRegister { link: rd != 0 }, 0)
            }
            10 if amount == 0 => make(Op::MoveIfZero, 0),
            11 if amount == 0 => make(Op::MoveIfNotZero, 0),
            12 => make(Op::Syscall, i64::from(word >> 6 & 0xf_ffff)),
            13 => make(Op::Break, i64::from(word >> 6 & 0xf_ffff)),
            15 => make(Op::Sync, i64::from(amount)),
            16 if rs == 0 && rt == 0 && amount == 0 => make(Op::MoveFromHi, 0),
            17 if rt == 0 && rd == 0 && amount == 0 => make(Op::MoveToHi, 0),
            18 if rs == 0 && rt == 0 && amount == 0 => make(Op::MoveFromLo, 0),
            19 if rt == 0 && rd == 0 && amount == 0 => make(Op::MoveToLo, 0),
            32 | 33 if amount == 0 => make(Op::Register(Alu::Add), i64::from(function & 1)),
            34 | 35 if amount == 0 => make(Op::Register(Alu::Sub), i64::from(function & 1)),
            36 if amount == 0 => make(Op::Register(Alu::And), 0),
            37 if amount == 0 => make(Op::Register(Alu::Or), 0),
            38 if amount == 0 => make(Op::Register(Alu::Xor), 0),
            39 if amount == 0 => make(Op::Register(Alu::Nor), 0),
            42 if amount == 0 => make(Op::Register(Alu::Less), 0),
            43 if amount == 0 => make(Op::Register(Alu::LessUnsigned), 0),
            20 if wide && amount == 0 => make(Op::DoubleRegister(Alu::ShiftLeft), 0),
            22 if wide && amount == 0 => make(Op::DoubleRegister(Alu::ShiftRight), 0),
            22 if wide && amount == 1 => make(Op::DoubleRegister(Alu::Rotate), 0),
            23 if wide && amount == 0 => make(Op::DoubleRegister(Alu::ShiftRightArithmetic), 0),
            24 | 25 | 28 | 29 if rd == 0 && amount == 0 && (wide || function < 28) => make(
                Op::Multiply {
                    signed: function & 1 == 0,
                    double: function >= 28,
                },
                0,
            ),
            26 | 27 | 30 | 31 if rd == 0 && amount == 0 && (wide || function < 28) => make(
                Op::Divide {
                    signed: function & 1 == 0,
                    double: function >= 28,
                },
                0,
            ),
            44 | 45 if wide && amount == 0 => {
                make(Op::DoubleRegister(Alu::Add), i64::from(function & 1))
            }
            46 | 47 if wide && amount == 0 => {
                make(Op::DoubleRegister(Alu::Sub), i64::from(function & 1))
            }
            // The 32 forms shift by 32 more.
            56 | 60 if wide && rs == 0 => make(
                Op::DoubleShift(Alu::ShiftLeft),
                i64::from(amount + (function & 4) * 8),
            ),
            58 | 62 if wide && rs == 0 => make(
                Op::DoubleShift(Alu::ShiftRight),
                i64::from(amount + (function & 4) * 8),
            ),
            58 | 62 if wide && rs == 1 => make(
                Op::DoubleShift(Alu::Rotate),
                i64::from(amount + (function & 4) * 8),
            ),
            59 | 63 if wide && rs == 0 => make(
                Op::DoubleShift(Alu::ShiftRightArithmetic),
                i64::from(amount + (function & 4) * 8),
            ),
            48..=52 | 54 => {
                let test = match function {
                    48 => Trap::GreaterEqual,
                    49 => Trap::GreaterEqualUnsigned,
                    50 => Trap::Less,
                    51 => Trap::LessUnsigned,
                    52 => Trap::Equal,
                    _ => Trap::NotEqual,
                };
                make(
                    Op::Trap {
                        test,
                        immediate: false,
                    },
                    i64::from(word >> 6 & 0x3ff),
                )
            }
            _ => return None,
        },
        1 => match rt {
            0 => branch(Branch::LessZero, false, false),
            1 => branch(Branch::GreaterEqualZero, false, false),
            2 => branch(Branch::LessZero, true, false),
            3 => branch(Branch::GreaterEqualZero, true, false),
            16 => branch(Branch::LessZero, false, true),
            17 => branch(Branch::GreaterEqualZero, false, true),
            18 => branch(Branch::LessZero, true, true),
            19 => branch(Branch::GreaterEqualZero, true, true),
            31 => make(Op::Hint(Hint::SynchronizeInstructions), signed),
            8..=12 | 14 => {
                let test = match rt {
                    8 => Trap::GreaterEqual,
                    9 => Trap::GreaterEqualUnsigned,
                    10 => Trap::Less,
                    11 => Trap::LessUnsigned,
                    12 => Trap::Equal,
                    _ => Trap::NotEqual,
                };
                make(
                    Op::Trap {
                        test,
                        immediate: true,
                    },
                    signed,
                )
            }
            _ => return None,
        },
        2 | 3 => make(
            Op::Jump {
                link: word >> 26 == 3,
            },
            i64::from(word & 0x03ff_ffff) << 2,
        ),
        4 => branch(Branch::Equal, false, false),
        5 => branch(Branch::NotEqual, false, false),
        6 if rt == 0 => branch(Branch::LessEqualZero, false, false),
        7 if rt == 0 => branch(Branch::GreaterZero, false, false),
        20 => branch(Branch::Equal, true, false),
        21 => branch(Branch::NotEqual, true, false),
        22 if rt == 0 => branch(Branch::LessEqualZero, true, false),
        23 if rt == 0 => branch(Branch::GreaterZero, true, false),
        8 | 9 => make(Op::Immediate(Alu::Add), signed),
        10 => make(Op::Immediate(Alu::Less), signed),
        11 => make(Op::Immediate(Alu::LessUnsigned), signed),
        12 => make(Op::Immediate(Alu::And), unsigned),
        13 => make(Op::Immediate(Alu::Or), unsigned),
        14 => make(Op::Immediate(Alu::Xor), unsigned),
        15 if rs == 0 => make(Op::Lui, unsigned << 16),
        24 | 25 if wide => make(Op::DoubleImmediate, signed),
        28 => match function {
            0 if rd == 0 && amount == 0 => make(
                Op::MultiplyAdd {
                    signed: true,
                    subtract: false,
                },
                0,
            ),
            1 if rd == 0 && amount == 0 => make(
                Op::MultiplyAdd {
                    signed: false,
                    subtract: false,
                },
                0,
            ),
            2 if amount == 0 => make(Op::MultiplyLow, 0),
            4 if rd == 0 && amount == 0 => make(
                Op::MultiplyAdd {
                    signed: true,
                    subtract: true,
                },
                0,
            ),
            5 if rd == 0 && amount == 0 => make(
                Op::MultiplyAdd {
                    signed: false,
                    subtract: true,
                },
                0,
            ),
            // The destination is written in both fields.
            32 | 33 | 36 | 37 if amount == 0 && rt == rd && (wide || function < 36) => make(
                Op::CountLeading {
                    ones: function & 1 == 1,
                    double: function >= 36,
                },
                0,
            ),
            _ => return None,
        },
        31 => match function {
            // The size less one is in `rd`; for an insertion `rd` holds the
            // highest bit, so the size is that less the position, plus one.
            0 => make(
                Op::Extract {
                    size: rd + 1,
                    double: false,
                },
                i64::from(amount),
            ),
            4 if u32::from(rd) >= amount => make(
                Op::Insert {
                    size: rd + 1 - amount as u8,
                    double: false,
                },
                i64::from(amount),
            ),
            // dext, dextm and dextu: the size less one in `rd`, 32 more
            // for dextm, and the position 32 more for dextu.
            1..=3 if wide => {
                let size = u32::from(rd) + 1 + if function == 1 { 32 } else { 0 };
                let position = amount + if function == 2 { 32 } else { 0 };
                if position + size > 64 {
                    return None;
                }
                make(
                    Op::Extract {
                        size: size as u8,
                        double: true,
                    },
                    i64::from(position),
                )
            }
            // dins, dinsm and dinsu: the highest bit in `rd`, 32 more for
            // dinsm and dinsu, and the position 32 more for dinsu.
            5..=7 if wide => {
                let highest = u32::from(rd) + if function == 7 { 0 } else { 32 };
                let position = amount + if function == 6 { 32 } else { 0 };
                if highest < position {
                    return None;
                }
                make(
                    Op::Insert {
                        size: (highest + 1 - position) as u8,
                        double: true,
                    },
                    i64::from(position),
                )
            }
            36 if wide && rs == 0 && amount == 5 => make(Op::SwapHalves, 0),
            32 | 36 if rs == 0 && amount == 2 && (wide || function == 32) => make(
                Op::SwapBytesInHalves {
                    double: function == 36,
                },
                0,
            ),
            32 if rs == 0 && amount == 16 => make(Op::SignExtendByte, 0),
            32 if rs == 0 && amount == 24 => make(Op::SignExtendHalf, 0),
            59 if rs == 0 && amount == 0 => make(Op::ReadHardware, 0),
            _ => return None,
        },
        32 => load(1, true),
        33 => load(2, true),
        34 => make(Op::LoadLeft { double: false }, signed),
        // A word loaded to a 64-bit register is sign-extended.
        35 => load(4, wide),
        36 => load(1, false),
        37 => load(2, false),
        38 => make(Op::LoadRight { double: false }, signed),
        40 => make(Op::Store { bytes: 1 }, signed),
        41 => make(Op::Store { bytes: 2 }, signed),
        42 => make(Op::StoreLeft { double: false }, signed),
        43 => make(Op::Store { bytes: 4 }, signed),
        46 => make(Op::StoreRight { double: false }, signed),
        48 => make(Op::LoadLinked { double: false }, signed),
        51 => make(Op::Hint(Hint::Prefetch), signed),
        56 => make(Op::StoreConditional { double: false }, signed),
        26 if wide => make(Op::LoadLeft { double: true }, signed),
        27 if wide => make(Op::LoadRight { double: true }, signed),
        39 if wide => load(4, false),
        44 if wide => make(Op::StoreLeft { double: true }, signed),
        45 if wide => make(Op::StoreRight { double: true }, signed),
        52 if wide => make(Op::LoadLinked { double: true }, signed),
        55 if wide => load(8, false),
        60 if wide => make(Op::StoreConditional { double: true }, signed),
        63 if wide => make(Op::Store { bytes: 8 }, signed),
        17 => return float(&fields),
        19 => {
            let double = function & 1 == 1;
            let op = match function {
                0 | 1 if rd == 0 => Op::FloatLoadIndexed { double },
                8 | 9 if amount == 0 => Op::FloatStoreIndexed { double },
                32 | 33 | 40 | 41 | 48 | 49 | 56 | 57 => Op::FloatMultiplyAdd {
                    subtract: function & 8 != 0,
                    negate: function & 16 != 0,
                    double,
                },
                15 => Op::Hint(Hint::PrefetchIndexed),
                _ => return None,
            };
            make(op, i64::from(amount))
        }
        49 => make(Op::FloatLoad { double: false }, signed),
        53 => make(Op::FloatLoad { double: true }, signed),
        57 => make(Op::FloatStore { double: false }, signed),
        61 => make(Op::FloatStore { double: true }, signed),
        _ => return None,
    })
}

fn float(fields: &Fields) -> Option<Instruction> {
    let &Fields {
        word,
        wide,
        rs: format,
        rt: ft,
        function,
        signed,
        ..
    } = fields;
    let fd = i64::from(fields.amount);
    let make = |op, imm| fields.make(op, imm);
    let low = word & 0x7ff;
    let double = format == 17;
    Some(match format {
        0 | 3 | 4 | 7 if low == 0 => make(
            Op::FloatTransfer {
                to_float: format & 4 != 0,
                high: format & 3 == 3,
            },
            0,
        ),
        2 | 6 if low == 0 => make(Op::FloatControl { write: format == 6 }, 0),
        1 | 5 if wide && low == 0 => make(
            Op::DoubleTransfer {
                to_float: format == 5,
            },
            0,
        ),
        8 => make(
            Op::FloatBranch {
                set: ft & 1 == 1,
                likely: ft & 2 != 0,
                flag: ft >> 2,
            },
            signed.wrapping_mul(4),
        ),
        16 | 17 => {
            let arithmetic = |op| make(Op::FloatArithmetic { op, double }, fd);
            let to_word = |rounding| make(Op::FloatToWord { rounding, double }, fd);
            let to_long = |rounding| make(Op::FloatToLong { rounding, double }, fd);
            match function {
                0 => arithmetic(FloatOp::Add),
                1 => arithmetic(FloatOp::Sub),
                2 => arithmetic(FloatOp::Mul),
                3 => arithmetic(FloatOp::Div),
                4 if ft == 0 => arithmetic(FloatOp::Sqrt),
                5 if ft == 0 => arithmetic(FloatOp::Abs),
                6 if ft == 0 => arithmetic(FloatOp::Move),
                7 if ft == 0 => arithmetic(FloatOp::Negate),
                21 if ft == 0 => arithmetic(FloatOp::Reciprocal),
                22 if ft == 0 => arithmetic(FloatOp::ReciprocalSquareRoot),
                12 if ft == 0 => to_word(Rounding::Nearest),
                13 if ft == 0 => to_word(Rounding::Zero),
                14 if ft == 0 => to_word(Rounding::Up),
                15 if ft == 0 => to_word(Rounding::Down),
                36 if ft == 0 => to_word(Rounding::Current),
                8 if ft == 0 => to_long(Rounding::Nearest),
                9 if ft == 0 => to_long(Rounding::Zero),
                10 if ft == 0 => to_long(Rounding::Up),
                11 if ft == 0 => to_long(Rounding::Down),
                37 if ft == 0 => to_long(Rounding::Current),
                17 if ft & 2 == 0 => make(
                    Op::FloatSelect {
                        test: FloatTest::Flag {
                            set: ft & 1 == 1,
                            flag: ft >> 2,
                        },
                        double,
                    },
                    fd,
                ),
                18 => make(
                    Op::FloatSelect {
                        test: FloatTest::Zero,
                        double,
                    },
                    fd,
                ),
                19 => make(
                    Op::FloatSelect {
                        test: FloatTest::NotZero,
                        double,
                    },
                    fd,
                ),
                // A conversion to the format the value has is not defined.
                32 if ft == 0 && double => make(
                    Op::FloatConvert {
                        from: FloatFormat::Double,
                        double: false,
                    },
                    fd,
                ),
                33 if ft == 0 && !double => make(
                    Op::FloatConvert {
                        from: FloatFormat::Single,
                        double: true,
                    },
                    fd,
                ),
                48..=63 if fd & 3 == 0 => make(
                    Op::FloatCompare {
                        condition: (function & 15) as u8,
                        double,
                        flag: (fd >> 2) as u8,
                    },
                    0,
                ),
                _ => return None,
            }
        }
        20 if ft == 0 && matches!(function, 32 | 33) => make(
            Op::FloatConvert {
                from: FloatFormat::Word,
                double: function == 33,
            },
            fd,
        ),
        21 if ft == 0 && matches!(function, 32 | 33) => make(
            Op::FloatConvert {
                from: FloatFormat::Long,
                double: function == 33,
            },
            fd,
        ),
        _ => return None,
    })
}
