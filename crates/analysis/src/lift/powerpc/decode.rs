//! Decoding of the user-level PowerPC instructions compilers emit: the
//! integer, branch, condition register, load and store, and floating-point
//! instructions of 32-bit code, and with `wide` those 64-bit code adds,
//! and the vector-scalar and vector instructions compilers emit for scalar
//! floats and simple loops.

pub use super::elements::Elements;
pub use vlk_ir::ir::{LaneOp, Rounding};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Logic {
    And,
    AndComplement,
    Or,
    OrComplement,
    Xor,
    Nand,
    Nor,
    Equivalent,
}

/// The XO-form arithmetic; the operands are rt, ra and rb.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arith {
    Add,
    AddCarrying,
    AddExtended,
    AddToZero,
    AddToMinusOne,
    SubtractFrom,
    SubtractFromCarrying,
    SubtractFromExtended,
    SubtractFromZero,
    SubtractFromMinusOne,
    Negate,
    MultiplyLow,
    MultiplyHigh,
    MultiplyHighUnsigned,
    Divide,
    DivideUnsigned,
    MultiplyLowDouble,
    MultiplyHighDouble,
    MultiplyHighDoubleUnsigned,
    DivideDouble,
    DivideDoubleUnsigned,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shift {
    Left,
    Right,
    RightAlgebraic,
    RightAlgebraicImmediate,
    LeftDouble,
    RightDouble,
    RightAlgebraicDouble,
    RightAlgebraicDoubleImmediate,
}

/// How the elements of a vector are shifted, each by its own count.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ElementShift {
    Left,
    Right,
    RightAlgebraic,
    Rotate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rotate {
    /// rlwinm: rotate left by an immediate, then and with a mask.
    WordImmediateMask,
    /// rlwimi: rotate left by an immediate, then insert under a mask.
    WordImmediateInsert,
    /// rlwnm: rotate left by rb, then and with a mask.
    WordMask,
    DoubleClearLeft,
    DoubleClearRight,
    DoubleClear,
    DoubleInsert,
    DoubleRegisterClearLeft,
    DoubleRegisterClearRight,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConditionLogic {
    And,
    AndComplement,
    Or,
    OrComplement,
    Xor,
    Nand,
    Nor,
    Equivalent,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatTest {
    Equal,
    Greater,
    GreaterEqual,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatArith {
    Add,
    Subtract,
    Multiply,
    Divide,
    SquareRoot,
    MultiplyAdd,
    MultiplySubtract,
    NegativeMultiplyAdd,
    NegativeMultiplySubtract,
    Select,
    Reciprocal,
    ReciprocalSquareRoot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatUnary {
    Move,
    Negate,
    Absolute,
    NegativeAbsolute,
    RoundToSingle,
    /// To an integral value.
    Round(Rounding),
}

/// What a vector-scalar load or store moves, by the part of the register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VectorMemory {
    /// Both doublewords in the order of the bytes in memory, at an address
    /// whose low four bits are ignored, or at any.
    Aligned,
    Quadword,
    /// lxsdx and stxsdx: the first doubleword.
    Double,
    /// lxsiwax, lxsiwzx and stxsiwx: the low word of the first doubleword,
    /// an integer.
    Word {
        signed: bool,
    },
    /// lxsspx and stxsspx: a single, which the register holds as a double.
    Single,
    /// lxvd2x and stxvd2x: both doublewords, the first at the lower address.
    Doublewords,
    /// lxvw4x and stxvw4x: the four words, the first at the lower address.
    Words,
    /// lxvdsx: one doubleword, into both.
    SplatDouble,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Barrier {
    Sync,
    InstructionSync,
    EnforceOrder,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Size {
    Word,
    Double,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Second {
    Register,
    Immediate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    /// The word zero, which the architecture keeps an illegal instruction:
    /// it traps. Compilers pad code with it.
    Illegal,
    /// A word that does not decode.
    Unknown,
    /// addi and addis; ra 0 reads as zero.
    AddImmediate {
        shifted: bool,
    },
    AddImmediateCarrying {
        record: bool,
    },
    SubtractFromImmediate,
    MultiplyImmediate,
    /// cmp, cmpl, cmpi and cmpli; the L field chooses doublewords.
    Compare {
        signed: bool,
        immediate: bool,
    },
    Trap {
        size: Size,
        second: Second,
    },
    /// ori, oris, xori, xoris, andi. and andis.
    LogicalImmediate {
        op: Logic,
        shifted: bool,
    },
    Arith(Arith),
    Logical(Logic),
    Shift(Shift),
    /// extsb, extsh and extsw, by the bytes kept.
    Extend(u8),
    CountTrailingZeros {
        double: bool,
    },
    /// extswsli: a sign-extended word shifted left.
    ExtendShift,
    /// The remainder of a division.
    Modulo {
        double: bool,
        signed: bool,
    },
    /// cmpb: each byte all ones where the two are equal, else zero.
    CompareBytes,
    /// A read of the time base.
    TimeBase,
    /// dcbz, which clears a cache block, whose size the processor sets.
    ClearCacheBlock,
    CountLeadingZeros {
        double: bool,
    },
    Rotate(Rotate),
    Load {
        bytes: u8,
        signed: bool,
        update: bool,
        indexed: bool,
    },
    Store {
        bytes: u8,
        update: bool,
        indexed: bool,
    },
    LoadReversed {
        bytes: u8,
    },
    StoreReversed {
        bytes: u8,
    },
    LoadMultiple,
    StoreMultiple,
    LoadReserved {
        bytes: u8,
    },
    StoreConditional {
        bytes: u8,
    },
    FloatLoad {
        double: bool,
        update: bool,
        indexed: bool,
    },
    FloatStore {
        double: bool,
        update: bool,
        indexed: bool,
    },
    /// stfiwx: the low word of a float register's bits.
    StoreFloatWord,
    Branch,
    BranchConditional,
    BranchToLink,
    BranchToCount,
    ConditionLogical(ConditionLogic),
    MoveConditionField,
    MoveFromCondition,
    MoveToCondition,
    MoveFromSpecial,
    MoveToSpecial,
    SystemCall,
    Barrier(Barrier),
    /// A cache block touch, store or flush, which changes no value.
    CacheHint,
    /// isel: rt is ra (or zero) when a condition bit is set, else rb.
    Select,
    /// The scalar float instructions, on float registers or, of primary
    /// opcode 60, on the first doublewords of vector-scalar registers;
    /// `scalar_operands` names them.
    Float {
        op: FloatArith,
        single: bool,
    },
    FloatUnary(FloatUnary),
    /// fctiw, fctiwz, fctid, fctidz and their unsigned forms.
    FloatToInteger {
        double: bool,
        toward_zero: bool,
        unsigned: bool,
    },
    /// fcfid, fcfidu, fcfids and fcfidus: the doubleword integer a float
    /// register holds as a float.
    IntegerToFloat {
        unsigned: bool,
        single: bool,
    },
    FloatCompare {
        ordered: bool,
    },
    MoveFromFloatStatus,
    MoveToFloatStatus,
    MoveToFloatStatusBit {
        set: bool,
    },
    MoveToFloatStatusImmediate,
    /// lfiwax and lfiwzx: a word integer into a float register.
    FloatLoadWord {
        signed: bool,
    },
    /// popcntb, popcntw and popcntd: the set bits of each byte, word or
    /// doubleword.
    PopCount {
        bytes: u8,
    },
    VectorLoad(VectorMemory),
    VectorStore(VectorMemory),
    /// mfvsrd and mfvsrwz: the first doubleword of a vector-scalar
    /// register, or its low word, into a general register.
    MoveFromVector {
        word: bool,
    },
    /// mtvsrd, mtvsrwa and mtvsrwz: a general register, or its low word
    /// extended, into the first doubleword.
    MoveToVector {
        bytes: u8,
        signed: bool,
    },
    /// vperm: each byte one of the 32 of the first two sources, chosen by
    /// the byte of the third.
    VectorPermute,
    /// xscvdpspn and xscvspdpn: between a double and the single in the first
    /// word of a register.
    VectorScalarWord {
        to_word: bool,
    },
    /// fcpsgn and xscpsgndp: the magnitude of the second source with the sign
    /// of the first.
    CopySign,
    /// xvadddp, xvsubdp, xvmuldp, xvdivdp and the fused products, as
    /// xvmaddadp: on the double each doubleword holds.
    VectorFloat(FloatArith),
    /// xsaddqp: on the quadruple float a register holds.
    QuadAdd,
    /// xvcmpeqdp, xvcmpgtdp and xvcmpgedp: each doubleword all ones where
    /// the test holds; the record form sets cr6 to whether it held in all
    /// and in none.
    VectorFloatCompare {
        test: FloatTest,
        record: bool,
    },
    /// xvcvsxwdp, xvcvuxwdp, xvcvsxddp and xvcvuxddp: the double of the
    /// integer in each doubleword, or in its high word.
    VectorFromInteger {
        unsigned: bool,
        words: bool,
    },
    VectorLogical(Logic),
    /// xxpermdi: a doubleword of the first source, then one of the second.
    VectorPermuteDoublewords,
    /// xxsldwi: four words of a pair of registers, from the word the
    /// instruction names.
    VectorShiftWords,
    /// vsldoi: sixteen bytes of a pair of registers, from the byte the
    /// instruction names.
    VectorShiftBytes,
    /// vsl and vsr: a whole register shifted by up to seven bits; vslo and
    /// vsro: by up to fifteen bytes.
    VectorShiftWhole {
        right: bool,
        bytes: bool,
    },
    /// vslb, vsrb, vsrab, vrlb and those of longer elements: each element
    /// shifted by the low bits of that of the second source.
    VectorShift {
        shift: ElementShift,
        bits: u8,
    },
    /// vslv and vsrv: each byte shifted by up to seven bits, those of the byte
    /// after or before it coming in.
    VectorShiftVariable {
        right: bool,
    },
    /// vrlwnm, vrlwmi and those of doublewords: each element rotated left by a
    /// count, then the bits of a mask alone, or inserted under it. The element of
    /// the second source holds the count and the mask's end and start.
    VectorRotateMask {
        insert: bool,
        bits: u8,
    },
    /// xxmrghw and xxmrglw: the words of the first, or second, doublewords
    /// of both sources, taken in turn.
    VectorMergeWords {
        low: bool,
    },
    /// xxspltw, vspltb, vsplth and vspltw: one element in every element.
    VectorSplat {
        bits: u8,
    },
    /// vspltisb, vspltish and vspltisw.
    VectorSplatImmediate {
        bits: u8,
    },
    VectorLanes {
        op: LaneOp,
        bits: u8,
    },
    /// vpkuhum, vpkuwum and vpkudum: the low halves of the elements of
    /// both sources.
    VectorPack {
        from: u8,
    },
    /// The instructions on elements that one table names.
    VectorElements(Elements),
}

/// Vector-scalar registers, of which the first 32 are the float registers.
#[derive(Debug, Clone, Copy)]
pub struct ScalarOperands {
    pub target: u8,
    pub a: u8,
    pub b: u8,
    /// The second factor of a product, fused or not.
    pub multiplier: u8,
    /// What a fused form adds.
    pub addend: u8,
}

/// A decoded instruction: what it does and its word, whose fields the
/// accessors give.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Instruction {
    pub op: Op,
    pub word: u32,
}

/// The special-purpose registers user code moves to and from.
pub const XER: u16 = 1;
pub const LR: u16 = 8;
pub const CTR: u16 = 9;

impl Instruction {
    fn field(&self, shift: u32, bits: u32) -> u8 {
        ((self.word >> shift) & ((1 << bits) - 1)) as u8
    }

    /// rt, rs, frt, frs, the trap condition or a branch's BO field.
    #[must_use]
    pub fn rt(&self) -> u8 {
        self.field(21, 5)
    }

    /// Whether a trap's conditions hold for any two values: they name equal,
    /// and less and greater of the signed or of the unsigned order.
    pub(crate) fn always_traps(&self) -> bool {
        let conditions = self.rt();
        conditions & 0x1c == 0x1c || conditions & 0x07 == 0x07
    }

    /// ra, fra or a branch's BI field.
    #[must_use]
    pub fn ra(&self) -> u8 {
        self.field(16, 5)
    }

    /// rb, frb or a shift amount.
    #[must_use]
    pub fn rb(&self) -> u8 {
        self.field(11, 5)
    }

    /// frc, a mask's start or isel's condition bit.
    #[must_use]
    pub fn rc(&self) -> u8 {
        self.field(6, 5)
    }

    /// A mask's end.
    #[must_use]
    pub fn me(&self) -> u8 {
        self.field(1, 5)
    }

    /// The Rc bit of an instruction that may record in cr0 (cr1 for a float
    /// one), or the LK bit of a branch.
    #[must_use]
    pub fn record(&self) -> bool {
        self.word & 1 != 0 && !self.vector_scalar()
    }

    /// The OE bit of the XO-form arithmetic.
    #[must_use]
    pub fn overflow(&self) -> bool {
        self.word & (1 << 10) != 0
    }

    #[must_use]
    pub fn absolute(&self) -> bool {
        self.word & 2 != 0
    }

    #[must_use]
    pub fn signed_immediate(&self) -> i64 {
        i64::from(self.word as u16 as i16)
    }

    #[must_use]
    pub fn unsigned_immediate(&self) -> u64 {
        u64::from(self.word as u16)
    }

    /// The displacement of a DS-form load or store, a multiple of four.
    #[must_use]
    pub fn displacement(&self) -> i64 {
        match self.op {
            Op::Load { bytes: 8, .. }
            | Op::Store { bytes: 8, .. }
            | Op::Load {
                bytes: 4,
                signed: true,
                indexed: false,
                ..
            } => i64::from((self.word & !3) as u16 as i16),
            Op::VectorLoad(VectorMemory::Quadword) | Op::VectorStore(VectorMemory::Quadword) => {
                i64::from((self.word & !15) as u16 as i16)
            }
            _ => self.signed_immediate(),
        }
    }

    /// The condition register field an instruction writes.
    #[must_use]
    pub fn field_written(&self) -> u8 {
        self.field(23, 3)
    }

    /// The fields of the float status register mtfsf writes, the lowest bit for
    /// the last.
    pub fn float_status_mask(&self) -> u8 {
        self.field(17, 8)
    }

    /// The condition register field mcrf reads.
    #[must_use]
    pub fn field_read(&self) -> u8 {
        self.field(18, 3)
    }

    /// The L field of a compare: whether it compares doublewords.
    #[must_use]
    pub fn compares_doublewords(&self) -> bool {
        self.word & (1 << 21) != 0
    }

    #[must_use]
    pub fn special(&self) -> u16 {
        u16::from(self.field(16, 5)) | (u16::from(self.field(11, 5)) << 5)
    }

    /// The field mask of mtcrf.
    #[must_use]
    pub fn field_mask(&self) -> u8 {
        self.field(12, 8)
    }

    /// A shift amount of six bits, as the 64-bit rotates and sradi have.
    #[must_use]
    pub fn shift6(&self) -> u8 {
        self.rb() | (self.field(1, 1) << 5)
    }

    /// A mask's start or end of six bits, as the 64-bit rotates have.
    #[must_use]
    pub fn mask6(&self) -> u8 {
        self.rc() | (self.field(5, 1) << 5)
    }

    /// The target or source vector-scalar register: XT or XS, whose high
    /// bit is the word's lowest, or a vector register past the first 32.
    #[must_use]
    pub fn xt(&self) -> u8 {
        match (self.word >> 26, self.op) {
            (4 | 63, _)
            | (
                _,
                Op::VectorLoad(VectorMemory::Aligned)
                | Op::VectorStore(VectorMemory::Aligned)
                | Op::VectorElements(
                    Elements::ShiftControl { .. }
                    | Elements::LoadElement(_)
                    | Elements::StoreElement(_),
                ),
            ) => 32 + self.rt(),
            (61, _) => self.rt() | self.field(3, 1) << 5,
            _ => self.rt() | self.field(0, 1) << 5,
        }
    }

    /// Whether the registers it names as vector-scalar ones are vector registers.
    #[must_use]
    pub fn names_vectors(&self) -> bool {
        matches!(self.word >> 26, 4 | 63)
    }

    /// The first source vector-scalar register, XA.
    #[must_use]
    pub fn xa(&self) -> u8 {
        if self.names_vectors() {
            32 + self.ra()
        } else {
            self.ra() | self.field(2, 1) << 5
        }
    }

    /// The second source vector-scalar register, XB.
    #[must_use]
    pub fn xb(&self) -> u8 {
        if self.names_vectors() {
            32 + self.rb()
        } else {
            self.rb() | self.field(1, 1) << 5
        }
    }

    /// Whether the instruction is one of primary opcode 60, whose operands
    /// are vector-scalar registers.
    #[must_use]
    pub fn vector_scalar(&self) -> bool {
        self.word >> 26 == 60
    }

    /// The registers of a scalar float instruction.
    #[must_use]
    pub fn scalar_operands(&self) -> ScalarOperands {
        if !self.vector_scalar() {
            return ScalarOperands {
                target: self.rt(),
                a: self.ra(),
                b: self.rb(),
                multiplier: self.rc(),
                addend: self.rb(),
            };
        }
        let (target, b) = (self.xt(), self.xb());
        // A fused form whose target multiplies adds the second source;
        // otherwise the target is the addend.
        let fused = self.word >> 3 & 7 == 1;
        let (multiplier, addend) = if fused && self.field(6, 1) == 1 {
            (target, b)
        } else {
            (b, target)
        };
        ScalarOperands {
            target,
            a: self.xa(),
            b,
            multiplier,
            addend,
        }
    }

    /// The element a splat copies, or xxpermdi's choice of doublewords.
    #[must_use]
    pub fn element(&self) -> u8 {
        match self.op {
            Op::VectorPermuteDoublewords | Op::VectorShiftWords => self.field(8, 2),
            Op::VectorShiftBytes => self.field(6, 4),
            _ => self.field(16, 4),
        }
    }

    /// Where a branch goes, from the instruction's address.
    #[must_use]
    pub fn target(&self, pc: u64, wide: bool) -> Option<u64> {
        let offset = match self.op {
            Op::Branch => (i64::from((self.word & 0x03ff_fffc) << 6) as i32 as i64) >> 6,
            Op::BranchConditional => i64::from((self.word & 0xfffc) as u16 as i16),
            _ => return None,
        };
        let base = if self.absolute() { 0 } else { pc };
        let target = base.wrapping_add(offset as u64);
        Some(if wide { target } else { target & 0xffff_ffff })
    }
}

/// Whether the field mask of mfcr, mfocrf, mtcrf or mtocrf is one the
/// hardware defines: none for mfcr, any for mtcrf, and a single field for
/// the other two.
fn one_field(word: u32) -> bool {
    let mask = (word >> 12) & 255;
    if word & (1 << 20) == 0 {
        (word >> 1) & 1023 == 144 || mask == 0
    } else {
        mask.count_ones() == 1
    }
}

fn special(word: u32) -> u16 {
    (((word >> 16) & 31) | (((word >> 11) & 31) << 5)) as u16
}

fn arith(xo: u32, wide: bool) -> Option<Arith> {
    let arith = match xo {
        8 => Arith::SubtractFromCarrying,
        10 => Arith::AddCarrying,
        11 => Arith::MultiplyHighUnsigned,
        40 => Arith::SubtractFrom,
        75 => Arith::MultiplyHigh,
        104 => Arith::Negate,
        136 => Arith::SubtractFromExtended,
        138 => Arith::AddExtended,
        200 => Arith::SubtractFromZero,
        202 => Arith::AddToZero,
        232 => Arith::SubtractFromMinusOne,
        234 => Arith::AddToMinusOne,
        235 => Arith::MultiplyLow,
        266 => Arith::Add,
        459 => Arith::DivideUnsigned,
        491 => Arith::Divide,
        9 if wide => Arith::MultiplyHighDoubleUnsigned,
        73 if wide => Arith::MultiplyHighDouble,
        233 if wide => Arith::MultiplyLowDouble,
        457 if wide => Arith::DivideDoubleUnsigned,
        489 if wide => Arith::DivideDouble,
        _ => return None,
    };
    Some(arith)
}

/// The instruction a word holds; None for one not decoded here, or one
/// whose fields make an invalid form.
#[must_use]
pub fn decode(word: u32, wide: bool) -> Option<Instruction> {
    let op = operation(word, wide)?;
    let rt = (word >> 21) & 31;
    let ra = (word >> 16) & 31;
    let invalid = match op {
        Op::Load { update: true, .. } => ra == 0 || ra == rt,
        Op::Store { update: true, .. }
        | Op::FloatLoad { update: true, .. }
        | Op::FloatStore { update: true, .. } => ra == 0,
        Op::LoadMultiple => ra >= rt,
        _ => false,
    };
    (!invalid).then_some(Instruction { op, word })
}

fn operation(word: u32, wide: bool) -> Option<Op> {
    let primary = word >> 26;
    let low = word & 1;
    let load = |bytes, signed, update| Op::Load {
        bytes,
        signed,
        update,
        indexed: false,
    };
    let store = |bytes, update| Op::Store {
        bytes,
        update,
        indexed: false,
    };
    // In 32-bit code the opcodes of these belong to other instructions on some processors,
    // and nothing says for which one the code is.
    let elements = || {
        super::elements::decoded(word)
            .filter(|_| wide)
            .map(Op::VectorElements)
    };
    let logical_immediate = |op| Op::LogicalImmediate {
        op,
        shifted: primary % 2 == 1,
    };
    let op = match primary {
        0 if word == 0 => Op::Illegal,
        2 if wide => Op::Trap {
            size: Size::Double,
            second: Second::Immediate,
        },
        3 => Op::Trap {
            size: Size::Word,
            second: Second::Immediate,
        },
        7 => Op::MultiplyImmediate,
        8 => Op::SubtractFromImmediate,
        10 | 11 if word & (1 << 22) == 0 && (wide || word & (1 << 21) == 0) => Op::Compare {
            signed: primary == 11,
            immediate: true,
        },
        12 | 13 => Op::AddImmediateCarrying {
            record: primary == 13,
        },
        14 | 15 => Op::AddImmediate {
            shifted: primary == 15,
        },
        16 => Op::BranchConditional,
        17 if word == 0x4400_0002 => Op::SystemCall,
        18 => Op::Branch,
        19 => match (word >> 1) & 1023 {
            0 if word & 0x0063_f801 == 0 => Op::MoveConditionField,
            16 if word & 0xe000 == 0 => Op::BranchToLink,
            528 if word & 0xe000 == 0 => Op::BranchToCount,
            150 if word & 0x03ff_f801 == 0 => Op::Barrier(Barrier::InstructionSync),
            xo => {
                if low != 0 {
                    return None;
                }
                Op::ConditionLogical(match xo {
                    33 => ConditionLogic::Nor,
                    129 => ConditionLogic::AndComplement,
                    193 => ConditionLogic::Xor,
                    225 => ConditionLogic::Nand,
                    257 => ConditionLogic::And,
                    289 => ConditionLogic::Equivalent,
                    417 => ConditionLogic::OrComplement,
                    449 => ConditionLogic::Or,
                    _ => return None,
                })
            }
        },
        20 => Op::Rotate(Rotate::WordImmediateInsert),
        21 => Op::Rotate(Rotate::WordImmediateMask),
        23 => Op::Rotate(Rotate::WordMask),
        24 | 25 => logical_immediate(Logic::Or),
        26 | 27 => logical_immediate(Logic::Xor),
        28 | 29 => logical_immediate(Logic::And),
        30 if wide => Op::Rotate(match (word >> 1) & 15 {
            0 | 1 => Rotate::DoubleClearLeft,
            2 | 3 => Rotate::DoubleClearRight,
            4 | 5 => Rotate::DoubleClear,
            6 | 7 => Rotate::DoubleInsert,
            8 => Rotate::DoubleRegisterClearLeft,
            9 => Rotate::DoubleRegisterClearRight,
            _ => return None,
        }),
        31 => return extended(word, wide).or_else(elements),
        32 => load(4, false, false),
        33 => load(4, false, true),
        34 => load(1, false, false),
        35 => load(1, false, true),
        36 => store(4, false),
        37 => store(4, true),
        38 => store(1, false),
        39 => store(1, true),
        40 => load(2, false, false),
        41 => load(2, false, true),
        42 => load(2, true, false),
        43 => load(2, true, true),
        44 => store(2, false),
        45 => store(2, true),
        46 => Op::LoadMultiple,
        47 => Op::StoreMultiple,
        48..=51 => Op::FloatLoad {
            double: primary >= 50,
            update: primary % 2 == 1,
            indexed: false,
        },
        52..=55 => Op::FloatStore {
            double: primary >= 54,
            update: primary % 2 == 1,
            indexed: false,
        },
        58 if wide => match word & 3 {
            0 => load(8, false, false),
            1 => load(8, false, true),
            2 => load(4, true, false),
            _ => return None,
        },
        61 if matches!(word & 7, 1 | 5) => {
            if word & 7 == 1 {
                Op::VectorLoad(VectorMemory::Quadword)
            } else {
                Op::VectorStore(VectorMemory::Quadword)
            }
        }
        62 if wide => match word & 3 {
            0 => store(8, false),
            1 => store(8, true),
            _ => return None,
        },
        59 | 63 => return float(word, wide),
        4 => return vector(word).or_else(elements),
        60 => return vector_scalar(word).or_else(elements),
        _ => return None,
    };
    Some(op)
}

/// The vector-scalar loads, stores and moves, which keep the high bit of
/// the vector-scalar register in the word's lowest.
fn vector_extended(xo: u32, word: u32, wide: bool) -> Option<Op> {
    let rb = (word >> 11) & 31;
    let op = match xo {
        588 => Op::VectorLoad(VectorMemory::Double),
        76 | 12 => Op::VectorLoad(VectorMemory::Word { signed: xo == 76 }),
        524 => Op::VectorLoad(VectorMemory::Single),
        844 => Op::VectorLoad(VectorMemory::Doublewords),
        780 => Op::VectorLoad(VectorMemory::Words),
        332 => Op::VectorLoad(VectorMemory::SplatDouble),
        716 => Op::VectorStore(VectorMemory::Double),
        140 => Op::VectorStore(VectorMemory::Word { signed: false }),
        652 => Op::VectorStore(VectorMemory::Single),
        972 => Op::VectorStore(VectorMemory::Doublewords),
        908 => Op::VectorStore(VectorMemory::Words),
        51 | 115 if rb == 0 && (wide || xo == 115) => Op::MoveFromVector { word: xo == 115 },
        179 if rb == 0 && wide => Op::MoveToVector {
            bytes: 8,
            signed: false,
        },
        211 | 243 if rb == 0 => Op::MoveToVector {
            bytes: 4,
            signed: xo == 211,
        },
        _ => return None,
    };
    Some(op)
}

/// The VSX instructions, of primary opcode 60, on the first doublewords as
/// scalars or on whole registers.
fn vector_scalar(word: u32) -> Option<Op> {
    let xx3 = (word >> 3) & 0xff;
    let ra = (word >> 16) & 31;
    let arith = [
        FloatArith::Add,
        FloatArith::Subtract,
        FloatArith::Multiply,
        FloatArith::Divide,
    ];
    let fused = || match (xx3 & 128 != 0, xx3 & 16 != 0) {
        (false, false) => FloatArith::MultiplyAdd,
        (false, true) => FloatArith::MultiplySubtract,
        (true, false) => FloatArith::NegativeMultiplyAdd,
        (true, true) => FloatArith::NegativeMultiplySubtract,
    };
    let compared = |test| Op::VectorFloatCompare {
        test,
        record: xx3 & 0x80 != 0,
    };
    let op = match xx3 {
        _ if xx3 & 0xc7 == 0 => Op::Float {
            op: arith[(xx3 >> 3) as usize & 3],
            single: xx3 & 32 == 0,
        },
        _ if xx3 & 0x47 == 1 => Op::Float {
            op: fused(),
            single: xx3 & 32 == 0,
        },
        _ if xx3 & 0x67 == 0x61 => Op::VectorFloat(fused()),
        35 | 43 if word & 0x0060_0001 == 0 => Op::FloatCompare { ordered: xx3 == 43 },
        176 => Op::CopySign,
        130 => Op::VectorLogical(Logic::And),
        138 => Op::VectorLogical(Logic::AndComplement),
        146 => Op::VectorLogical(Logic::Or),
        154 => Op::VectorLogical(Logic::Xor),
        162 => Op::VectorLogical(Logic::Nor),
        170 => Op::VectorLogical(Logic::OrComplement),
        178 => Op::VectorLogical(Logic::Nand),
        186 => Op::VectorLogical(Logic::Equivalent),
        18 | 50 => Op::VectorMergeWords { low: xx3 == 50 },
        96 | 104 | 112 | 120 => Op::VectorFloat(arith[(xx3 >> 3) as usize & 3]),
        99 | 227 => compared(FloatTest::Equal),
        107 | 235 => compared(FloatTest::Greater),
        115 | 243 => compared(FloatTest::GreaterEqual),
        _ if xx3 & 0x9f == 2 => Op::VectorShiftWords,
        _ if xx3 & 0x9f == 10 => Op::VectorPermuteDoublewords,
        _ => {
            let xx2 = (word >> 2) & 0x1ff;
            if xx2 == 164 {
                return ((word >> 18) & 7 == 0).then_some(Op::VectorSplat { bits: 32 });
            }
            if ra != 0 {
                return None;
            }
            match xx2 {
                88 | 72 | 344 | 328 => Op::FloatToInteger {
                    double: xx2 >= 328,
                    toward_zero: true,
                    unsigned: xx2 & 16 == 0,
                },
                248 | 232 | 504 | 488 => Op::VectorFromInteger {
                    unsigned: xx2 & 16 == 0,
                    words: xx2 < 488,
                },
                376 | 360 | 312 | 296 => Op::IntegerToFloat {
                    unsigned: xx2 & 16 == 0,
                    single: xx2 < 360,
                },
                75 | 11 => Op::Float {
                    op: FloatArith::SquareRoot,
                    single: xx2 == 11,
                },
                345 => Op::FloatUnary(FloatUnary::Absolute),
                361 => Op::FloatUnary(FloatUnary::NegativeAbsolute),
                377 => Op::FloatUnary(FloatUnary::Negate),
                281 => Op::FloatUnary(FloatUnary::RoundToSingle),
                267 | 331 => Op::VectorScalarWord {
                    to_word: xx2 == 267,
                },
                73 => Op::FloatUnary(FloatUnary::Round(Rounding::NearestAway)),
                89 => Op::FloatUnary(FloatUnary::Round(Rounding::TowardZero)),
                105 => Op::FloatUnary(FloatUnary::Round(Rounding::Up)),
                121 => Op::FloatUnary(FloatUnary::Round(Rounding::Down)),
                _ => return None,
            }
        }
    };
    Some(op)
}

/// The vector instructions, of primary opcode 4, on the integer lanes of
/// the vector registers.
fn vector(word: u32) -> Option<Op> {
    if word & 0x3f == 43 {
        return Some(Op::VectorPermute);
    }
    if word & 0x43f == 44 {
        return Some(Op::VectorShiftBytes);
    }
    let xo = word & 0x7ff;
    let ra = (word >> 16) & 31;
    let rb = (word >> 11) & 31;
    let bits: u32 = 8 << ((xo >> 6) & 3);
    let op = match xo {
        _ if xo & 0x33f == 0 => Op::VectorLanes {
            op: if xo & 0x400 == 0 {
                LaneOp::Add
            } else {
                LaneOp::Sub
            },
            bits: bits as u8,
        },
        _ if xo & 0x43f == 2 => Op::VectorLanes {
            op: match (xo & 0x200 != 0, xo & 0x100 != 0) {
                (false, false) => LaneOp::MaxUnsigned,
                (false, true) => LaneOp::MaxSigned,
                (true, false) => LaneOp::MinUnsigned,
                (true, true) => LaneOp::MinSigned,
            },
            bits: bits as u8,
        },
        137 => Op::VectorLanes {
            op: LaneOp::Mul,
            bits: 32,
        },
        4 | 68 | 132 | 196 => Op::VectorShift {
            shift: ElementShift::Rotate,
            bits: bits as u8,
        },
        260 | 324 | 388 | 1476 => Op::VectorShift {
            shift: ElementShift::Left,
            bits: bits as u8,
        },
        516 | 580 | 644 | 1732 => Op::VectorShift {
            shift: ElementShift::Right,
            bits: bits as u8,
        },
        772 | 836 | 900 | 964 => Op::VectorShift {
            shift: ElementShift::RightAlgebraic,
            bits: bits as u8,
        },
        452 | 708 | 1036 | 1100 => Op::VectorShiftWhole {
            right: matches!(xo, 708 | 1100),
            bytes: matches!(xo, 1036 | 1100),
        },
        1796 | 1860 => Op::VectorShiftVariable { right: xo == 1796 },
        133 | 197 | 389 | 453 => Op::VectorRotateMask {
            insert: xo < 389,
            bits: if xo & 64 == 0 { 32 } else { 64 },
        },
        1028 => Op::VectorLogical(Logic::And),
        1092 => Op::VectorLogical(Logic::AndComplement),
        1156 => Op::VectorLogical(Logic::Or),
        1220 => Op::VectorLogical(Logic::Xor),
        1284 => Op::VectorLogical(Logic::Nor),
        1348 => Op::VectorLogical(Logic::OrComplement),
        1412 => Op::VectorLogical(Logic::Nand),
        1668 => Op::VectorLogical(Logic::Equivalent),
        780 | 844 | 908 if rb == 0 => Op::VectorSplatImmediate { bits: bits as u8 },
        524 | 588 | 652 if ra < 128 / bits => Op::VectorSplat { bits: bits as u8 },
        14 => Op::VectorPack { from: 16 },
        78 => Op::VectorPack { from: 32 },
        1102 => Op::VectorPack { from: 64 },
        _ => return None,
    };
    Some(op)
}

fn extended(word: u32, wide: bool) -> Option<Op> {
    let xo = (word >> 1) & 1023;
    let rb = (word >> 11) & 31;
    let record = word & 1 != 0;
    let indexed = |op: Op| (!record).then_some(op);
    let load = |bytes, signed, update| {
        indexed(Op::Load {
            bytes,
            signed,
            update,
            indexed: true,
        })
    };
    let store = |bytes, update| {
        indexed(Op::Store {
            bytes,
            update,
            indexed: true,
        })
    };
    let float_load = |double, update| {
        indexed(Op::FloatLoad {
            double,
            update,
            indexed: true,
        })
    };
    let float_store = |double, update| {
        indexed(Op::FloatStore {
            double,
            update,
            indexed: true,
        })
    };
    if let Some(op) = vector_extended(xo, word, wide) {
        return Some(op);
    }
    if xo & 31 == 15 {
        return (!record).then_some(Op::Select);
    }
    if wide && (xo >> 1) == 445 {
        return Some(Op::ExtendShift);
    }
    if wide && (xo >> 1) == 413 {
        return Some(Op::Shift(Shift::RightAlgebraicDoubleImmediate));
    }
    if let Some(op) = arith(xo & 511, wide) {
        let single = matches!(
            op,
            Arith::AddToZero
                | Arith::AddToMinusOne
                | Arith::SubtractFromZero
                | Arith::SubtractFromMinusOne
                | Arith::Negate
        );
        let high = matches!(
            op,
            Arith::MultiplyHigh
                | Arith::MultiplyHighUnsigned
                | Arith::MultiplyHighDouble
                | Arith::MultiplyHighDoubleUnsigned
        );
        if (single && rb != 0) || (high && xo & 512 != 0) {
            return None;
        }
        return Some(Op::Arith(op));
    }
    let op = match xo {
        0 | 32 if word & (1 << 22) == 0 && !record && (wide || word & (1 << 21) == 0) => {
            Op::Compare {
                signed: xo == 0,
                immediate: false,
            }
        }
        4 if !record => Op::Trap {
            size: Size::Word,
            second: Second::Register,
        },
        68 if wide && !record => Op::Trap {
            size: Size::Double,
            second: Second::Register,
        },
        19 if word & 0x0000_0801 == 0 && one_field(word) => Op::MoveFromCondition,
        20 => Op::LoadReserved { bytes: 4 },
        52 => Op::LoadReserved { bytes: 1 },
        116 => Op::LoadReserved { bytes: 2 },
        84 if wide => Op::LoadReserved { bytes: 8 },
        150 if record => Op::StoreConditional { bytes: 4 },
        694 if record => Op::StoreConditional { bytes: 1 },
        726 if record => Op::StoreConditional { bytes: 2 },
        214 if wide && record => Op::StoreConditional { bytes: 8 },
        23 => return load(4, false, false),
        55 => return load(4, false, true),
        87 => return load(1, false, false),
        119 => return load(1, false, true),
        279 => return load(2, false, false),
        311 => return load(2, false, true),
        343 => return load(2, true, false),
        375 => return load(2, true, true),
        21 if wide => return load(8, false, false),
        53 if wide => return load(8, false, true),
        341 if wide => return load(4, true, false),
        373 if wide => return load(4, true, true),
        151 => return store(4, false),
        183 => return store(4, true),
        215 => return store(1, false),
        247 => return store(1, true),
        407 => return store(2, false),
        439 => return store(2, true),
        149 if wide => return store(8, false),
        181 if wide => return store(8, true),
        534 => return indexed(Op::LoadReversed { bytes: 4 }),
        532 if wide => return indexed(Op::LoadReversed { bytes: 8 }),
        660 if wide => return indexed(Op::StoreReversed { bytes: 8 }),
        855 | 887 => return indexed(Op::FloatLoadWord { signed: xo == 855 }),
        122 | 378 if rb == 0 && !record => Op::PopCount {
            bytes: if xo == 122 { 1 } else { 4 },
        },
        508 if !record => Op::CompareBytes,
        267 | 779 if !record => Op::Modulo {
            double: false,
            signed: xo == 779,
        },
        265 | 777 if wide && !record => Op::Modulo {
            double: true,
            signed: xo == 777,
        },
        538 if rb == 0 => Op::CountTrailingZeros { double: false },
        570 if wide && rb == 0 => Op::CountTrailingZeros { double: true },
        371 if !record && matches!(special(word), 268 | 269) => Op::TimeBase,
        1014 if !record && (word >> 21) & 31 == 0 => Op::ClearCacheBlock,
        103 if !record => Op::VectorLoad(VectorMemory::Aligned),
        231 if !record => Op::VectorStore(VectorMemory::Aligned),
        506 if wide && rb == 0 && !record => Op::PopCount { bytes: 8 },
        790 => return indexed(Op::LoadReversed { bytes: 2 }),
        662 => return indexed(Op::StoreReversed { bytes: 4 }),
        918 => return indexed(Op::StoreReversed { bytes: 2 }),
        535 => return float_load(false, false),
        567 => return float_load(false, true),
        599 => return float_load(true, false),
        631 => return float_load(true, true),
        663 => return float_store(false, false),
        695 => return float_store(false, true),
        727 => return float_store(true, false),
        759 => return float_store(true, true),
        983 => return indexed(Op::StoreFloatWord),
        24 => Op::Shift(Shift::Left),
        536 => Op::Shift(Shift::Right),
        792 => Op::Shift(Shift::RightAlgebraic),
        824 => Op::Shift(Shift::RightAlgebraicImmediate),
        27 if wide => Op::Shift(Shift::LeftDouble),
        539 if wide => Op::Shift(Shift::RightDouble),
        794 if wide => Op::Shift(Shift::RightAlgebraicDouble),
        26 if rb == 0 => Op::CountLeadingZeros { double: false },
        58 if wide && rb == 0 => Op::CountLeadingZeros { double: true },
        954 if rb == 0 => Op::Extend(1),
        922 if rb == 0 => Op::Extend(2),
        986 if wide && rb == 0 => Op::Extend(4),
        28 => Op::Logical(Logic::And),
        60 => Op::Logical(Logic::AndComplement),
        124 => Op::Logical(Logic::Nor),
        284 => Op::Logical(Logic::Equivalent),
        316 => Op::Logical(Logic::Xor),
        412 => Op::Logical(Logic::OrComplement),
        444 => Op::Logical(Logic::Or),
        476 => Op::Logical(Logic::Nand),
        144 if word & 0x0000_0801 == 0 && (word & (1 << 20) == 0 || one_field(word)) => {
            Op::MoveToCondition
        }
        339 | 467 if !record && matches!(special(word), XER | LR | CTR) => {
            if xo == 339 {
                Op::MoveFromSpecial
            } else {
                Op::MoveToSpecial
            }
        }
        598 if word & 0x039f_f801 == 0 => Op::Barrier(Barrier::Sync),
        854 if word & 0x03ff_f801 == 0 => Op::Barrier(Barrier::EnforceOrder),
        // dcbst, dcbf, dcbtst, dcbt and icbi.
        54 | 86 | 246 | 278 | 982 if !record && (word >> 21) & 31 == 0 => Op::CacheHint,
        _ => return None,
    };
    Some(op)
}

fn float(word: u32, wide: bool) -> Option<Op> {
    let single = word >> 26 == 59;
    let ra = (word >> 16) & 31;
    let rb = (word >> 11) & 31;
    let rc = (word >> 6) & 31;
    let arith = |op| Some(Op::Float { op, single });
    let op = match (word >> 1) & 31 {
        18 if rc == 0 => return arith(FloatArith::Divide),
        20 if rc == 0 => return arith(FloatArith::Subtract),
        21 if rc == 0 => return arith(FloatArith::Add),
        22 if ra == 0 && rc == 0 => return arith(FloatArith::SquareRoot),
        23 if !single => return arith(FloatArith::Select),
        24 if ra == 0 && rc == 0 => return arith(FloatArith::Reciprocal),
        25 if rb == 0 => return arith(FloatArith::Multiply),
        26 if ra == 0 && rc == 0 => return arith(FloatArith::ReciprocalSquareRoot),
        28 => return arith(FloatArith::MultiplySubtract),
        29 => return arith(FloatArith::MultiplyAdd),
        30 => return arith(FloatArith::NegativeMultiplySubtract),
        31 => return arith(FloatArith::NegativeMultiplyAdd),
        _ if single => {
            return match (word >> 1) & 1023 {
                846 | 974 if ra == 0 && wide => Some(Op::IntegerToFloat {
                    unsigned: (word >> 1) & 1023 == 974,
                    single: true,
                }),
                _ => None,
            };
        }
        _ => (word >> 1) & 1023,
    };
    let record = word & 1 != 0;
    let unary = |op| (ra == 0).then_some(Op::FloatUnary(op));
    match op {
        0 | 32 if word & 0x0060_0001 == 0 => Some(Op::FloatCompare { ordered: op == 32 }),
        4 if !record => Some(Op::QuadAdd),
        8 => Some(Op::CopySign),
        12 => unary(FloatUnary::RoundToSingle),
        40 => unary(FloatUnary::Negate),
        72 => unary(FloatUnary::Move),
        136 => unary(FloatUnary::NegativeAbsolute),
        264 => unary(FloatUnary::Absolute),
        392 => unary(FloatUnary::Round(Rounding::NearestAway)),
        424 => unary(FloatUnary::Round(Rounding::TowardZero)),
        456 => unary(FloatUnary::Round(Rounding::Up)),
        488 => unary(FloatUnary::Round(Rounding::Down)),
        14 | 15 if ra == 0 => Some(Op::FloatToInteger {
            double: false,
            toward_zero: op == 15,
            unsigned: false,
        }),
        142 | 143 if ra == 0 && wide => Some(Op::FloatToInteger {
            double: false,
            toward_zero: op == 143,
            unsigned: true,
        }),
        814 | 815 | 942 | 943 if ra == 0 && wide => Some(Op::FloatToInteger {
            double: true,
            toward_zero: op & 1 == 1,
            unsigned: op >= 942,
        }),
        846 | 974 if ra == 0 && wide => Some(Op::IntegerToFloat {
            unsigned: op == 974,
            single: false,
        }),
        583 if ra == 0 && rb == 0 => Some(Op::MoveFromFloatStatus),
        711 if word & 0x0201_0000 == 0 => Some(Op::MoveToFloatStatus),
        38 | 70 if ra == 0 && rb == 0 => Some(Op::MoveToFloatStatusBit { set: op == 38 }),
        134 if word & 0x007e_0800 == 0 => Some(Op::MoveToFloatStatusImmediate),
        _ => None,
    }
    .filter(|_| !matches!(op, 0 | 32) || !record)
}
