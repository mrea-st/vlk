//! The A32 and T32 instructions, decoded as the architecture manual gives
//! them. What it calls unpredictable does not decode.

use super::{float, media, simd};
use vlk_ir::ir::Cond;
use vlk_loader::loader::ArmMode;

mod a32;
mod facts;
mod t32;
mod text;

pub(super) use text::Name;

#[cfg(test)]
mod tests;

const SP: u8 = 13;
const LR: u8 = 14;
const PC: u8 = 15;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Instruction {
    /// The condition it runs under, None when it always runs.
    pub condition: Option<Cond>,
    pub thumb: bool,
    /// Its length in bytes.
    pub size: u8,
    pub(in crate::lift) op: Op,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Shift {
    Left,
    Right,
    ArithmeticRight,
    Rotate,
    /// Right by one, the carry flag coming in at the top.
    RotateExtend,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Amount {
    Constant(u8),
    /// The low byte of a register.
    Register(u8),
}

/// The second operand of data processing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Operand {
    /// An immediate, and the carry its expansion gives, None where that
    /// leaves the carry flag as it was.
    Immediate { value: u32, carry: Option<bool> },
    Register {
        register: u8,
        shift: Shift,
        amount: Amount,
    },
}

impl Operand {
    fn register(register: u8) -> Self {
        Self::shifted(register, Shift::Left, 0)
    }

    fn shifted(register: u8, shift: Shift, amount: u8) -> Self {
        Self::Register {
            register,
            shift,
            amount: Amount::Constant(amount),
        }
    }

    fn immediate(value: u32) -> Self {
        Self::Immediate { value, carry: None }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Offset {
    Immediate(u16),
    Register {
        register: u8,
        shift: Shift,
        amount: u8,
    },
}

/// When the offset is added, and whether the base keeps the sum.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Index {
    Offset,
    Pre,
    Post,
}

impl Index {
    /// The form that the P and W bits give.
    fn of([before, writeback]: [bool; 2]) -> Self {
        match (before, writeback) {
            (true, false) => Self::Offset,
            (true, true) => Self::Pre,
            (false, _) => Self::Post,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) struct Address {
    pub base: u8,
    pub offset: Offset,
    pub add: bool,
    pub index: Index,
}

impl Address {
    fn writes_back(&self) -> bool {
        self.index != Index::Offset
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Alu {
    And,
    ExclusiveOr,
    Subtract,
    ReverseSubtract,
    Add,
    AddCarry,
    SubtractCarry,
    ReverseSubtractCarry,
    Or,
    BitClear,
    OrNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Reversal {
    /// The four bytes of the word.
    Bytes,
    /// The two bytes of each halfword.
    HalfwordBytes,
    /// The two bytes of the low halfword, sign-extended.
    SignedHalfword,
    Bits,
}

/// What a long multiply adds to its product.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Accumulate {
    Nothing,
    /// The doubleword the destination registers hold.
    Doubleword,
    /// The word in each destination register.
    Words,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Barrier {
    Memory,
    Synchronization,
    Instruction,
}

/// A register list's transfers go up from the base or down to it, the
/// base's own address left out when `before`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) struct Direction {
    pub up: bool,
    pub before: bool,
}

impl Direction {
    /// How far from the base the first of the `bytes` transferred lies.
    pub fn first(self, bytes: i64) -> i64 {
        match (self.up, self.before) {
            (true, before) => i64::from(before) * 4,
            (false, before) => i64::from(!before) * 4 - bytes,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Coprocessor {
    /// CDP.
    Operation {
        opc1: u8,
        d: u8,
        n: u8,
        m: u8,
        opc2: u8,
    },
    /// MRC when `load`, MCR otherwise.
    Transfer {
        load: bool,
        opc1: u8,
        t: u8,
        n: u8,
        m: u8,
        opc2: u8,
    },
    /// MRRC and MCRR.
    TransferPair {
        load: bool,
        opc1: u8,
        t: u8,
        t2: u8,
        m: u8,
    },
    /// LDC and STC, the address without a writeback of its own having no
    /// sign: its immediate is an option for the coprocessor.
    Memory {
        load: bool,
        long: bool,
        d: u8,
        address: Address,
        option: Option<u8>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Op {
    /// `n` and `operand` combined; without a destination, TST, TEQ, CMP
    /// and CMN.
    Alu {
        op: Alu,
        d: Option<u8>,
        n: u8,
        operand: Operand,
        flags: bool,
    },
    /// MOV and the shifts, and MVN.
    Move {
        inverted: bool,
        d: u8,
        operand: Operand,
        flags: bool,
    },
    /// MOVW: a register from 16 bits; with `top` MOVT, its high halfword alone.
    MoveHalf {
        d: u8,
        value: u16,
        top: bool,
    },
    /// ADR: the word-aligned program counter plus an offset.
    ProgramAddress {
        d: u8,
        offset: i32,
    },
    /// MUL, MLA and MLS.
    Multiply {
        d: u8,
        n: u8,
        m: u8,
        a: Option<u8>,
        subtract: bool,
        flags: bool,
    },
    MultiplyLong {
        low: u8,
        high: u8,
        n: u8,
        m: u8,
        signed: bool,
        accumulate: Accumulate,
        flags: bool,
    },
    /// SMMUL, SMMLA and SMMLS: the high word of a signed 64-bit product,
    /// added to or, when `subtract`, taken from `a` in the high word, and
    /// rounded when `round`.
    HighMultiply {
        d: u8,
        n: u8,
        m: u8,
        a: Option<u8>,
        subtract: bool,
        round: bool,
    },
    Divide {
        d: u8,
        n: u8,
        m: u8,
        signed: bool,
    },
    /// The low `width` bytes of the rotated source extended, plus `n`.
    Extend {
        d: u8,
        n: Option<u8>,
        m: u8,
        rotation: u8,
        width: u8,
        signed: bool,
    },
    /// Bytes 0 and 2 of the rotated source, each extended to a halfword and
    /// added to that of `n`.
    ExtendPair {
        d: u8,
        n: Option<u8>,
        m: u8,
        rotation: u8,
        signed: bool,
    },
    /// SBFX and UBFX.
    Extract {
        d: u8,
        n: u8,
        start: u8,
        width: u8,
        signed: bool,
    },
    /// BFI, and BFC without a source.
    Insert {
        d: u8,
        n: Option<u8>,
        start: u8,
        width: u8,
    },
    /// PKHBT, and PKHTB when `top`: one halfword of `n` and the other of
    /// `m` shifted left, or arithmetically right when `top`.
    Pack {
        d: u8,
        n: u8,
        m: u8,
        amount: u8,
        top: bool,
    },
    Reverse {
        d: u8,
        m: u8,
        kind: Reversal,
    },
    CountLeadingZeros {
        d: u8,
        m: u8,
    },
    /// CRC32 and, with the Castagnoli polynomial, CRC32C of `width` bytes.
    Checksum {
        d: u8,
        n: u8,
        m: u8,
        width: u8,
        castagnoli: bool,
    },
    /// One register from or to memory.
    Transfer {
        load: bool,
        width: u8,
        signed: bool,
        /// LDRT and the like, checked as an access from user mode.
        user: bool,
        t: u8,
        address: Address,
    },
    /// LDRD and STRD.
    TransferPair {
        load: bool,
        t: u8,
        t2: u8,
        address: Address,
    },
    /// LDM and STM, and PUSH and POP.
    TransferMultiple {
        load: bool,
        n: u8,
        list: u16,
        direction: Direction,
        writeback: bool,
        /// The registers of user mode, or a return from an exception.
        user: bool,
    },
    /// An exclusive access, an acquiring or releasing one, or both. `t2`
    /// is the second register of a doubleword, and `status` receives
    /// whether an exclusive store failed.
    Synchronize {
        load: bool,
        exclusive: bool,
        ordered: bool,
        width: u8,
        status: Option<u8>,
        t: u8,
        t2: Option<u8>,
        n: u8,
        offset: u16,
    },
    /// SWP and SWPB.
    Swap {
        byte: bool,
        d: u8,
        m: u8,
        n: u8,
    },
    /// B, by an offset from the program counter as the instruction reads it.
    Branch {
        offset: i32,
    },
    /// BL, and BLX to the other instruction set.
    Call {
        offset: i32,
        exchange: bool,
    },
    /// CBZ and CBNZ.
    BranchZero {
        n: u8,
        nonzero: bool,
        offset: i32,
    },
    /// BX.
    BranchRegister {
        m: u8,
    },
    /// BXJ.
    BranchJazelle {
        m: u8,
    },
    /// BLX to a register.
    CallRegister {
        m: u8,
    },
    /// TBB and TBH.
    BranchTable {
        n: u8,
        m: u8,
        halfwords: bool,
    },
    /// IT: the condition's code and the mask of the instructions after it.
    IfThen {
        condition: u8,
        mask: u8,
    },
    /// NOP, YIELD, WFE and the rest of the hint space.
    Hint(u8),
    /// PLD, PLDW and PLI.
    Preload {
        code: bool,
        write: bool,
        address: Address,
    },
    Barrier {
        kind: Barrier,
        option: u8,
    },
    ClearExclusive,
    Breakpoint(u16),
    Undefined(u16),
    SupervisorCall(u32),
    HypervisorCall(u16),
    MonitorCall(u8),
    /// ERET, and in T32 SUBS PC, LR.
    ExceptionReturn {
        offset: u8,
    },
    /// RFE.
    ReturnFromException {
        n: u8,
        direction: Direction,
        writeback: bool,
    },
    /// SRS.
    StoreReturnState {
        mode: u8,
        direction: Direction,
        writeback: bool,
    },
    SetEndian {
        big: bool,
    },
    /// CPS: whether the interrupts `mask` names are enabled, if any are,
    /// and the mode changed to, if one is.
    ChangeState {
        enable: Option<bool>,
        mask: u8,
        mode: Option<u8>,
    },
    /// MRS of a register other than the application's status.
    ReadSpecial {
        d: u8,
        source: Special,
    },
    /// MSR to one, or to fields of the status only privileged code has.
    WriteSpecial {
        to: Special,
        source: media::Status,
    },
    Coprocessor {
        number: u8,
        /// MRC2 and the like, which never run under a condition.
        second: bool,
        operation: Coprocessor,
    },
    Media(media::Instruction),
    Float(float::Instruction),
    Simd(simd::Instruction),
}

/// A status register, or a register of another mode, that only privileged
/// code reaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Special {
    /// The current or the saved status, with the fields a write changes.
    Status { saved: bool, fields: u8 },
    /// A banked register, by the encoding's mode and number.
    Banked { saved: bool, encoding: u8 },
    /// A special register of the M profile.
    System { number: u8, mask: u8 },
}

impl Special {
    fn banked(saved: bool, encoding: u8) -> Option<Self> {
        let named = if saved {
            matches!(encoding, 14 | 16 | 18 | 20 | 22 | 28 | 30)
        } else {
            matches!(encoding, 0..=6 | 8..=14 | 16..=23 | 28..=31)
        };
        named.then_some(Self::Banked { saved, encoding })
    }

    fn system(number: u8, mask: u8) -> Option<Self> {
        text::system_register(number).map(|_| Self::System { number, mask })
    }
}

/// The instruction at the start of `bytes`, whose words are little-endian.
/// `conditional` tells whether it is inside an IT block, where the 16-bit
/// data processing instructions leave the flags alone.
pub fn decode(bytes: &[u8], mode: ArmMode, conditional: bool) -> Option<Instruction> {
    match mode {
        ArmMode::Data => None,
        ArmMode::Arm => {
            let word = u32::from_le_bytes(*bytes.first_chunk()?);
            Some(Instruction {
                condition: Cond::from_code((word >> 28) as u8),
                thumb: false,
                size: 4,
                op: a32::decode(word)?,
            })
        }
        ArmMode::Thumb => {
            let first = u16::from_le_bytes(*bytes.first_chunk()?);
            let (size, condition, op) = if first >> 11 >= 0b11101 {
                let second = u16::from_le_bytes(*bytes.get(2..)?.first_chunk()?);
                let word = u32::from(first) << 16 | u32::from(second);
                (4, t32::branch_condition(word), t32::wide(word)?)
            } else {
                let condition = (first >> 12 == 0b1101)
                    .then(|| Cond::from_code((first >> 8) as u8 & 15))
                    .flatten();
                (2, condition, t32::narrow(first, !conditional)?)
            };
            Some(Instruction {
                condition,
                thumb: true,
                size,
                op,
            })
        }
    }
}

/// The length of the instruction at the start of `bytes`, decoded or not.
pub(in crate::lift) fn length(bytes: &[u8], mode: ArmMode) -> usize {
    match (mode, bytes) {
        (ArmMode::Thumb, [_, high, ..]) if high >> 3 < 0b11101 => 2,
        _ => 4,
    }
}

fn register(word: u32, shift: u32) -> u8 {
    ((word >> shift) & 15) as u8
}

fn bit(word: u32, shift: u32) -> bool {
    word >> shift & 1 != 0
}

/// `value`'s low `bits` bits as a signed number.
fn signed(value: u32, bits: u32) -> i32 {
    (value << (32 - bits)) as i32 >> (32 - bits)
}

/// A shift by an immediate, as `DecodeImmShift` gives it.
fn immediate_shift(kind: u32, amount: u32) -> (Shift, u8) {
    let amount = amount as u8;
    let or_32 = if amount == 0 { 32 } else { amount };
    match kind & 3 {
        0 => (Shift::Left, amount),
        1 => (Shift::Right, or_32),
        2 => (Shift::ArithmeticRight, or_32),
        _ if amount == 0 => (Shift::RotateExtend, 1),
        _ => (Shift::Rotate, amount),
    }
}

/// DSB, DMB and ISB, by the field that tells them apart.
fn barrier(kind: u32, option: u8) -> Option<Op> {
    let kind = match kind {
        4 => Barrier::Synchronization,
        5 => Barrier::Memory,
        6 => Barrier::Instruction,
        _ => return None,
    };
    Some(Op::Barrier { kind, option })
}

/// CPS from its fields: `enable` is imod, and `changes` whether it sets the mode.
fn change_state(enable: u32, mask: u8, mode: u8, changes: bool) -> Option<Op> {
    let unpredictable = (mode != 0 && !changes)
        || (enable & 2 != 0) != (mask != 0)
        || enable == 1
        || (enable == 0 && !changes);
    (!unpredictable).then_some(Op::ChangeState {
        enable: (enable != 0).then_some(enable == 2),
        mask,
        mode: changes.then_some(mode),
    })
}

/// The instructions of the coprocessor space other than those of the
/// floating-point and vector registers, which A32 and T32 encode alike.
fn coprocessor(word: u32, second: bool) -> Option<Op> {
    let number = register(word, 8);
    // These are the floating-point and vector registers, and the extensions of both.
    if matches!(number, 8..=11 | 13) {
        return None;
    }
    let load = bit(word, 20);
    let operation = match word >> 24 & 15 {
        0b1110 if bit(word, 4) => {
            let t = register(word, 12);
            Coprocessor::Transfer {
                load,
                opc1: (word >> 21) as u8 & 7,
                t: (load || t != PC).then_some(t)?,
                n: register(word, 16),
                m: register(word, 0),
                opc2: (word >> 5) as u8 & 7,
            }
        }
        0b1110 => Coprocessor::Operation {
            opc1: register(word, 20),
            d: register(word, 12),
            n: register(word, 16),
            m: register(word, 0),
            opc2: (word >> 5) as u8 & 7,
        },
        0b1100 if word >> 21 & 7 == 0b010 => {
            let (t, t2) = (register(word, 12), register(word, 16));
            if t == PC || t2 == PC || (load && t == t2) {
                return None;
            }
            Coprocessor::TransferPair {
                load,
                opc1: register(word, 4),
                t,
                t2,
                m: register(word, 0),
            }
        }
        0b1100 | 0b1101 => {
            let (before, up, writeback) = (bit(word, 24), bit(word, 23), bit(word, 21));
            let base = register(word, 16);
            if (!before && !up && !writeback) || (base == PC && writeback) {
                return None;
            }
            let value = word as u8;
            let unindexed = !before && !writeback;
            Coprocessor::Memory {
                load,
                long: bit(word, 22),
                d: register(word, 12),
                address: Address {
                    base,
                    offset: Offset::Immediate(if unindexed { 0 } else { u16::from(value) * 4 }),
                    add: up,
                    index: if unindexed {
                        Index::Offset
                    } else {
                        Index::of([before, writeback])
                    },
                },
                option: unindexed.then_some(value),
            }
        }
        _ => return None,
    };
    Some(Op::Coprocessor {
        number,
        second,
        operation,
    })
}
