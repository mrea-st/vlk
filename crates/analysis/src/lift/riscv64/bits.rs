//! The bit manipulation extensions Zba, Zbb and Zbs.

use vlk_ir::ir::{BinOp, Cond, Expr, Operation};

use super::decode::{Instruction, Op, Xlen};
use super::text::integer_name;
use super::{Lifter, WORD, low, sign_extend_word};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Bits {
    /// `(rs1 << n) + rs2`
    ShiftAdd(u8),
    /// The same with the low word of `rs1`, zero-extended.
    ShiftAddWord(u8),
    /// The low word of `rs1`, zero-extended, shifted left.
    ShiftWord,
    AndNot,
    OrNot,
    XorNot,
    Minimum,
    MinimumUnsigned,
    Maximum,
    MaximumUnsigned,
    RotateLeft,
    RotateRight,
    Clear,
    Extract,
    Invert,
    Set,
    LeadingZeros,
    TrailingZeros,
    Population,
    SignExtend {
        bytes: u8,
    },
    ZeroExtendHalf,
    /// Each byte all ones, or zero where it is zero.
    CombineBytes,
    ReverseBytes,
}

/// How much of a register an instruction works on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Extent {
    Whole,
    /// The low word, whose result is sign-extended.
    Word,
}

/// The operand past `rs1`; an amount is in `imm`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Second {
    Register,
    Amount,
    None,
}

pub(super) fn decode(word: u32, xlen: Xlen) -> Option<Instruction> {
    let field = |low: u32, bits: u32| (word >> low) & ((1 << bits) - 1);
    let wide = xlen == Xlen::Rv64;
    let (rd, function, rs1, rs2, high) = (
        field(7, 5),
        field(12, 3),
        field(15, 5),
        field(20, 5),
        field(25, 7),
    );
    let immediate = word >> 20;
    let amount = immediate & 63;
    let shifts = |op| (wide || amount < 32).then_some((op, Second::Amount, Extent::Whole));
    let (op, second, extent) = match (word & 0x7f, function) {
        (0x33 | 0x3b, 4) if high == 0x04 && rs2 == 0 && wide == (word & 8 != 0) => {
            (Bits::ZeroExtendHalf, Second::None, Extent::Whole)
        }
        (0x33, _) => {
            let op = match (high, function) {
                (0x10, 2 | 4 | 6) => Bits::ShiftAdd((function / 2) as u8),
                (0x20, 7) => Bits::AndNot,
                (0x20, 6) => Bits::OrNot,
                (0x20, 4) => Bits::XorNot,
                (0x05, 4) => Bits::Minimum,
                (0x05, 5) => Bits::MinimumUnsigned,
                (0x05, 6) => Bits::Maximum,
                (0x05, 7) => Bits::MaximumUnsigned,
                (0x30, 1) => Bits::RotateLeft,
                (0x30, 5) => Bits::RotateRight,
                (0x24, 1) => Bits::Clear,
                (0x24, 5) => Bits::Extract,
                (0x34, 1) => Bits::Invert,
                (0x14, 1) => Bits::Set,
                _ => return None,
            };
            (op, Second::Register, Extent::Whole)
        }
        (0x3b, _) if wide => match (high, function) {
            (0x04, 0) if rs2 == 0 => (Bits::ShiftAddWord(0), Second::None, Extent::Whole),
            (0x04, 0) => (Bits::ShiftAddWord(0), Second::Register, Extent::Whole),
            (0x10, 2 | 4 | 6) => (
                Bits::ShiftAddWord((function / 2) as u8),
                Second::Register,
                Extent::Whole,
            ),
            (0x30, 1) => (Bits::RotateLeft, Second::Register, Extent::Word),
            (0x30, 5) => (Bits::RotateRight, Second::Register, Extent::Word),
            _ => return None,
        },
        (0x13, 1 | 5) => match (function, immediate >> 6) {
            (1, 0x12) => shifts(Bits::Clear)?,
            (5, 0x12) => shifts(Bits::Extract)?,
            (1, 0x1a) => shifts(Bits::Invert)?,
            (1, 0x0a) => shifts(Bits::Set)?,
            (5, 0x18) => shifts(Bits::RotateRight)?,
            _ => {
                let op = match (function, immediate) {
                    (1, 0x600) => Bits::LeadingZeros,
                    (1, 0x601) => Bits::TrailingZeros,
                    (1, 0x602) => Bits::Population,
                    (1, 0x604) => Bits::SignExtend { bytes: 1 },
                    (1, 0x605) => Bits::SignExtend { bytes: 2 },
                    (5, 0x287) => Bits::CombineBytes,
                    (5, 0x6b8) if wide => Bits::ReverseBytes,
                    (5, 0x698) if !wide => Bits::ReverseBytes,
                    _ => return None,
                };
                (op, Second::None, Extent::Whole)
            }
        },
        (0x1b, 1) if wide => match immediate {
            0x600 => (Bits::LeadingZeros, Second::None, Extent::Word),
            0x601 => (Bits::TrailingZeros, Second::None, Extent::Word),
            0x602 => (Bits::Population, Second::None, Extent::Word),
            _ if immediate >> 6 == 0x02 => (Bits::ShiftWord, Second::Amount, Extent::Whole),
            _ => return None,
        },
        (0x1b, 5) if wide && high == 0x30 => (Bits::RotateRight, Second::Amount, Extent::Word),
        _ => return None,
    };
    let instruction = Instruction::new(Op::Bits { op, extent, second })
        .rd(rd)
        .rs1(rs1);
    Some(match second {
        Second::Register => instruction.rs2(rs2),
        Second::Amount => instruction.imm(i64::from(amount)),
        Second::None => instruction,
    })
}

pub(super) fn text(instruction: &Instruction, op: Bits, extent: Extent, second: Second) -> String {
    let x = integer_name;
    let word = if extent == Extent::Word { "w" } else { "" };
    let amount = if second == Second::Amount { "i" } else { "" };
    let name = match op {
        Bits::ShiftAdd(amount) => format!("sh{amount}add"),
        Bits::ShiftAddWord(0) if second == Second::None => "zext.w".to_owned(),
        Bits::ShiftAddWord(0) => "add.uw".to_owned(),
        Bits::ShiftAddWord(amount) => format!("sh{amount}add.uw"),
        Bits::ShiftWord => "slli.uw".to_owned(),
        Bits::AndNot => "andn".to_owned(),
        Bits::OrNot => "orn".to_owned(),
        Bits::XorNot => "xnor".to_owned(),
        Bits::Minimum => "min".to_owned(),
        Bits::MinimumUnsigned => "minu".to_owned(),
        Bits::Maximum => "max".to_owned(),
        Bits::MaximumUnsigned => "maxu".to_owned(),
        Bits::RotateLeft => format!("rol{word}"),
        Bits::RotateRight => format!("ror{amount}{word}"),
        Bits::Clear => format!("bclr{amount}"),
        Bits::Extract => format!("bext{amount}"),
        Bits::Invert => format!("binv{amount}"),
        Bits::Set => format!("bset{amount}"),
        Bits::LeadingZeros => format!("clz{word}"),
        Bits::TrailingZeros => format!("ctz{word}"),
        Bits::Population => format!("cpop{word}"),
        Bits::SignExtend { bytes: 1 } => "sext.b".to_owned(),
        Bits::SignExtend { .. } => "sext.h".to_owned(),
        Bits::ZeroExtendHalf => "zext.h".to_owned(),
        Bits::CombineBytes => "orc.b".to_owned(),
        Bits::ReverseBytes => "rev8".to_owned(),
    };
    let (rd, rs1) = (x(instruction.rd), x(instruction.rs1));
    match second {
        Second::None => format!("{name} {rd}, {rs1}"),
        Second::Amount => format!("{name} {rd}, {rs1}, 0x{:x}", instruction.imm),
        Second::Register => format!("{name} {rd}, {rs1}, {}", x(instruction.rs2)),
    }
}

impl Lifter<'_> {
    pub(super) fn bits(
        &mut self,
        instruction: &Instruction,
        op: Bits,
        extent: Extent,
        second: Second,
    ) {
        let word = extent == Extent::Word;
        let bits: u8 = if word || self.narrow() { 32 } else { 64 };
        let ones = if self.narrow() { WORD } else { u64::MAX };
        let a = self.operand(instruction.rs1);
        let a = if word { low(a) } else { a };
        let b = if second == Second::Amount {
            Expr::constant(instruction.imm as u64)
        } else {
            self.operand(instruction.rs2)
        };
        let not = |value: Expr| Expr::bin(BinOp::Xor, value, Expr::constant(ones));
        let count = |value: Expr| match value {
            Expr::Const(value) => Expr::constant(value & u64::from(bits - 1)),
            value => Expr::bin(BinOp::And, value, Expr::constant(u64::from(bits - 1))),
        };
        let single = |b: Expr| match count(b) {
            Expr::Const(amount) => Expr::constant(1 << amount),
            amount => Expr::bin(BinOp::Shl, Expr::constant(1), amount),
        };
        let shifted = |a: Expr, amount: u8| match amount {
            0 => a,
            amount => Expr::bin(BinOp::Shl, a, Expr::constant(amount.into())),
        };
        let select = |cond: Cond, a: Expr, b: Expr| Expr::Select {
            cond,
            lhs: Box::new(a.clone()),
            rhs: Box::new(b.clone()),
            then: Box::new(a),
            els: Box::new(b),
        };
        let value = match op {
            Bits::ShiftAdd(amount) => Expr::bin(BinOp::Add, shifted(a, amount), b),
            Bits::ShiftAddWord(0) if second == Second::None => low(a),
            Bits::ShiftAddWord(amount) => Expr::bin(BinOp::Add, shifted(low(a), amount), b),
            Bits::ShiftWord => Expr::bin(BinOp::Shl, low(a), b),
            Bits::AndNot => Expr::bin(BinOp::And, a, not(b)),
            Bits::OrNot => Expr::bin(BinOp::Or, a, not(b)),
            Bits::XorNot => not(Expr::bin(BinOp::Xor, a, b)),
            Bits::Minimum => select(Cond::Lt, a, b),
            Bits::MinimumUnsigned => select(Cond::Cc, a, b),
            Bits::Maximum => select(Cond::Gt, a, b),
            Bits::MaximumUnsigned => select(Cond::Hi, a, b),
            Bits::RotateLeft => crate::lift::rotate(a, b, bits, false),
            Bits::RotateRight => crate::lift::rotate(a, b, bits, true),
            Bits::Clear => Expr::bin(BinOp::And, a, not(single(b))),
            Bits::Extract => Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, a, count(b)),
                Expr::constant(1),
            ),
            Bits::Invert => Expr::bin(BinOp::Xor, a, single(b)),
            Bits::Set => Expr::bin(BinOp::Or, a, single(b)),
            Bits::LeadingZeros => Expr::apply(Operation::CountLeadingZeros(bits), vec![a]),
            Bits::TrailingZeros => Expr::apply(Operation::CountTrailingZeros(bits), vec![a]),
            Bits::Population => Expr::apply(Operation::PopCount(bits), vec![a]),
            Bits::SignExtend { bytes } => Expr::SignExtend {
                value: Box::new(a),
                width: bytes,
            },
            Bits::ZeroExtendHalf => Expr::bin(BinOp::And, a, Expr::constant(0xffff)),
            Bits::CombineBytes => {
                let low = Expr::constant(0x7f7f_7f7f_7f7f_7f7f & ones);
                let carried = Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::And, a.clone(), low.clone()),
                    low,
                );
                let tops = Expr::bin(
                    BinOp::And,
                    Expr::bin(BinOp::Or, carried, a),
                    Expr::constant(0x8080_8080_8080_8080 & ones),
                );
                Expr::bin(
                    BinOp::Mul,
                    Expr::bin(BinOp::Shr, tops, Expr::constant(7)),
                    Expr::constant(0xff),
                )
            }
            Bits::ReverseBytes => crate::lift::reverse_bytes(a, bits, bits / 8),
        };
        let value = if word && matches!(op, Bits::RotateLeft | Bits::RotateRight) {
            sign_extend_word(value)
        } else {
            value
        };
        self.write(instruction.rd, value);
    }
}
