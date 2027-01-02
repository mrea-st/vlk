pub mod arm32;
mod blocks;
mod build;
mod callee;
pub mod function;
mod print;
#[cfg(kani)]
mod proofs;
mod registers;
#[cfg(any(test, feature = "testing"))]
pub mod testing;

pub use blocks::Blocks;
pub use build::Origin;
pub use callee::{Callee, FloatBits, Passed, ResultRegister, Unread};
pub use function::{FunctionIr, WordPair};
pub use print::*;
pub use registers::{
    EXCEPTION, EXCHANGE, FLAG_CARRIED, FLAG_OPERANDS, PARAMETER_BASE, SELECTOR,
    SINGLE_PARAMETER_BASE, SWITCH_INDEX, TEMP_BASE, VALUE_BASE, VARIABLE_BASE, is_temp, reg_name,
    temp_id, temporaries,
};

pub mod cfg;
pub mod def_use;
pub mod frame;
pub mod memory;
pub mod semantics;
pub mod va_list;
pub mod visit;
pub mod x86;

use vlk_arch::arch::RegisterIndex;
use vlk_types::types::{CallKind, Convention, Extension, Precision, Registers};

/// How calls leave the narrow integers their callees are declared to
/// return, as the convention has the callee extend them.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct ResultExtensions {
    /// By the function a call reaches directly.
    pub callees: std::collections::BTreeMap<u64, Extension>,
    /// By the instruction of a call through a pointer whose callee the
    /// declaration of the pointer, or of the library function it reads,
    /// tells.
    pub sites: std::collections::BTreeMap<u64, Extension>,
}

impl ResultExtensions {
    /// How `stmt`, a call, leaves its primary result.
    #[must_use]
    pub fn of(&self, stmt: &Stmt) -> Option<Extension> {
        let call = stmt.call()?;
        match (call.target, &call.through) {
            (Some(target), None) => self.callees.get(&target).copied(),
            (None, Some(_)) => self.sites.get(&stmt.at?).copied(),
            _ => None,
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.callees.is_empty() && self.sites.is_empty()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    /// High 64 bits of the unsigned 128-bit widening product.
    MulHigh,
    /// High 64 bits of the signed 128-bit widening product.
    MulHighS,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Sar,
    DivS,
    ModS,
    /// Truncating unsigned division.
    DivU,
    ModU,
}

/// How two values compare, named after the condition codes a compare
/// leaves.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Cond {
    Eq,
    Ne,
    Cs,
    Cc,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
}

impl Cond {
    #[must_use]
    pub fn from_code(code: u8) -> Option<Cond> {
        Some(match code & 0xf {
            0 => Cond::Eq,
            1 => Cond::Ne,
            2 => Cond::Cs,
            3 => Cond::Cc,
            4 => Cond::Mi,
            5 => Cond::Pl,
            6 => Cond::Vs,
            7 => Cond::Vc,
            8 => Cond::Hi,
            9 => Cond::Ls,
            10 => Cond::Ge,
            11 => Cond::Lt,
            12 => Cond::Gt,
            13 => Cond::Le,
            _ => return None,
        })
    }

    /// The complementary predicate (`!gt` is `le`).
    #[must_use]
    pub fn invert(self) -> Cond {
        match self {
            Cond::Eq => Cond::Ne,
            Cond::Ne => Cond::Eq,
            Cond::Cs => Cond::Cc,
            Cond::Cc => Cond::Cs,
            Cond::Mi => Cond::Pl,
            Cond::Pl => Cond::Mi,
            Cond::Vs => Cond::Vc,
            Cond::Vc => Cond::Vs,
            Cond::Hi => Cond::Ls,
            Cond::Ls => Cond::Hi,
            Cond::Ge => Cond::Lt,
            Cond::Lt => Cond::Ge,
            Cond::Gt => Cond::Le,
            Cond::Le => Cond::Gt,
        }
    }

    /// The predicate that holds of the operands exchanged (`a < b` is
    /// `b > a`), or `None` for one of a single result's flags.
    #[must_use]
    pub fn swap(self) -> Option<Cond> {
        Some(match self {
            Cond::Eq | Cond::Ne => self,
            Cond::Cc => Cond::Hi,
            Cond::Hi => Cond::Cc,
            Cond::Cs => Cond::Ls,
            Cond::Ls => Cond::Cs,
            Cond::Lt => Cond::Gt,
            Cond::Gt => Cond::Lt,
            Cond::Ge => Cond::Le,
            Cond::Le => Cond::Ge,
            Cond::Mi | Cond::Pl | Cond::Vs | Cond::Vc => return None,
        })
    }

    #[must_use]
    pub fn text(self) -> &'static str {
        match self {
            Cond::Eq => "eq",
            Cond::Ne => "ne",
            Cond::Cs => "cs",
            Cond::Cc => "cc",
            Cond::Mi => "mi",
            Cond::Pl => "pl",
            Cond::Vs => "vs",
            Cond::Vc => "vc",
            Cond::Hi => "hi",
            Cond::Ls => "ls",
            Cond::Ge => "ge",
            Cond::Lt => "lt",
            Cond::Gt => "gt",
            Cond::Le => "le",
        }
    }
}

/// Zero, or the least or greatest value of an integer type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Limit {
    Zero,
    Least,
    Greatest,
}

impl Limit {
    /// The value in an integer of `bits`, with zeros above it.
    #[must_use]
    pub fn value(self, signed: bool, bits: u32) -> u64 {
        match (self, signed) {
            (Limit::Zero, _) | (Limit::Least, false) => 0,
            (Limit::Least, true) => 1 << (bits - 1),
            (Limit::Greatest, true) => semantics::mask(bits - 1),
            (Limit::Greatest, false) => semantics::mask(bits),
        }
    }
}

/// What a float-to-integer conversion gives for a NaN, and for a rounded
/// value below or above its integer type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Unrepresentable {
    pub nan: Limit,
    pub below: Limit,
    pub above: Limit,
}

impl Unrepresentable {
    /// The nearest end of the type, and `nan` for a NaN.
    #[must_use]
    pub const fn saturating(nan: Limit) -> Self {
        Self {
            nan,
            below: Limit::Least,
            above: Limit::Greatest,
        }
    }

    /// The same value for every input outside the type.
    #[must_use]
    pub const fn constant(limit: Limit) -> Self {
        Self {
            nan: limit,
            below: limit,
            above: limit,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Rounding {
    TowardZero,
    /// To the nearest, ties to even, as the default rounding mode does.
    NearestEven,
    /// To the nearest, ties away from zero.
    NearestAway,
    Down,
    Up,
}

/// The interval a significand is scaled into by a power of two.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum SignificandInterval {
    OneToTwo,
    /// By an even power.
    HalfToTwo,
    HalfToOne,
    ThreeQuartersToThreeHalves,
}

/// The sign given to the float chosen of two.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ChosenSign {
    First,
    Chosen,
    Positive,
    Negative,
}

/// What a reciprocal is estimated of.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Estimated {
    /// An unsigned fraction below one.
    Fraction,
    /// A single. With `flushed`, subnormals count as zeros and a NaN gives the default NaN,
    /// as always in 32-bit Advanced SIMD; without, a NaN gives itself made quiet.
    Single { flushed: bool },
    /// A double, its subnormals and NaNs treated as those of a single not flushed.
    Double,
}

/// A function the x87 unit approximates: the manual only bounds the error, and processors
/// differ in it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Approximated {
    /// These three leave a finite value of 2^63 or more in size as it is.
    Sine,
    Cosine,
    Tangent,
    /// The angle of the point with the first value as its height and the second as its width.
    ArcTangent,
    /// The first value times the logarithm to base two of the second.
    TimesLogarithm,
    /// The same of the second value and one.
    TimesLogarithmOfNext,
    /// Two to the power of the value, less one.
    PowerLessOne,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ExtendedArithmetic {
    Add,
    Sub,
    Mul,
    Div,
    /// Of the first value alone.
    Sqrt,
    /// The first value alone to an integer.
    Round(Rounding),
    /// The first value times two to the power of the second, which loses its fraction.
    Scale,
    /// What one `fprem`, or with `nearest` one `fprem1`, leaves of the first value: its
    /// remainder by the second with the quotient rounded toward zero or to nearest, or,
    /// where their exponents lie 64 or more apart, a value with the same remainder.
    PartialRemainder {
        nearest: bool,
    },
    /// The power of two in the value alone, minus infinity for zero.
    Exponent,
    /// What the value alone has besides that power: one or more and less than two in size.
    Fraction,
    Approximate(Approximated),
}

impl ExtendedArithmetic {
    /// How many values it takes.
    #[must_use]
    pub const fn values(self) -> usize {
        match self {
            Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::Scale
            | Self::PartialRemainder { .. } => 2,
            Self::Approximate(
                Approximated::ArcTangent
                | Approximated::TimesLogarithm
                | Approximated::TimesLogarithmOfNext,
            ) => 2,
            Self::Sqrt
            | Self::Round(_)
            | Self::Exponent
            | Self::Fraction
            | Self::Approximate(_) => 1,
        }
    }
}

/// An operation on values in the x87 80-bit format, each given as its
/// significand and its sign and exponent.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ExtendedOp {
    /// The significand of the result, rounded to the 64 bits of the format, to
    /// nearest, ties to even.
    Significand(ExtendedArithmetic),
    /// The sign and exponent of the same result.
    Top(ExtendedArithmetic),
    /// The significand of a signed 64-bit integer, which the format holds
    /// exactly.
    IntegerSignificand,
    IntegerTop,
    /// The signed integer of `bits` bits, the lowest one where it has none.
    ToInteger {
        bits: u8,
        rounding: Rounding,
    },
    Equal,
    Less,
    LessEqual,
    Unordered,
    /// How the first value relates to the second, as the condition bits of the
    /// x87 status word: 0 for greater, C0 for less, C3 for equal, and those
    /// with C2 for unordered.
    Relation,
    /// The condition bits [`ExtendedArithmetic::PartialRemainder`] leaves: C2 where the
    /// remainder is not reached, or else the low bits of the quotient in C0, C3 and C1.
    RemainderStatus {
        nearest: bool,
    },
    /// The condition bits that tell what a value is: its sign in C1, and C0 for a NaN, C2 for
    /// a normal number, C3 for zero, C0 and C2 for infinity, C2 and C3 for a subnormal, and
    /// none for an encoding without a value.
    Class,
}

/// The values of [`ExtendedOp::Relation`]: greater, less, equal, unordered.
pub const RELATIONS: [u64; 4] = [0, 0x100, 0x4000, 0x4500];

/// The condition bits C0 to C3 of the x87 status word.
pub const CONDITION_BITS: u64 = 0x4700;

/// Which AES round: encryption or decryption, and whether it is the last,
/// which leaves out mixing the columns.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum AesRound {
    Encrypt,
    EncryptLast,
    Decrypt,
    DecryptLast,
    MixColumns,
    InverseMixColumns,
}

/// The function of b, c and d in a round of SHA-1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Sha1Function {
    Choose,
    Parity,
    Majority,
}

/// What is true at a place of the second of two strings.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum StringRelation {
    /// Its element is one of the first string's.
    Any,
    /// Its element is within one of the ranges the first string's pairs give.
    Ranges,
    /// Both strings have the same element there, or have ended.
    Each,
    /// The first string stands there, or as much of it as there is room for.
    Within,
}

/// The places where the answer is turned around.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Inverted {
    Never,
    Always,
    /// Those before the end of the second string.
    InString,
}

/// How two strings of elements of `bits` in 128 bits each are compared.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct StringsCompared {
    pub relation: StringRelation,
    pub bits: u8,
    pub signed: bool,
    pub inverted: Inverted,
}

/// An operation on each pair of lanes of two vectors' halves.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum LaneOp {
    Add,
    Sub,
    /// The low half of the product.
    Mul,
    /// All ones where the comparison holds, zero where it does not.
    Equal,
    GreaterSigned,
    GreaterUnsigned,
    GreaterEqualSigned,
    GreaterEqualUnsigned,
    MinSigned,
    MinUnsigned,
    MaxSigned,
    MaxUnsigned,
    /// Each lane of the first shifted by the second argument, the same count
    /// for every lane; a count of the lane width or more clears the lane, or
    /// fills it with its sign.
    ShiftLeft,
    ShiftRight,
    ShiftRightSigned,
    /// Signed low byte of each second-source lane: left if positive,
    /// logical right if negative; shifts beyond the lane produce zero.
    ShiftVariableUnsigned,
    /// The same, but arithmetic right, which fills the lane with its sign.
    ShiftVariableSigned,
    /// Each lane rotated left by the count in the same lane of the second, which wraps at
    /// the width of the lane.
    RotateLeft,
    /// Sums and differences held at the lane's limits instead of wrapping.
    AddSaturatingSigned,
    AddSaturatingUnsigned,
    SubSaturatingSigned,
    SubSaturatingUnsigned,
    /// The unsigned mean, rounded up.
    Average,
    /// The high half of the full product.
    MulHighSigned,
    MulHighUnsigned,
    /// The low and the high half of the product of two polynomials over GF(2), whose
    /// partial products are added without a carry.
    MulCarryless,
    MulHighCarryless,
    /// The set bits of each lane of the first argument; the second is unused.
    PopCount,
    /// The leading zeros of each lane of the first argument; the second is
    /// unused.
    CountLeadingZeros,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum StringFunction {
    /// The number of bytes before the terminating zero.
    Length,
    /// A signed number whose sign orders two strings.
    Compare,
    /// The same of no more bytes than the third argument says.
    CompareCounted,
    /// The address of the first byte equal to the second argument, or zero where the string
    /// ends before one.
    Find,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Operation {
    /// IEEE arithmetic, rounding to nearest.
    FloatAdd(Precision),
    FloatSub(Precision),
    FloatMul(Precision),
    FloatDiv(Precision),
    FloatSqrt(Precision),
    /// The sign flipped or cleared, NaNs included.
    FloatNegate(Precision),
    /// The sign of a number flipped; a NaN stays as it is.
    FloatNegateNumber(Precision),
    FloatAbs(Precision),
    /// `a * b + c`, rounded once.
    FloatMulAdd(Precision),
    /// The first operand times two to the power of the largest integer not above the second.
    /// An infinite power gives an infinity or zero for a quiet NaN too.
    FloatScale(Precision),
    /// The smaller of two floats, or the `larger`; of two zeros the negative one is
    /// the smaller. A NaN gives the NaN a sum of the two does, but with `numbers` a
    /// quiet one gives the other operand.
    FloatExtreme {
        precision: Precision,
        larger: bool,
        numbers: bool,
    },
    /// The float with the smaller of two values or, with `absolute`, magnitudes, or the
    /// `larger`; where they are equal, the negative one is the smaller. A quiet NaN gives the
    /// other operand, and a signaling one itself, made quiet, with the sign it has.
    FloatChoice {
        precision: Precision,
        larger: bool,
        absolute: bool,
        sign: ChosenSign,
    },
    /// The exponent of a float as one, as if none were subnormal: of a zero the negative
    /// infinity, and of an infinity the positive one.
    FloatExponent(Precision),
    /// A float times the power of two that brings it into the interval; one for a zero or an
    /// infinity. It has the sign of the float, or none with `positive`, and is the default
    /// NaN for one below zero with `refused`.
    FloatSignificand {
        precision: Precision,
        interval: SignificandInterval,
        positive: bool,
        refused: bool,
    },
    /// The bits of a float, of the second operand, or of a constant, as the four bits of the
    /// table in the last operand say that the class of the second operand selects. What the
    /// table's 2 gives for a number, the manual leaves open: only a NaN may select it.
    FloatFixup(Precision),
    /// One when the comparison holds and zero otherwise; a NaN makes the
    /// ordered comparisons false and `FloatUnordered` true.
    FloatEqual(Precision),
    FloatLess(Precision),
    FloatLessEqual(Precision),
    FloatUnordered(Precision),
    /// An integer of `bits` as a float.
    IntToFloat {
        signed: bool,
        bits: u8,
        to: Precision,
    },
    /// A float rounded to an integer of `bits`; a NaN, or a rounded value
    /// outside the integer type, gives what `invalid` names.
    FloatToInt {
        signed: bool,
        bits: u8,
        from: Precision,
        invalid: Unrepresentable,
        rounding: Rounding,
    },
    /// A float rounded to an integral float.
    FloatRound(Precision, Rounding),
    /// An operation whose result is not rounded to nearest, ties to even, as those of the
    /// others are: [`Operation::rounded`] makes it.
    Rounded {
        operation: RoundedOperation,
        rounding: Rounding,
    },
    FloatConvert {
        from: Precision,
        to: Precision,
    },
    /// Lanes of `bits` in two 64-bit halves, combined pair by pair.
    Lanes(LaneOp, u8),
    /// The lanes of `bits` in the low (or high) 32 bits of two halves, taken
    /// in turn, the first argument's first.
    InterleaveLow(u8),
    InterleaveHigh(u8),
    /// The lanes of `bits` in the low (or, when `high` is set, high) 32 bits
    /// of a half, each extended to twice `bits`.
    Widen {
        bits: u8,
        signed: bool,
        high: bool,
    },
    /// The lanes of `from` bits in two halves, each cut to its low half of
    /// the bits, the first argument's first.
    Narrow(u8),
    /// The top bit of each lane of `bits` in a half, lowest lane first.
    SignBits(u8),
    /// The sum of the lanes of `bits` in two halves, wrapping at `bits`.
    SumLanes(u8),
    /// The signed lanes of `from` bits in two halves narrowed to half as
    /// many bits, held at the narrow lane's limits: signed ones, or
    /// unsigned ones when `unsigned` is set. The first argument's come first.
    Pack {
        from: u8,
        unsigned: bool,
    },
    /// The signed 16-bit lanes of two halves multiplied pair by pair, each
    /// two neighbouring products summed into a 32-bit lane.
    MultiplyAddPairs,
    /// The sum of the absolute differences of the bytes of two halves.
    SumAbsoluteDifferences,
    /// The values a function returns in several registers, the first in the
    /// return register; as a value, the first.
    Results,
    /// The target's `long double` made of its two 64-bit halves, in the order
    /// memory holds them: of the x87 format the significand, and the sign
    /// and exponent. As a value, the first half.
    LongDouble,
    /// The argument list at the address in the argument, or for a list that
    /// is a pointer the pointer itself, as a call takes it: that value.
    VaList,
    /// The address in the argument, of the argument list there, which a call may move on.
    VaListAddress,
    /// What a C string function gives for the strings at its arguments.
    String(StringFunction),
    /// Two strings, each its low and its high half and how many elements it has: one bit for
    /// each place of the second, the first place lowest.
    CompareStrings(StringsCompared),
    /// What a register holds after a call that changes it without returning
    /// anything in it: no value the code may rely on. It takes no
    /// arguments, and the interpreter reads it as zero.
    Undefined,
    /// The sum of the lanes of `bits` in two halves, each extended first,
    /// in twice `bits`.
    SumLanesLong {
        bits: u8,
        signed: bool,
    },
    /// A CRC-32 step: the checksum in the first argument updated with the
    /// low `bits` of the second, bit-reflected, by the ISO-HDLC polynomial
    /// or, when `castagnoli` is set, Castagnoli's.
    Crc32 {
        castagnoli: bool,
        bits: u8,
    },
    /// The bits of the first argument at the ones of the second, gathered at
    /// the low end in their order.
    GatherBits,
    /// The low bits of the first argument spread, in their order, over the
    /// ones of the second.
    ScatterBits,
    /// The number whose 16 decimal digits are the four-bit groups of the operand.
    FromDecimal,
    /// The last 16 decimal digits of the operand, each in four bits.
    ToDecimal,
    /// Counts over the low `bits`; a zero value counts `bits`.
    CountLeadingZeros(u8),
    CountTrailingZeros(u8),
    PopCount(u8),
    ReverseBits(u8),
    /// One AES round on a 128-bit state and round key, each given as its
    /// low and high halves: the half of the new state `high` names.
    Aes {
        round: AesRound,
        high: bool,
    },
    /// Four rounds of SHA-1 on the words a to d in two halves, the first lowest, on e and on
    /// four sums of a word and its round's constant: the half of the new a to d.
    Sha1 {
        function: Sha1Function,
        high: bool,
    },
    /// `rounds` of SHA-256 on the words a to h in four halves, the first lowest, and on as
    /// many sums of a word and its round's constant: the half `part` of the new a to h.
    Sha256 {
        rounds: u8,
        part: u8,
    },
    /// The lanes of `bits` of the first argument each choosing, by its low
    /// bits, a lane of the table the other arguments hold: `tables` halves
    /// of 64 bits, lowest first.
    Permute {
        bits: u8,
        tables: u8,
    },
    /// For each byte of the first argument the byte it numbers of the table the arguments
    /// after the second hold, `tables` halves of 64 bits, lowest first; one past the table
    /// gives the byte at the same place of the second argument.
    Lookup {
        tables: u8,
    },
    /// Each byte of the first argument multiplied, as a vector over GF(2),
    /// by the 8 by 8 bit matrix in the second, then combined by exclusive or
    /// with the constant.
    Gf2Affine(u8),
    /// The lanes of `bits` the mask in the first argument selects from the
    /// `parts` halves that follow, packed toward the lowest: the half
    /// `position` of the packed lanes, its lanes past the selected ones
    /// from the last argument.
    Compress {
        bits: u8,
        parts: u8,
        position: u8,
    },
    /// The inverse: the lowest lanes of the `parts` halves, as many as the mask selects,
    /// in the places it selects, in their order. The result is the half `position` of
    /// them, its other lanes from the last argument.
    Expand {
        bits: u8,
        parts: u8,
        position: u8,
    },
    /// Each of the low `64 / bits` bits of the argument spread over a lane of
    /// `bits`: all ones where it is set, zero where not.
    LaneMask(u8),
    /// A dividend of twice `bits`, given as its high and low halves, divided
    /// by a divisor of `bits`: the quotient, or the remainder. A divisor of
    /// zero, or a quotient too wide for `bits`, faults.
    WideDivide {
        signed: bool,
        remainder: bool,
        bits: u8,
    },
    /// The half-precision float in the low 16 bits as a float of the
    /// precision, exactly; a NaN stays one, with `quiet` made quiet, its
    /// payload at the top of the wider fraction.
    HalfToFloat {
        to: Precision,
        quiet: bool,
    },
    /// A float of the precision rounded to nearest, ties to even, to half
    /// precision in the low 16 bits; a value too large gives an infinity,
    /// and a NaN a quiet NaN keeping the top of its payload.
    FloatToHalf(Precision),
    /// The significand, its integer bit explicit, of a float of the precision
    /// widened to the x87 80-bit format, exactly; a NaN keeps its payload at the
    /// top, and with `quiet`, as a load on the register stack, becomes quiet.
    ExtendSignificand {
        from: Precision,
        quiet: bool,
    },
    /// The sign and the 15-bit exponent of the same value, in the low 16 bits.
    ExtendTop(Precision),
    /// The 80-bit value of a significand and, in the low 16 bits of the second
    /// argument, a sign and exponent, rounded to nearest, ties to even, to a
    /// float of the precision; an encoding of no value gives the default NaN,
    /// and any other NaN a quiet one keeping the top of its payload.
    RoundExtended(Precision),
    /// The same float, a NaN made quiet.
    FloatQuiet(Precision),
    Extended(ExtendedOp),
    /// The sum of two quadruple floats of IEEE 754, each given as its low and high halves,
    /// rounded to nearest, ties to even: the half `high` names. A NaN is the first operand
    /// that is one, made quiet.
    QuadAdd {
        high: bool,
    },
    /// The estimate Advanced SIMD gives, to 8 bits, of the reciprocal or,
    /// with `square_root`, of the reciprocal square root.
    ReciprocalEstimate {
        square_root: bool,
        of: Estimated,
    },
    /// The factor by which a Newton step corrects an estimate of a reciprocal, `2 - a * b`,
    /// or with `square_root` of a reciprocal square root, `(3 - a * b) / 2`, rounded once.
    /// An infinity times zero counts as zero.
    ReciprocalStep {
        precision: Precision,
        square_root: bool,
    },
}

impl Operation {
    /// The same with its result rounded so, where it rounds to nearest and is not exact.
    #[must_use]
    pub fn rounded(self, rounding: Rounding) -> Self {
        if rounding == Rounding::NearestEven {
            return self;
        }
        let operation = match self {
            Operation::FloatAdd(p) => RoundedOperation::Add(p),
            Operation::FloatSub(p) => RoundedOperation::Subtract(p),
            Operation::FloatMul(p) => RoundedOperation::Multiply(p),
            Operation::FloatDiv(p) => RoundedOperation::Divide(p),
            Operation::FloatSqrt(p) => RoundedOperation::SquareRoot(p),
            Operation::FloatMulAdd(p) => RoundedOperation::MultiplyAdd(p),
            Operation::FloatScale(p) => RoundedOperation::Scale(p),
            Operation::FloatConvert {
                from: Precision::Double,
                to: Precision::Single,
            } => RoundedOperation::Narrow,
            Operation::FloatToHalf(from) => RoundedOperation::ToHalf(from),
            Operation::IntToFloat { signed, bits, to } if bits > 32 || to == Precision::Single => {
                RoundedOperation::FromInteger { signed, bits, to }
            }
            _ => return self,
        };
        Operation::Rounded {
            operation,
            rounding,
        }
    }

    #[must_use]
    pub fn result_precision(self) -> Option<Precision> {
        match self {
            Operation::Rounded { operation, .. } => operation.result(),
            Operation::FloatAdd(p)
            | Operation::FloatSub(p)
            | Operation::FloatMul(p)
            | Operation::FloatDiv(p)
            | Operation::FloatSqrt(p)
            | Operation::FloatNegate(p)
            | Operation::FloatNegateNumber(p)
            | Operation::FloatAbs(p)
            | Operation::FloatRound(p, _)
            | Operation::FloatMulAdd(p)
            | Operation::FloatScale(p)
            | Operation::FloatExtreme { precision: p, .. }
            | Operation::FloatChoice { precision: p, .. }
            | Operation::FloatExponent(p)
            | Operation::FloatSignificand { precision: p, .. }
            | Operation::ReciprocalStep { precision: p, .. }
            | Operation::IntToFloat { to: p, .. }
            | Operation::FloatConvert { to: p, .. }
            | Operation::RoundExtended(p)
            | Operation::FloatQuiet(p) => Some(p),
            _ => None,
        }
    }

    #[must_use]
    pub fn argument_precision(self) -> Option<Precision> {
        match self {
            Operation::Rounded { operation, .. } => operation.nearest().argument_precision(),
            Operation::FloatAdd(p)
            | Operation::FloatSub(p)
            | Operation::FloatMul(p)
            | Operation::FloatDiv(p)
            | Operation::FloatSqrt(p)
            | Operation::FloatNegate(p)
            | Operation::FloatNegateNumber(p)
            | Operation::FloatAbs(p)
            | Operation::FloatRound(p, _)
            | Operation::FloatMulAdd(p)
            | Operation::FloatScale(p)
            | Operation::FloatExtreme { precision: p, .. }
            | Operation::FloatChoice { precision: p, .. }
            | Operation::FloatExponent(p)
            | Operation::FloatSignificand { precision: p, .. }
            | Operation::ReciprocalStep { precision: p, .. }
            | Operation::FloatEqual(p)
            | Operation::FloatLess(p)
            | Operation::FloatLessEqual(p)
            | Operation::FloatUnordered(p)
            | Operation::FloatToInt { from: p, .. }
            | Operation::FloatConvert { from: p, .. }
            | Operation::ExtendSignificand { from: p, .. }
            | Operation::ExtendTop(p)
            | Operation::FloatQuiet(p) => Some(p),
            _ => None,
        }
    }

    /// Whether it computes with floats.
    #[must_use]
    pub fn on_floats(self) -> bool {
        self.result_precision().is_some()
            || self.argument_precision().is_some()
            || matches!(
                self,
                Operation::Extended(_)
                    | Operation::HalfToFloat { .. }
                    | Operation::QuadAdd { .. }
                    | Operation::FloatToHalf(_)
                    | Operation::FloatFixup(_)
                    | Operation::Rounded { .. }
            )
    }

    /// Whether it works on the lanes of vectors.
    #[must_use]
    pub fn on_lanes(self) -> bool {
        matches!(
            self,
            Operation::Lanes(..)
                | Operation::InterleaveLow(_)
                | Operation::InterleaveHigh(_)
                | Operation::Widen { .. }
                | Operation::Narrow(_)
                | Operation::SignBits(_)
                | Operation::LaneMask(_)
                | Operation::SumLanes(_)
                | Operation::Pack { .. }
                | Operation::MultiplyAddPairs
                | Operation::SumAbsoluteDifferences
                | Operation::SumLanesLong { .. }
                | Operation::Permute { .. }
                | Operation::Lookup { .. }
                | Operation::Compress { .. }
                | Operation::Expand { .. }
                | Operation::CompareStrings(_)
        )
    }

    /// Whether processors differ in the result, so that no constant stands for it.
    #[must_use]
    pub fn is_approximate(self) -> bool {
        matches!(
            self,
            Self::Extended(
                ExtendedOp::Significand(ExtendedArithmetic::Approximate(_))
                    | ExtendedOp::Top(ExtendedArithmetic::Approximate(_))
            )
        )
    }

    /// How many operands the operation takes; none for one that takes any
    /// number.
    #[must_use]
    pub fn arity(self) -> Option<usize> {
        Some(match self {
            Operation::Results => return None,
            Operation::Rounded { operation, .. } => return operation.nearest().arity(),
            Operation::FloatSqrt(_)
            | Operation::FloatNegate(_)
            | Operation::FloatNegateNumber(_)
            | Operation::FloatAbs(_)
            | Operation::FloatRound(..)
            | Operation::FloatExponent(_)
            | Operation::FloatSignificand { .. }
            | Operation::IntToFloat { .. }
            | Operation::FloatToInt { .. }
            | Operation::FloatConvert { .. }
            | Operation::CountLeadingZeros(_)
            | Operation::CountTrailingZeros(_)
            | Operation::PopCount(_)
            | Operation::ReverseBits(_)
            | Operation::Widen { .. }
            | Operation::SignBits(_)
            | Operation::LaneMask(_)
            | Operation::FromDecimal
            | Operation::ToDecimal
            | Operation::HalfToFloat { .. }
            | Operation::FloatToHalf(_)
            | Operation::VaList
            | Operation::VaListAddress
            | Operation::ExtendSignificand { .. }
            | Operation::ExtendTop(_)
            | Operation::FloatQuiet(_)
            | Operation::ReciprocalEstimate { .. } => 1,
            Operation::Permute { tables, .. } => 1 + usize::from(tables),
            Operation::Lookup { tables } => 2 + usize::from(tables),
            Operation::Sha1 { .. } => 5,
            Operation::CompareStrings(_) => 6,
            Operation::Sha256 { rounds, .. } => 4 + usize::from(rounds / 2),
            Operation::LongDouble => 2,
            Operation::Compress { parts, .. } | Operation::Expand { parts, .. } => {
                2 + usize::from(parts)
            }
            Operation::Undefined => 0,
            Operation::String(StringFunction::Length) => 1,
            Operation::FloatMulAdd(_)
            | Operation::FloatFixup(_)
            | Operation::String(StringFunction::CompareCounted) => 3,
            Operation::Aes { .. } | Operation::QuadAdd { .. } => 4,
            Operation::WideDivide { .. } => 3,
            Operation::Extended(op) => match op {
                ExtendedOp::IntegerSignificand | ExtendedOp::IntegerTop => 1,
                ExtendedOp::ToInteger { .. } | ExtendedOp::Class => 2,
                ExtendedOp::Significand(op) | ExtendedOp::Top(op) => 2 * op.values(),
                _ => 4,
            },
            _ => 2,
        })
    }
}

/// Two are equal where they compute the same value from the same registers and memory,
/// wherever their constants come from; [`Expr::same_origins`] tells those apart.
#[derive(Debug, Clone, Eq, serde::Serialize, serde::Deserialize)]
pub enum Expr {
    Reg {
        index: RegisterIndex,
        width: u8,
    },
    Const(u64, Origin),
    /// `lhs op rhs` on the low `width` bits of each, zeros above them in the result.
    ///
    /// Each value has one form. `Sar`, `DivS` and `ModS` read a sign at their width and
    /// stand at any; every other operation stands at 64, with a mask around the operands
    /// or the result that a narrower one cuts. So a rotate is the `Or` of two shifts, and
    /// the high half of a 32-bit product a shift of the whole product: `MulHigh` and
    /// `MulHighS` give the upper 64 of 128 bits only. [`Expr::op`] and [`Expr::bin`]
    /// write this form from any width, and [`FunctionIr::misformed`] finds what breaks it.
    Bin {
        op: BinOp,
        width: u8,
        #[serde(deserialize_with = "vlk_base::nesting::deserialize")]
        lhs: Box<Expr>,
        #[serde(deserialize_with = "vlk_base::nesting::deserialize")]
        rhs: Box<Expr>,
    },
    Load {
        #[serde(deserialize_with = "vlk_base::nesting::deserialize")]
        addr: Box<Expr>,
        width: u8,
        signed: bool,
    },
    SignExtend {
        #[serde(deserialize_with = "vlk_base::nesting::deserialize")]
        value: Box<Expr>,
        width: u8,
    },
    Select(#[serde(deserialize_with = "vlk_base::nesting::deserialize")] Box<Select>),
    Apply {
        op: Operation,
        #[serde(deserialize_with = "vlk_base::nesting::deserialize")]
        args: Box<[Expr]>,
    },
}

/// `then` where `cond` holds of the low `width` bits of `lhs` and `rhs`, else `els`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Select {
    pub cond: Cond,
    pub width: u8,
    pub lhs: Expr,
    pub rhs: Expr,
    pub then: Expr,
    pub els: Expr,
}

impl Select {
    /// Whether `other` chooses by the same condition.
    #[must_use]
    pub fn chooses_as(&self, other: &Self) -> bool {
        (self.cond, self.width) == (other.cond, other.width)
            && self.lhs == other.lhs
            && self.rhs == other.rhs
    }
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        self.parts() == other.parts()
            && match (self, other) {
                (Expr::Bin { lhs, rhs, .. }, Expr::Bin { lhs: l, rhs: r, .. }) => {
                    lhs == l && rhs == r
                }
                _ => visit::children(self).into_iter().eq(visit::children(other)),
            }
    }
}

impl std::hash::Hash for Expr {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.parts().hash(state);
        visit::for_each_child(self, |child| child.hash(state));
    }
}

/// An expression without its operands and the origin of a constant.
#[derive(PartialEq, Eq, Hash)]
pub enum Parts {
    Reg(RegisterIndex, u8),
    Const(u64),
    Bin(BinOp, u8),
    Load(u8, bool),
    SignExtend(u8),
    Select(Cond, u8),
    Apply(Operation),
}

impl Expr {
    #[must_use]
    pub fn as_select(&self) -> Option<&Select> {
        match self {
            Expr::Select(select) => Some(select),
            _ => None,
        }
    }

    pub fn as_select_mut(&mut self) -> Option<&mut Select> {
        match self {
            Expr::Select(select) => Some(select),
            _ => None,
        }
    }

    #[must_use]
    pub fn parts(&self) -> Parts {
        match *self {
            Expr::Reg { index, width } => Parts::Reg(index, width),
            Expr::Const(value, _) => Parts::Const(value),
            Expr::Bin { op, width, .. } => Parts::Bin(op, width),
            Expr::Load { width, signed, .. } => Parts::Load(width, signed),
            Expr::SignExtend { width, .. } => Parts::SignExtend(width),
            Expr::Select(ref select) => Parts::Select(select.cond, select.width),
            Expr::Apply { op, .. } => Parts::Apply(op),
        }
    }

    /// Whether the constants of two equal expressions come from the same places.
    #[must_use]
    pub fn same_origins(&self, other: &Self) -> bool {
        match (self, other) {
            (Expr::Const(_, origin), Expr::Const(_, other)) => origin == other,
            _ => visit::children(self)
                .into_iter()
                .zip(visit::children(other))
                .all(|(child, other)| child.same_origins(other)),
        }
    }

    /// Keeps the origins an equal expression agrees on, now that this one stands for both.
    /// Tells whether that changed any.
    pub fn join_origins(&mut self, other: &Self) -> bool {
        if let (Expr::Const(_, origin), Expr::Const(_, other)) = (&mut *self, other) {
            return cfg::replace(origin, origin.either(*other));
        }
        let mut changed = false;
        for (child, other) in visit::children_mut(self)
            .into_iter()
            .zip(visit::children(other))
        {
            changed |= child.join_origins(other);
        }
        changed
    }

    #[must_use]
    pub fn apply(op: Operation, args: Vec<Expr>) -> Self {
        debug_assert!(
            op.arity().is_none_or(|count| count == args.len()),
            "{op:?} does not take {} operands",
            args.len()
        );
        // Comparing or subtracting a value's lanes with themselves, as `pcmpeqd x, x`
        // does to set every bit, reads nothing of them.
        if let (Operation::Lanes(lane, _), [a, b]) = (op, args.as_slice())
            && a == b
            && !visit::reads_memory(a)
            && !visit::faults(a)
        {
            match lane {
                LaneOp::Equal | LaneOp::GreaterEqualSigned | LaneOp::GreaterEqualUnsigned => {
                    return Expr::number(u64::MAX);
                }
                LaneOp::Sub | LaneOp::GreaterSigned | LaneOp::GreaterUnsigned => {
                    return Expr::number(0);
                }
                _ => {}
            }
        }
        Expr::Apply {
            op,
            args: args.into(),
        }
    }

    #[must_use]
    pub fn reg(index: RegisterIndex, width: u8) -> Self {
        Expr::Reg { index, width }
    }

    /// The operation on whole values. One that reads the sign of an operand states its
    /// width with [`Expr::op`].
    #[must_use]
    pub fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Self {
        debug_assert!(!op.reads_sign(), "{op:?} without a width");
        Expr::op(op, 64, lhs, rhs)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Via {
    pub table: Table,
    /// The slot's index in the table: from the address point of a C++
    /// table, among the methods of a Rust or Go one.
    pub slot: u64,
    /// For a call left indirect, the functions the slot holds in the
    /// tables it may read.
    pub candidates: Vec<u64>,
    /// The class the function declares for the object whose C++ table it reads.
    pub class: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Table {
    /// A C++ virtual table, read through the object.
    Vtable,
    /// A Rust trait object's table: drop, size, align, then the methods.
    TraitObject,
    /// A Go interface table: interface, type, hash, then the methods.
    Itab,
    /// A Go function value, whose first word is the code.
    FuncValue,
    /// A pointer in constant data, at the address `slot` holds.
    Pointer,
    /// A pointer in data the program may write, at the address `slot` holds. Its
    /// candidate is what it holds first.
    Variable,
    /// A register holding the code address itself.
    Register,
}

impl Via {
    pub fn describe(&self, name: &dyn Fn(u64) -> String) -> String {
        let place = match self.table {
            Table::Vtable => format!("vtable slot {}", self.slot),
            Table::TraitObject => format!("trait object method {}", self.slot),
            Table::Itab => format!("itab method {}", self.slot),
            Table::FuncValue => "func value".to_owned(),
            Table::Pointer => format!("pointer at 0x{:x}", self.slot),
            Table::Variable => format!("pointer at 0x{:x}, at first", self.slot),
            Table::Register => "register".to_owned(),
        };
        if self.candidates.is_empty() {
            return place;
        }
        let names: Vec<String> = self.candidates.iter().map(|addr| name(*addr)).collect();
        let separator = if self.table == Table::Variable {
            ""
        } else {
            ":"
        };
        format!("{place}{separator} {}", names.join(", "))
    }
}

/// A register as the destination of a write, with the width in bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct RegRef {
    pub index: RegisterIndex,
    pub width: u8,
}

impl RegRef {
    #[must_use]
    pub const fn new(index: RegisterIndex, width: u8) -> Self {
        Self { index, width }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct CallOutput {
    pub register: RegisterIndex,
    pub dest: RegRef,
}

impl CallOutput {
    /// All 64 bits of `register`, left there.
    #[must_use]
    pub fn whole(register: RegisterIndex) -> Self {
        Self {
            register,
            dest: RegRef {
                index: register,
                width: 64,
            },
        }
    }
}

#[must_use]
pub fn fallback_call_outputs(
    convention: Convention,
    isa: vlk_base::target::Isa,
    clobbers: Option<Registers>,
) -> Vec<CallOutput> {
    let clobbered = convention.clobbered_by(clobbers);
    convention
        .integer_results()
        .iter()
        .chain(convention.float_results())
        .copied()
        .filter(|register| clobbered.contains(*register))
        .map(|register| CallOutput {
            register,
            dest: RegRef {
                index: register,
                width: vlk_arch::arch::register_bits(isa, register),
            },
        })
        .collect()
}

/// What [`Operation::Rounded`] rounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum RoundedOperation {
    Add(Precision),
    Subtract(Precision),
    Multiply(Precision),
    Divide(Precision),
    SquareRoot(Precision),
    /// `a * b + c`.
    MultiplyAdd(Precision),
    Scale(Precision),
    /// A double to a single.
    Narrow,
    /// To half precision.
    ToHalf(Precision),
    FromInteger {
        signed: bool,
        bits: u8,
        to: Precision,
    },
}

impl RoundedOperation {
    /// The same rounded to nearest, ties to even.
    #[must_use]
    pub fn nearest(self) -> Operation {
        match self {
            Self::Add(p) => Operation::FloatAdd(p),
            Self::Subtract(p) => Operation::FloatSub(p),
            Self::Multiply(p) => Operation::FloatMul(p),
            Self::Divide(p) => Operation::FloatDiv(p),
            Self::SquareRoot(p) => Operation::FloatSqrt(p),
            Self::MultiplyAdd(p) => Operation::FloatMulAdd(p),
            Self::Scale(p) => Operation::FloatScale(p),
            Self::Narrow => Operation::FloatConvert {
                from: Precision::Double,
                to: Precision::Single,
            },
            Self::ToHalf(from) => Operation::FloatToHalf(from),
            Self::FromInteger { signed, bits, to } => Operation::IntToFloat { signed, bits, to },
        }
    }

    /// The precision of the result; none for a half.
    #[must_use]
    pub fn result(self) -> Option<Precision> {
        Some(match self {
            Self::Add(p)
            | Self::Subtract(p)
            | Self::Multiply(p)
            | Self::Divide(p)
            | Self::SquareRoot(p)
            | Self::MultiplyAdd(p)
            | Self::Scale(p)
            | Self::FromInteger { to: p, .. } => p,
            Self::Narrow => Precision::Single,
            Self::ToHalf(_) => return None,
        })
    }
}

/// An access of the `PowerPC` floating-point status and control register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum FloatStatus {
    /// Into the output (`mffs`).
    Read,
    /// The four-bit fields set here, the lowest bit for the last, from the
    /// low word of the input (`mtfsf`).
    Fields(u8),
    /// One bit, numbered from the most significant (`mtfsb0`, `mtfsb1`).
    Bit { bit: u8, set: bool },
}

/// A machine operation the IR keeps whole, with inputs and outputs,
/// instead of expressing it in assignments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum MachineInstruction {
    /// `AArch64` system register encoded as o0:op1:CRn:CRm:op2. A read that sets the
    /// zero flag gives it as a second output, one or zero.
    ArmSystem {
        register: u16,
        write: bool,
    },
    /// A RISC-V control and status register read into the output and then
    /// written (`change` 1), or with the input's bits set (2) or cleared
    /// (3). There is no input when the instruction only reads, and no
    /// output when it discards the old value.
    RiscvCsr {
        register: u16,
        change: u8,
    },
    /// A MIPS float control register read into the output (`cfc1`), or
    /// written with the input (`ctc1`).
    MipsFloatControl {
        register: u8,
        write: bool,
    },
    /// The 32-bit ARM floating-point status and control register read into
    /// the output (`vmrs`), or written with the input (`vmsr`).
    ArmFloatStatus {
        write: bool,
    },
    /// Another system register of the 32-bit ARM floating-point unit, by its number, read
    /// into the output or written with the input. [`arm32::float_register`] names it.
    ArmFloatSystem {
        register: u8,
        write: bool,
    },
    /// A thread register of 32-bit ARM read into the output, by the number that ends its
    /// name in the system coprocessor (`c13, c0`): 2 is the one programs may write, where
    /// Windows keeps its thread block, and 3 the thread pointer of other systems.
    ArmThreadRegister {
        number: u8,
    },
    /// A status or banked register of 32-bit ARM read into the output (`mrs`) or written with
    /// the input (`msr`). The flags among its bits also have registers of their own, which the
    /// statements after it write.
    ArmSpecial {
        register: arm32::Special,
        write: bool,
    },
    /// CPS of 32-bit ARM.
    ArmStateChange(arm32::StateChange),
    /// An access of a coprocessor of 32-bit ARM by its number; `second` for the forms such as
    /// `mrc2`. The inputs are the registers sent or the address, the outputs those received.
    ArmCoprocessor {
        number: u8,
        second: bool,
        operation: arm32::Coprocessor,
    },
    /// A call into a supervisor, hypervisor or monitor, with the number the instruction holds.
    /// Which registers it takes and gives back is for the system to say.
    ArmPrivilegedCall {
        call: arm32::PrivilegedCall,
        number: u32,
    },
    PowerPcFloatStatus(FloatStatus),
    /// The x87 status or control word read into the output. The status word's
    /// condition bits are not the IR's, which holds them apart.
    X87Word {
        status: bool,
    },
    /// `AArch64` DMB (0), DSB (1), or ISB (2), with its domain/type option.
    ArmBarrier {
        kind: u8,
        option: u8,
    },
    /// An Arm hint by its number: one that waits for an event or an interrupt, sends an
    /// event, or holds back what follows it. CHKFEAT (40) clears those bits of its input
    /// whose features are on, and gives what is left.
    ArmHint {
        number: u8,
    },
    /// `msr` of a constant to a field of the `AArch64` processor state, by the field's
    /// op1:op2. [`arm_state_field`] names it.
    ArmState {
        field: u8,
        value: u8,
    },
    /// `sys` of `AArch64` on the caches or the address translation, by its operands op1, `CRn`,
    /// `CRm` and op2. The input, where there is one, is the address or what else it applies to.
    ArmMaintenance {
        op1: u8,
        crn: u8,
        crm: u8,
        op2: u8,
    },
    /// `ldtr` or `sttr`, an access checked as one of the lowest privilege.
    ArmUnprivileged {
        width: u8,
        write: bool,
    },
    /// Orders the memory accesses before it and after it for other threads.
    Fence(Ordering),
    /// `sfence`, which orders stores that bypass the caches, or `lfence`, which
    /// holds back later instructions until earlier ones are done.
    X86Fence {
        stores: bool,
    },
    /// DC ZVA: zero the cache block containing the input address.
    ArmCacheZero,
    /// A call of the debugger or simulator that hosts the program, by `hlt #0xf000` of
    /// `AArch64` where `wide`, else by `bkpt 0xab` of T32. The inputs are the operation and
    /// its parameter, often the address of a block of them; the outputs are what the two
    /// registers hold afterwards, the first the result.
    ArmSemihost {
        wide: bool,
    },
    /// PACGA: the generic authentication code of the first input under the
    /// second as modifier, in the output's upper 32 bits. The key is
    /// processor state the IR does not hold.
    ArmPacGeneric,
    /// Exclusive-monitor memory access. Loads return one or two values;
    /// stores take address and values, and return the architectural status.
    ArmExclusive {
        load: bool,
        width: u8,
        pair: bool,
        ordered: bool,
    },
    /// Atomic memory access, with width in bytes. Inputs are address, operand
    /// (except for loads), and expected value (for compare-exchange). The
    /// output is the observed value; stores have no output. A wide comparison
    /// takes the operand and expected value of the half at the lower address, then
    /// those of the other, and returns both halves in that order.
    Atomic {
        op: AtomicOp,
        width: u8,
        ordering: Ordering,
    },
    /// A load of `lanes` lanes of `bits`, side by side. The inputs are the address and a
    /// mask, the outputs the 64-bit slots the lanes fill, the lowest first. Lane i is
    /// read only where bit i of the mask is set, and is zero elsewhere.
    LoadLanes {
        lanes: u8,
        bits: u8,
    },
    /// The store of such lanes. The inputs are the address, the mask and the slots; lane
    /// i is written only where bit i of the mask is set.
    StoreLanes {
        lanes: u8,
        bits: u8,
    },
    /// EAX and ECX inputs; EAX, EBX, ECX and EDX outputs, in that order.
    Cpuid,
    /// ECX input; one 64-bit extended-control-register output.
    Xgetbv,
    /// One 64-bit timestamp output.
    Rdtsc,
    /// A 64-bit timestamp and the 32-bit `IA32_TSC_AUX` value.
    Rdtscp,
    /// Another system instruction of x86.
    X86System(x86::System),
    /// Mask and replacement-bit inputs; an RFLAGS output with RF and VM clear.
    ReadFlags,
    /// Requested RFLAGS input; the effective flags after the write as output.
    WriteFlags,
    /// The size of a WebAssembly memory in pages of 64 KiB, before it grows by
    /// the input, if it does: the largest unsigned number where it cannot.
    WasmMemory {
        grow: bool,
    },
    /// Sleeps while the integer of `bytes` at the first input is the second one, for so many
    /// nanoseconds at most, or without an end where they are below zero: 0 when woken, 1 for
    /// another value there, 2 past the time.
    WasmWait {
        bytes: u8,
    },
    /// Wakes as many of those that sleep on the first input as the second says: how many.
    WasmNotify,
    /// No instruction of the code but what several do: takes as many bytes of the stack as
    /// the input says, which stay until the function returns. The output is where they start.
    Allocate,
    /// `va_start`, as [`va_list::Start`] describes its inputs.
    VaStart(va_list::Start),
    /// `va_arg`, as [`va_list::Arg`] describes its input and output.
    VaArg(va_list::Arg),
    /// `va_copy`: the list at the first input becomes what the one at the second is.
    VaCopy(va_list::Layout),
    /// `va_end` for the list at the input, where [`va_list::open_at_returns`] does not
    /// say that it ends with the function.
    VaEnd(va_list::Layout),
    /// No instruction of the code: so many bytes at the address that is its input stay as
    /// they are, but count as read and as written. What was stored there before is needed,
    /// and what is loaded there after is not known, though the same.
    Kept {
        bytes: u8,
    },
}

/// The name of a field of the `AArch64` processor state that `msr` writes a constant to, by
/// its op1:op2; none for the flags, and for the mode that changes the vector registers.
#[must_use]
pub fn arm_state_field(field: u8) -> Option<&'static str> {
    Some(match field {
        0o03 => "uao",
        0o04 => "pan",
        0o05 => "spsel",
        0o10 => "allint",
        0o31 => "ssbs",
        0o32 => "dit",
        0o34 => "tco",
        0o36 => "daifset",
        0o37 => "daifclr",
        _ => return None,
    })
}

/// The memory a machine instruction accesses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineAccess {
    None,
    Known(Accessed),
    Unknown,
}

/// What a machine instruction may access from the address that is its first input. It
/// need not reach all of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Accessed {
    pub bytes: u8,
    /// The bytes of each value there.
    pub element: u8,
    pub reads: bool,
    pub writes: bool,
}

impl MachineInstruction {
    #[must_use]
    pub fn access(&self) -> MachineAccess {
        match self {
            Self::Atomic { op, width, .. } => MachineAccess::Known(Accessed {
                bytes: *width,
                element: *width,
                reads: *op != AtomicOp::Store,
                writes: *op != AtomicOp::Load,
            }),
            Self::ArmExclusive {
                load, width, pair, ..
            } => {
                let bytes = width.saturating_mul(if *pair { 2 } else { 1 });
                MachineAccess::Known(Accessed {
                    bytes,
                    element: bytes,
                    reads: *load,
                    writes: !*load,
                })
            }
            Self::LoadLanes { lanes, bits } | Self::StoreLanes { lanes, bits } => {
                let element = bits / 8;
                MachineAccess::Known(Accessed {
                    bytes: lanes.saturating_mul(element),
                    element,
                    reads: matches!(self, Self::LoadLanes { .. }),
                    writes: matches!(self, Self::StoreLanes { .. }),
                })
            }
            Self::ArmUnprivileged { width, write } => MachineAccess::Known(Accessed {
                bytes: *width,
                element: *width,
                reads: !*write,
                writes: *write,
            }),
            Self::X86System(system) => system.access(),
            Self::Kept { bytes } => MachineAccess::Known(Accessed {
                bytes: *bytes,
                element: *bytes,
                reads: true,
                writes: true,
            }),
            // Growing makes addresses valid that were not.
            Self::ArmCacheZero
            | Self::ArmSemihost { .. }
            | Self::ArmCoprocessor {
                operation: arm32::Coprocessor::Memory { .. },
                ..
            }
            | Self::ArmPrivilegedCall { .. }
            | Self::VaStart(_)
            | Self::VaArg(_)
            | Self::VaCopy(_)
            | Self::VaEnd(_)
            | Self::WasmMemory { grow: true }
            | Self::WasmWait { .. }
            | Self::WasmNotify => MachineAccess::Unknown,
            Self::ArmSystem { .. }
            | Self::RiscvCsr { .. }
            | Self::MipsFloatControl { .. }
            | Self::ArmFloatStatus { .. }
            | Self::ArmFloatSystem { .. }
            | Self::ArmThreadRegister { .. }
            | Self::ArmSpecial { .. }
            | Self::ArmStateChange(_)
            | Self::ArmCoprocessor { .. }
            | Self::PowerPcFloatStatus(_)
            | Self::X87Word { .. }
            | Self::ArmBarrier { .. }
            | Self::ArmHint { .. }
            | Self::ArmState { .. }
            | Self::ArmMaintenance { .. }
            | Self::Fence(_)
            | Self::X86Fence { .. }
            | Self::ArmPacGeneric
            | Self::Cpuid
            | Self::Xgetbv
            | Self::Rdtsc
            | Self::Rdtscp
            | Self::ReadFlags
            | Self::WriteFlags
            | Self::Allocate
            | Self::WasmMemory { grow: false } => MachineAccess::None,
        }
    }

    /// Whether it reads or writes the state float operations round by and
    /// leave their exceptions in.
    #[must_use]
    pub fn uses_float_environment(self) -> bool {
        if let Self::X86System(system) = self {
            return system.uses_float_environment();
        }
        matches!(
            self,
            Self::ArmSystem { .. }
                | Self::RiscvCsr { .. }
                | Self::MipsFloatControl { .. }
                | Self::ArmFloatStatus { .. }
                | Self::ArmFloatSystem { .. }
                | Self::PowerPcFloatStatus(_)
        )
    }

    /// Whether what other threads write may become visible across it.
    #[must_use]
    pub fn orders_memory(&self) -> bool {
        match self {
            Self::X86System(system) => !system.only_reads(),
            Self::Atomic { .. }
            | Self::ArmExclusive { .. }
            | Self::ArmBarrier { .. }
            | Self::ArmHint { .. }
            | Self::ArmState { .. }
            | Self::ArmMaintenance { .. }
            | Self::ArmSpecial { .. }
            | Self::ArmStateChange(_)
            | Self::ArmCoprocessor { .. }
            | Self::ArmPrivilegedCall { .. }
            | Self::Fence(_)
            | Self::WasmWait { .. }
            | Self::WasmNotify
            | Self::X86Fence { .. } => true,
            Self::ArmSystem { .. }
            | Self::RiscvCsr { .. }
            | Self::MipsFloatControl { .. }
            | Self::ArmFloatStatus { .. }
            | Self::ArmFloatSystem { .. }
            | Self::ArmThreadRegister { .. }
            | Self::PowerPcFloatStatus(_)
            | Self::X87Word { .. }
            | Self::ArmCacheZero
            | Self::ArmUnprivileged { .. }
            | Self::ArmSemihost { .. }
            | Self::LoadLanes { .. }
            | Self::StoreLanes { .. }
            | Self::ArmPacGeneric
            | Self::Cpuid
            | Self::Xgetbv
            | Self::Rdtsc
            | Self::Rdtscp
            | Self::ReadFlags
            | Self::WriteFlags
            | Self::WasmMemory { .. }
            | Self::Allocate
            | Self::VaStart(_)
            | Self::VaArg(_)
            | Self::VaCopy(_)
            | Self::VaEnd(_)
            | Self::Kept { .. } => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum AtomicOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
    Exchange,
    CompareExchange,
    Load,
    Store,
    /// The smaller or the larger of the stored value and the operand, as
    /// signed values of the access width.
    Min,
    Max,
    /// The same, as unsigned values.
    MinUnsigned,
    MaxUnsigned,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Ordering {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl Ordering {
    pub fn builtin(self) -> &'static str {
        match self {
            Self::Relaxed => "__ATOMIC_RELAXED",
            Self::Acquire => "__ATOMIC_ACQUIRE",
            Self::Release => "__ATOMIC_RELEASE",
            Self::AcqRel => "__ATOMIC_ACQ_REL",
            Self::SeqCst => "__ATOMIC_SEQ_CST",
        }
    }
}

/// A statement, and the instruction that performs it, when known.
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Stmt {
    pub at: Option<u64>,
    pub kind: StmtKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum StmtKind {
    /// An indivisible machine operation. Outputs are simultaneous writes.
    Machine {
        instruction: MachineInstruction,
        inputs: Vec<Expr>,
        outputs: Vec<RegRef>,
    },
    Assign {
        dest: RegRef,
        value: Expr,
    },
    Store {
        addr: Expr,
        value: Expr,
        width: u8,
    },
    /// A branch where `cond` holds of the low `width` bits of `lhs` and `rhs`.
    Brif {
        cond: Cond,
        width: u8,
        lhs: Expr,
        rhs: Expr,
        target: u64,
    },
    /// A branch on flags the code before it does not decide.
    BrifFlags {
        cond: Cond,
        target: u64,
    },
    Br {
        target: u64,
    },
    BrIndirect {
        target: Expr,
    },
    /// Goes where the case leads whose value the low `width` bits of `index` equal.
    Switch {
        width: u8,
        index: Expr,
        cases: Vec<(i64, u64)>,
        default: Option<u64>,
        /// Whether the program may have more cases than these, as where the
        /// end of its table is estimated.
        open: bool,
    },
    Call(Box<Call>),
    Ret {
        value: Expr,
        /// Noted in the lift for a run alone; none there too where nothing but the link
        /// register, or the top of the stack, says where the function goes back to.
        instruction: Option<Box<ReturnInstruction>>,
    },
    /// An instruction the lifter does not model.
    Unsupported {
        text: String,
        /// The registers it may write, when known; otherwise it may write any machine
        /// register.
        writes: Option<Vec<RegisterIndex>>,
        /// The registers whose values it may use or keep in part, when known. One it
        /// writes that is not among them holds nothing of what it held before.
        reads: Option<Vec<RegisterIndex>>,
    },
    /// A trap the CPU cannot return from (`int3`, `ud2`, `brk`).
    Trap(Trap),
    /// A return from an exception (`eret`): control goes on where the
    /// exception was taken, from the state it saved, and never comes back
    /// to the code after it or reaches the function's caller.
    ExceptionReturn,
}

/// What only a run needs to know of a return instruction.
#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct ReturnInstruction {
    /// Where it goes back to, in terms of what the registers hold after the rest of the
    /// instruction; none where they no longer tell, or where the address is signed.
    pub target: Option<Expr>,
    /// The bytes of stack arguments it takes off beyond the return address.
    pub released: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Trap {
    /// The one a debugger sets, which the system reports as such.
    Breakpoint,
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Call {
    pub kind: CallKind,
    pub target: Option<u64>,
    /// The address an indirect call computes, when `target` is unknown.
    pub through: Option<Expr>,
    pub convention: Convention,
    /// The arguments, when the number the callee takes is known; else the
    /// call reads every argument register of its convention.
    pub args: Option<Vec<Expr>>,
    /// The closure whose code a call through a function value goes to, until `args` is
    /// settled and lists it after the arguments in registers.
    pub closure: Option<Expr>,
    /// `args` lists the floating-point arguments too, so the call reads no
    /// other floating-point register. They come after the integer ones,
    /// or, in a call of a declared function under a convention that
    /// splits wide arguments, where the declaration has them.
    pub floats_named: bool,
    /// The call may pass more arguments than `args` lists, or fewer: the code
    /// does not tell those handed on from what was merely left in their place.
    pub undecided: bool,
    /// The call is known to pass the address of a result in memory only where `args` lists it,
    /// under a convention that has a register of its own for that.
    pub result_address_known: bool,
    /// `args` lists what a format asks for.
    pub formatted: bool,
    pub outputs: Vec<CallOutput>,
    /// The registers the callee may leave changed, when its summary
    /// knows them; else the call changes those its convention lets it.
    pub clobbers: Option<Registers>,
    /// The table the machine code loads the callee's address from,
    /// when it is one: for a call with `target` known, the indirect
    /// call it was; for one still through a pointer, the slot it reads.
    pub via: Option<Box<Via>>,
    /// The bytes of arguments pushed for the call that unwinding into a
    /// landing pad takes off the stack: the pad starts with the stack
    /// pointer this far above where it was at the call.
    pub pushed_args: u64,
    /// How far below where it stands at the call the stack pointer was
    /// when the call was made, where a pass has stopped moving it for the
    /// frame: the callee writes only below there.
    pub stack_depth: u64,
    /// The bytes of arguments and results Go's function table gives a
    /// callee of its assembly ABI, all of which it may write.
    pub argument_bytes: Option<u32>,
    /// The address of the instruction after the call; none for a call no instruction
    /// makes.
    pub next: Option<u64>,
    pub message: Option<Message>,
}

/// The Objective-C message that a call sends.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Message {
    /// Where the name of the selector is, or the pointer to it.
    pub selector: Option<u64>,
    /// Whether the address for its result comes before the other arguments.
    pub returns_in_memory: bool,
}

impl Message {
    /// Which argument the selector is.
    #[must_use]
    pub fn selector_position(self) -> usize {
        1 + usize::from(self.returns_in_memory)
    }
}

impl Call {
    /// The result in the first result register.
    #[must_use]
    pub fn primary_output(&self) -> Option<&CallOutput> {
        let primary = self.convention.results().first()?;
        self.outputs
            .iter()
            .find(|output| output.register == *primary)
    }

    /// Has the call return `outputs`, which changes their registers.
    pub fn set_outputs(&mut self, outputs: Vec<CallOutput>) {
        for output in &outputs {
            let mut clobbered = self.clobbered();
            if !clobbered.contains(output.register) {
                clobbered.insert(output.register);
                self.clobbers = Some(clobbered);
            }
        }
        self.outputs = outputs;
    }

    /// The registers the call may leave changed.
    #[must_use]
    pub fn clobbered(&self) -> Registers {
        self.convention.clobbered_by(self.clobbers)
    }

    /// The outputs, by position, that are left in a register the call keeps.
    pub fn preserved_output_sources(&self) -> impl Iterator<Item = (usize, RegisterIndex)> {
        let clobbered = self.clobbered();
        self.outputs
            .iter()
            .enumerate()
            .map(|(index, output)| (index, output.register))
            .filter(move |(_, register)| !clobbered.contains(*register))
    }

    /// Whether the call may pass arguments that `args` does not list.
    #[must_use]
    pub fn may_pass_more(&self) -> bool {
        self.args.is_none() || self.undecided
    }

    /// The registers the call reads that it does not name: its arguments where `args` lists
    /// none, the floating-point ones unless it names those, the goroutine and
    /// [`Convention::call_extra`], unless it is known to pass no address there. `SysV`'s vector
    /// count in al is left out beside `args`: only a variadic callee reads it, and the
    /// pseudo-C leaves its setting out.
    pub fn unnamed_reads(&self) -> impl Iterator<Item = RegisterIndex> {
        const NONE: &[RegisterIndex] = &[];
        let convention = self.convention;
        let floats = if self.floats_named {
            NONE
        } else {
            convention.float_arguments()
        };
        let extra = if self.result_address_known {
            NONE
        } else {
            convention.call_extra()
        };
        let (arguments, before, after) = match (&self.args, convention) {
            (None, _) => (convention.arguments(), NONE, extra),
            (Some(_), Convention::SysV) => (NONE, NONE, NONE),
            (Some(_), _) => (NONE, extra, NONE),
        };
        // The register a call goes through holds the callee's address, not an argument the
        // convention reads unnamed, nor a vector count: a variadic call sets al after choosing
        // another register for the address.
        let addressing = move |register: RegisterIndex| {
            extra.contains(&register)
                && self
                    .through
                    .as_ref()
                    .is_some_and(|through| visit::reads_register(through, register))
        };
        [arguments, floats, before]
            .into_iter()
            .flatten()
            .copied()
            .chain(convention.goroutine())
            .chain(after.iter().copied())
            .filter(move |register| !addressing(*register))
    }
}

impl From<StmtKind> for Stmt {
    fn from(kind: StmtKind) -> Self {
        Self { at: None, kind }
    }
}

impl From<Call> for Stmt {
    fn from(call: Call) -> Self {
        StmtKind::Call(Box::new(call)).into()
    }
}

impl Stmt {
    /// Whether it may read values left on the stack for it that it does not name.
    #[must_use]
    pub fn may_read_passed_stack(&self) -> bool {
        match &self.kind {
            StmtKind::Call(call) => call.args.is_none() || call.convention.go_assembly(),
            StmtKind::Unsupported { .. } => true,
            _ => false,
        }
    }

    /// The memory it accesses, when it is a machine instruction.
    #[must_use]
    pub fn machine_access(&self) -> MachineAccess {
        match &self.kind {
            StmtKind::Machine { instruction, .. } => instruction.access(),
            _ => MachineAccess::None,
        }
    }

    /// The address a machine instruction accesses memory from and what it may access
    /// there, when they are known.
    #[must_use]
    pub fn machine_memory(&self) -> Option<(&Expr, Accessed)> {
        match (&self.kind, self.machine_access()) {
            (StmtKind::Machine { inputs, .. }, MachineAccess::Known(accessed)) => {
                Some((inputs.first()?, accessed))
            }
            _ => None,
        }
    }

    /// The same for an instruction that does no more to memory than a load or a store:
    /// it orders nothing for other threads.
    #[must_use]
    pub fn plain_machine_memory(&self) -> Option<(&Expr, Accessed)> {
        match &self.kind {
            StmtKind::Machine { instruction, .. } if !instruction.orders_memory() => {
                self.machine_memory()
            }
            _ => None,
        }
    }

    #[must_use]
    pub fn with_origin(self, at: Option<u64>) -> Self {
        Self { at, ..self }
    }

    /// Keeps what an equal statement agrees on, now that this one stands for both: the
    /// instruction and where the constants come from.
    pub fn join_origins(&mut self, other: &Self) {
        if self.at != other.at {
            self.at = None;
        }
        for (operand, other) in self.operands_mut().into_iter().zip(other.operands()) {
            operand.join_origins(other);
        }
    }

    #[must_use]
    pub fn call(&self) -> Option<&Call> {
        match &self.kind {
            StmtKind::Call(call) => Some(call),
            _ => None,
        }
    }

    /// The registers a landing pad this call unwinds into finds nothing in: the unwinder
    /// restores only those the convention keeps, whatever a summary says the callee leaves
    /// where it returns.
    #[must_use]
    pub fn lost_unwinding(&self) -> Registers {
        self.call()
            .map(|call| call.convention.clobbered())
            .unwrap_or_default()
    }

    pub fn call_mut(&mut self) -> Option<&mut Call> {
        match &mut self.kind {
            StmtKind::Call(call) => Some(call),
            _ => None,
        }
    }

    /// What computes the address the statement calls or jumps to, where something does.
    #[must_use]
    pub fn through(&self) -> Option<&Expr> {
        match &self.kind {
            StmtKind::Call(call) => call.through.as_ref(),
            StmtKind::BrIndirect { target } => Some(target),
            _ => None,
        }
    }

    pub fn through_mut(&mut self) -> Option<&mut Expr> {
        match &mut self.kind {
            StmtKind::Call(call) => call.through.as_mut(),
            StmtKind::BrIndirect { target } => Some(target),
            _ => None,
        }
    }

    #[must_use]
    pub fn call_outputs(&self) -> &[CallOutput] {
        self.call().map_or(&[], |call| &call.outputs)
    }

    pub fn call_outputs_mut(&mut self) -> &mut [CallOutput] {
        self.call_mut().map_or(&mut [], |call| &mut call.outputs)
    }

    #[must_use]
    pub fn primary_call_output(&self) -> Option<&CallOutput> {
        self.call().and_then(Call::primary_output)
    }

    pub fn preserved_output_sources(&self) -> impl Iterator<Item = (usize, RegisterIndex)> {
        self.call()
            .into_iter()
            .flat_map(Call::preserved_output_sources)
    }

    #[must_use]
    pub fn call_clobbers(&self) -> Registers {
        self.call().map(Call::clobbered).unwrap_or_default()
    }

    pub fn unnamed_call_reads(&self) -> impl Iterator<Item = RegisterIndex> {
        self.call().into_iter().flat_map(Call::unnamed_reads)
    }

    /// The expressions the statement evaluates, in order.
    #[inline]
    pub fn operands(&self) -> impl IntoIterator<Item = &Expr> {
        let (named, listed): ([Option<&Expr>; 2], &[Expr]) = match &self.kind {
            StmtKind::Machine { inputs, .. } => ([None, None], inputs),
            StmtKind::Assign { value, .. }
            | StmtKind::Ret { value, .. }
            | StmtKind::BrIndirect { target: value }
            | StmtKind::Switch { index: value, .. } => ([Some(value), None], &[]),
            StmtKind::Store {
                addr: first,
                value: second,
                ..
            }
            | StmtKind::Brif {
                lhs: first,
                rhs: second,
                ..
            } => ([Some(first), Some(second)], &[]),
            StmtKind::Call(call) => (
                [call.through.as_ref(), call.closure.as_ref()],
                call.args.as_deref().unwrap_or_default(),
            ),
            StmtKind::BrifFlags { .. }
            | StmtKind::Br { .. }
            | StmtKind::Unsupported { .. }
            | StmtKind::Trap(_)
            | StmtKind::ExceptionReturn => ([None, None], &[]),
        };
        named.into_iter().flatten().chain(listed)
    }

    /// The addresses the statement may jump to.
    #[inline]
    pub fn targets(&self) -> impl Iterator<Item = &u64> {
        let (named, cases): (_, &[(i64, u64)]) = match &self.kind {
            StmtKind::Br { target }
            | StmtKind::Brif { target, .. }
            | StmtKind::BrifFlags { target, .. } => (Some(target), &[]),
            StmtKind::Switch { cases, default, .. } => (default.as_ref(), cases),
            _ => (None, &[]),
        };
        cases.iter().map(|(_, target)| target).chain(named)
    }

    pub fn targets_mut(&mut self) -> impl Iterator<Item = &mut u64> {
        let (named, cases): (_, &mut [(i64, u64)]) = match &mut self.kind {
            StmtKind::Br { target }
            | StmtKind::Brif { target, .. }
            | StmtKind::BrifFlags { target, .. } => (Some(target), &mut []),
            StmtKind::Switch { cases, default, .. } => (default.as_mut(), cases),
            _ => (None, &mut []),
        };
        cases.iter_mut().map(|(_, target)| target).chain(named)
    }

    pub fn operands_mut(&mut self) -> impl IntoIterator<Item = &mut Expr> {
        let (named, listed): ([Option<&mut Expr>; 2], &mut [Expr]) = match &mut self.kind {
            StmtKind::Machine { inputs, .. } => ([None, None], inputs),
            StmtKind::Assign { value, .. }
            | StmtKind::Ret { value, .. }
            | StmtKind::BrIndirect { target: value }
            | StmtKind::Switch { index: value, .. } => ([Some(value), None], &mut []),
            StmtKind::Store {
                addr: first,
                value: second,
                ..
            }
            | StmtKind::Brif {
                lhs: first,
                rhs: second,
                ..
            } => ([Some(first), Some(second)], &mut []),
            StmtKind::Call(call) => (
                [call.through.as_mut(), call.closure.as_mut()],
                call.args.as_deref_mut().unwrap_or_default(),
            ),
            StmtKind::BrifFlags { .. }
            | StmtKind::Br { .. }
            | StmtKind::Unsupported { .. }
            | StmtKind::Trap(_)
            | StmtKind::ExceptionReturn => ([None, None], &mut []),
        };
        named.into_iter().flatten().chain(listed)
    }
}

/// The statements lifted from the code at `start`, up to the next branch
/// or branch target.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Block {
    pub start: u64,
    pub stmts: Vec<Stmt>,
}

/// Elements of read-only data, each `width` bytes, from `address` on.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ConstantTable {
    pub address: u64,
    pub width: u8,
    pub values: Vec<u64>,
}

#[cfg(test)]
mod tests;
