//! Advanced SIMD: lanes of 8 to 64 bits in a D register, or in a Q register,
//! the pair of D registers 2n and 2n + 1, the even one holding the low half.
//! Each D register is a 64-bit slot, so every instruction computes 64 bits at
//! a time.
//!
//! Single-precision arithmetic here follows the standard floating-point
//! status value rather than the status register: a subnormal operand counts
//! as zero of its sign, a result that is subnormal before rounding becomes
//! zero of its sign, and a NaN result is the default NaN.
//!
//! An instruction that saturates a lane sets the status register's sticky
//! saturation flag.

mod decode;

use std::fmt;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;

use super::Lifter;
use super::float;
use super::instruction::Name;
use crate::lift::lanes::{
    Halving, absolute, absolute_difference, complement, doubling_multiply_high, every_other,
    flushed, halved, held_narrow, high_half, inserted, interleaved, lane_shift, lanes_in_memory,
    lanewise, leading_signs, looked_up, narrowed, negated, neighbours_added, replicate, replicated,
    reverse_lanes, selected, shifted_right, transposed, widened, window,
};
use vlk_arch::arch::arm32::{D0, QC};
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{BinOp, Cond, Estimated, Expr, LaneOp, Operation, Rounding, Stmt};
use vlk_types::types::Precision;

pub(super) use decode::decode;

/// Where an instruction keeps the values it computes from registers it then
/// overwrites, until it has computed them all.
const HELD: RegisterIndex = vlk_ir::ir::temporaries::ARM32_HELD;

const DEFAULT_NAN: u64 = 0x7fc0_0000;
const SIGN: u64 = 0x8000_0000;

/// A lane of a D register.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) struct Scalar {
    register: u8,
    index: u8,
}

/// The second source of a lane operation: a register, or one lane copied
/// into every lane.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Source {
    Register(u8),
    Scalar(Scalar),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Op {
    Lane(LaneOp),
    /// The product added to the destination's lane, or taken from it.
    MultiplyAdd,
    MultiplySubtract,
    And,
    AndNot,
    Or,
    OrNot,
    Xor,
    /// Each bit from the first source where the destination's is set and
    /// from the second where it is clear.
    Select,
    /// Each bit of the first source where the second's is set, or where it
    /// is clear; the destination's elsewhere.
    Insert {
        where_set: bool,
    },
    /// All ones where the sources share a set bit.
    Test,
    AbsoluteDifference {
        signed: bool,
        accumulate: bool,
    },
    /// Half the sum, or the difference, rounded down, or the sum rounded up.
    Halving {
        subtract: bool,
        round: bool,
        signed: bool,
    },
    /// The second source shifted by the signed low byte of the first's
    /// lane: left when positive, right when negative; a right shift rounded
    /// to nearest when `round` is set, a left shift held at the lane's
    /// limits when `saturate` is.
    ShiftVariable {
        signed: bool,
        round: bool,
        saturate: bool,
    },
    /// The product of polynomials over GF(2), cut to the lane.
    PolynomialMultiply,
    /// The high half of twice the signed product, rounded to nearest when
    /// `round` is set and held at the lane's maximum.
    DoublingMultiplyHigh {
        round: bool,
    },
    Float(Float),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Float {
    Add,
    Subtract,
    Multiply,
    /// The product added to the destination's lane, or taken from it, each
    /// step rounded.
    MultiplyAdd,
    MultiplySubtract,
    AbsoluteDifference,
    Equal,
    GreaterEqual,
    Greater,
    /// Comparisons of the absolute values.
    AbsoluteGreaterEqual,
    AbsoluteGreater,
    Max,
    Min,
    /// The product added to the destination's lane, or taken from it,
    /// rounded once.
    FusedMultiplyAdd,
    FusedMultiplySubtract,
    /// Newton-Raphson steps: 2 less the product, and half of 3 less the
    /// product; an infinity times a zero counts as zero.
    ReciprocalStep,
    ReciprocalSquareRootStep,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Compare {
    Greater,
    GreaterEqual,
    Equal,
    LessEqual,
    Less,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Unary {
    /// The lanes in each `region` bits in reverse order.
    Reverse {
        region: u8,
    },
    /// Neighbouring lanes summed into a lane twice as wide, added to the
    /// destination's when `accumulate` is set.
    PairwiseAdd {
        signed: bool,
        accumulate: bool,
    },
    CountLeadingSigns,
    CountLeadingZeros,
    PopCount,
    Not,
    SaturatingAbsolute,
    SaturatingNegate,
    /// Against zero.
    Compare(Compare),
    Absolute,
    Negate,
    FloatCompare(Compare),
    FloatAbsolute,
    FloatNegate,
    /// A fixed-point lane, `fraction` bits of it below the point, to a
    /// single, rounding to nearest.
    ToFloat {
        signed: bool,
        fraction: u8,
    },
    /// A single to a fixed-point lane, rounding toward zero; out of range
    /// it saturates, and a NaN gives zero.
    ToInteger {
        signed: bool,
        fraction: u8,
    },
    /// The 8-bit estimate of the reciprocal, or of the reciprocal square
    /// root, of an unsigned fraction or of a single.
    Estimate {
        square_root: bool,
        float: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Shift {
    Left,
    Right {
        signed: bool,
        round: bool,
        accumulate: bool,
    },
    /// Shifted into the destination's lane, keeping the bits the shift
    /// leaves empty.
    InsertLeft,
    InsertRight,
    /// Shifted left and held at the lane's limits.
    SaturatingLeft(Saturation),
}

/// Signed or unsigned lanes, as `signed` says, held at the limits of
/// unsigned lanes when `unsigned` is set and of signed ones otherwise.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) struct Saturation {
    signed: bool,
    unsigned: bool,
}

/// Lanes extended to twice their width, the first source's already wide
/// when `wide` is set.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Long {
    Add,
    Subtract,
    Multiply,
    MultiplyAdd,
    MultiplySubtract,
    AbsoluteDifference {
        accumulate: bool,
    },
    PolynomialMultiply,
    /// Twice the signed product held at the wide lane's limits, then added
    /// to the destination's lane or taken from it with the same saturation.
    DoublingMultiply,
    DoublingMultiplyAdd,
    DoublingMultiplySubtract,
}

/// Lanes cut to half their width.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Narrow {
    Truncate,
    /// Lanes shifted right by `amount`, rounded to nearest when `round` is
    /// set, and held at the narrow lane's limits.
    Saturate {
        lanes: Saturation,
        round: bool,
        amount: u8,
    },
    ShiftRight {
        round: bool,
        amount: u8,
    },
    /// The high half of a sum or difference, rounded to nearest when
    /// `round` is set.
    High {
        subtract: bool,
        round: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Permute {
    Swap,
    /// Neighbouring lanes of the two exchanged: the even ones of the
    /// destination keep their place, as do the odd ones of the source.
    Transpose,
    /// The even lanes of the two taken as one vector, the destination's
    /// first, to the destination, and the odd ones to the source.
    Unzip,
    /// The lanes of the two taken in turn, the first half to the
    /// destination and the second to the source.
    Zip,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Immediate {
    Move,
    Not,
    Or,
    Clear,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Access {
    /// Every lane of the registers, the structures one after another.
    Multiple,
    /// One lane of each register.
    Lane(u8),
    /// One structure copied into every lane.
    AllLanes,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Writeback {
    None,
    /// The base advanced by the bytes transferred.
    Transfer,
    /// The base advanced by a general register.
    Register(u8),
}

/// Structures of `structures` elements, each element going to its own
/// register: `registers` consecutive ones per element, the elements'
/// registers `spacing` apart.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) struct Structures {
    access: Access,
    load: bool,
    structures: u8,
    registers: u8,
    spacing: u8,
    bits: u8,
    first: u8,
    base: u8,
    /// The alignment in bits the address must have, zero for none beyond
    /// what the elements ask for.
    align: u16,
    writeback: Writeback,
}

/// An Advanced SIMD instruction. Registers are D register numbers; `count`
/// is two for a Q register.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::lift) enum Instruction {
    /// Each byte of `m` choosing a byte of the `length` registers from `n`
    /// taken as one table; an index past the table gives zero, or with
    /// `extend` leaves the destination's byte.
    Table {
        d: u8,
        n: u8,
        length: u8,
        m: u8,
        extend: bool,
    },
    Lanes {
        op: Op,
        bits: u8,
        d: u8,
        n: u8,
        m: Source,
        count: u8,
    },
    /// The operation on neighbouring lanes of the two sources taken as one
    /// vector, the first's first.
    Pairwise {
        op: Op,
        bits: u8,
        d: u8,
        n: u8,
        m: u8,
    },
    Unary {
        op: Unary,
        bits: u8,
        d: u8,
        m: u8,
        count: u8,
    },
    Shift {
        op: Shift,
        bits: u8,
        amount: u8,
        d: u8,
        m: u8,
        count: u8,
    },
    Long {
        op: Long,
        bits: u8,
        signed: bool,
        d: u8,
        n: u8,
        m: Source,
        wide: bool,
    },
    /// A D register's lanes extended to a Q register and shifted left.
    ShiftLong {
        bits: u8,
        signed: bool,
        amount: u8,
        d: u8,
        m: u8,
    },
    /// The Q register `n`'s lanes, with `m`'s for the high halves, cut to
    /// lanes of `bits` in a D register.
    Narrow {
        op: Narrow,
        bits: u8,
        d: u8,
        n: u8,
        m: u8,
    },
    Immediate {
        kind: Immediate,
        value: u64,
        /// The type of the elements that the encoding names.
        element: (char, u8),
        d: u8,
        count: u8,
    },
    Permute {
        op: Permute,
        bits: u8,
        d: u8,
        m: u8,
        count: u8,
    },
    /// The bytes of the two sources taken as one vector, the first's first,
    /// from byte `bytes` on.
    Extract {
        bytes: u8,
        d: u8,
        n: u8,
        m: u8,
        count: u8,
    },
    /// The four singles of the Q register `m` to halves in the D register
    /// `d`, or the four halves of the D register `m` to singles in the Q
    /// register `d`.
    HalfConvert {
        to_half: bool,
        d: u8,
        m: u8,
    },
    Duplicate {
        bits: u8,
        d: u8,
        count: u8,
        lane: Scalar,
    },
    DuplicateCore {
        bits: u8,
        d: u8,
        count: u8,
        core: u8,
    },
    ToLane {
        bits: u8,
        lane: Scalar,
        core: u8,
    },
    FromLane {
        bits: u8,
        signed: bool,
        lane: Scalar,
        core: u8,
    },
    Structures(Structures),
}

/// What an operation gives, and where it saturates a value that is not zero when a
/// lane did.
struct Outcome {
    value: Expr,
    saturated: Option<Expr>,
}

impl From<Expr> for Outcome {
    fn from(value: Expr) -> Self {
        Self {
            value,
            saturated: None,
        }
    }
}

impl From<(Expr, Expr)> for Outcome {
    fn from((value, saturated): (Expr, Expr)) -> Self {
        Self {
            value,
            saturated: Some(saturated),
        }
    }
}

fn half(number: u8) -> Expr {
    Expr::reg(D0 + RegisterIndex::from(number), 64)
}

fn lane_value(lane: Scalar, bits: u8) -> Expr {
    let value = Expr::bin(
        BinOp::Shr,
        half(lane.register),
        Expr::number(u64::from(lane.index) * u64::from(bits)),
    );
    if bits == 64 {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::number(mask(u32::from(bits))))
    }
}

fn source(source: Source, bits: u8, offset: u8) -> Expr {
    match source {
        Source::Register(register) => half(register + offset),
        Source::Scalar(lane) => replicate(lane_value(lane, bits), bits),
    }
}

/// The registers written, each from a value computed before any is
/// written.
fn write(lifter: &mut Lifter<'_>, writes: Vec<(u8, Expr)>) {
    let slots: Vec<RegisterIndex> = writes
        .iter()
        .map(|(number, _)| D0 + RegisterIndex::from(*number))
        .collect();
    let mut held = 0;
    let mut values = Vec::with_capacity(writes.len());
    for (index, (_, value)) in writes.into_iter().enumerate() {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(&value, &mut reads);
        if !slots[..index].iter().any(|slot| reads.contains(slot)) {
            values.push(value);
            continue;
        }
        let temporary = HELD + held;
        held += 1;
        lifter.out.assign(temporary, value);
        values.push(Expr::reg(temporary, 64));
    }
    for (slot, value) in slots.into_iter().zip(values) {
        lifter.out.assign(slot, value);
    }
}

fn and(value: Expr, mask: u64) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(mask))
}

fn single(op: Operation, args: Vec<Expr>) -> Expr {
    Expr::apply(op, args)
}

/// A NaN as the default NaN.
fn quieted(value: Expr) -> Expr {
    Expr::select(
        Cond::Ne,
        64,
        single(
            Operation::FloatUnordered(Precision::Single),
            vec![value.clone(), value.clone()],
        ),
        Expr::number(0),
        Expr::number(DEFAULT_NAN),
        value,
    )
}

/// A sum or difference of flushed singles: when it is subnormal it is
/// exact, as they are multiples of the smallest subnormal, so flushing the
/// rounded result flushes the exact one.
fn sum(a: Expr, b: Expr, subtract: bool) -> Expr {
    let op = if subtract {
        Operation::FloatSub(Precision::Single)
    } else {
        Operation::FloatAdd(Precision::Single)
    };
    quieted(flushed(single(op, vec![flushed(a), flushed(b)])))
}

/// A product of flushed singles, which a double holds exactly: below the
/// smallest normal single it is zero of its sign, and otherwise rounded
/// once to a single.
fn product(a: Expr, b: Expr) -> Expr {
    quieted(product_or_nan(a, b))
}

/// The same with a NaN as the arithmetic leaves it.
fn product_or_nan(a: Expr, b: Expr) -> Expr {
    let exact = single(
        Operation::FloatMul(Precision::Double),
        vec![as_double(flushed(a)), as_double(flushed(b))],
    );
    let smallest_normal = 0x3810_0000_0000_0000;
    Expr::select(
        Cond::Cc,
        64,
        and(exact.clone(), 0x7fff_ffff_ffff_ffff),
        Expr::number(smallest_normal),
        and(Expr::bin(BinOp::Shr, exact.clone(), Expr::number(32)), SIGN),
        single(
            Operation::FloatConvert {
                from: Precision::Double,
                to: Precision::Single,
            },
            vec![exact],
        ),
    )
}

fn as_double(value: Expr) -> Expr {
    single(
        Operation::FloatConvert {
            from: Precision::Single,
            to: Precision::Double,
        },
        vec![value],
    )
}

/// The sum of the product of flushed singles and a flushed addend, rounded
/// once; a result whose exact value is below the smallest normal single is
/// zero of its sign. Near that bound the double sum of the exact product and
/// the addend, with its exact error, tells the exact value's side.
fn fused(a: Expr, b: Expr, addend: Expr) -> Expr {
    let (a, b, addend) = (flushed(a), flushed(b), flushed(addend));
    let rounded = single(
        Operation::FloatMulAdd(Precision::Single),
        vec![a.clone(), b.clone(), addend.clone()],
    );
    let double = |op: fn(Precision) -> Operation, x: Expr, y: Expr| {
        single(op(Precision::Double), vec![x, y])
    };
    let product = double(Operation::FloatMul, as_double(a), as_double(b));
    let addend = as_double(addend);
    let sum = double(Operation::FloatAdd, product.clone(), addend.clone());
    let from_addend = double(Operation::FloatSub, sum.clone(), product.clone());
    let from_product = double(Operation::FloatSub, sum.clone(), from_addend.clone());
    let error = double(
        Operation::FloatAdd,
        double(Operation::FloatSub, product, from_product),
        double(Operation::FloatSub, addend, from_addend),
    );
    let magnitude = and(sum.clone(), 0x7fff_ffff_ffff_ffff);
    let smallest_normal = || Expr::number(0x3810_0000_0000_0000);
    let below = Expr::select(
        Cond::Eq,
        64,
        magnitude.clone(),
        smallest_normal(),
        double(
            Operation::FloatLess,
            double(Operation::FloatMul, sum, error),
            Expr::number(0),
        ),
        double(Operation::FloatLess, magnitude, smallest_normal()),
    );
    quieted(Expr::select(
        Cond::Ne,
        64,
        below,
        Expr::number(0),
        and(rounded.clone(), SIGN),
        rounded,
    ))
}

/// A Newton-Raphson step: the constant less the product of flushed singles,
/// or with `halved` half of that, where an infinity times a zero counts as
/// zero. The difference is zero or at least 2^-22, so neither it nor its
/// half is subnormal.
fn step(constant: f32, halved: bool, a: Expr, b: Expr) -> Expr {
    let test = |value: &Expr, mask: u64, equal: u64| {
        Expr::select(
            Cond::Eq,
            32,
            and(value.clone(), mask),
            Expr::number(equal),
            Expr::number(1),
            Expr::number(0),
        )
    };
    let infinite = |value: &Expr| test(value, 0x7fff_ffff, 0x7f80_0000);
    let zero = |value: &Expr| test(value, 0x7f80_0000, 0);
    let invalid = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, infinite(&a), zero(&b)),
        Expr::bin(BinOp::And, zero(&a), infinite(&b)),
    );
    let float = |value: f32| Expr::number(u64::from(value.to_bits()));
    let difference = single(
        Operation::FloatSub(Precision::Single),
        vec![float(constant), product_or_nan(a, b)],
    );
    let (value, special) = if halved {
        (
            single(
                Operation::FloatMul(Precision::Single),
                vec![difference, float(0.5)],
            ),
            constant / 2.0,
        )
    } else {
        (difference, constant)
    };
    Expr::select(
        Cond::Ne,
        64,
        invalid,
        Expr::number(0),
        float(special),
        quieted(value),
    )
}

fn truth(value: Expr) -> Expr {
    Expr::bin(BinOp::Mul, value, Expr::number(0xffff_ffff))
}

/// The larger, or smaller, of two flushed singles; of two zeros the
/// positive one, or the negative one.
fn extreme(a: Expr, b: Expr, max: bool) -> Expr {
    let (a, b) = (flushed(a), flushed(b));
    let zeros = if max {
        Expr::bin(BinOp::And, a.clone(), b.clone())
    } else {
        Expr::bin(BinOp::Or, a.clone(), b.clone())
    };
    let (low, high) = if max {
        (a.clone(), b.clone())
    } else {
        (b.clone(), a.clone())
    };
    let ordered = Expr::select(
        Cond::Ne,
        64,
        single(Operation::FloatLess(Precision::Single), vec![low, high]),
        Expr::number(0),
        b.clone(),
        a.clone(),
    );
    Expr::select(
        Cond::Ne,
        64,
        single(
            Operation::FloatUnordered(Precision::Single),
            vec![a.clone(), b.clone()],
        ),
        Expr::number(0),
        Expr::number(DEFAULT_NAN),
        Expr::select(
            Cond::Eq,
            32,
            and(Expr::bin(BinOp::Or, a, b), 0x7fff_ffff),
            Expr::number(0),
            zeros,
            ordered,
        ),
    )
}

/// `f` on the two single lanes of each half, the halves given as the
/// arguments.
fn singles(args: &[Expr], f: impl Fn(Vec<Expr>) -> Expr) -> Expr {
    let lane = |high: bool| {
        f(args
            .iter()
            .map(|arg| {
                if high {
                    Expr::bin(BinOp::Shr, arg.clone(), Expr::number(32))
                } else {
                    and(arg.clone(), 0xffff_ffff)
                }
            })
            .collect())
    };
    Expr::bin(
        BinOp::Or,
        lane(false),
        Expr::bin(BinOp::Shl, lane(true), Expr::number(32)),
    )
}

fn float_lanes(op: Float, a: Expr, b: Expr, accumulator: Expr) -> Expr {
    singles(&[a, b, accumulator], |mut lane| {
        let (a, b, accumulator) = (lane.remove(0), lane.remove(0), lane.remove(0));
        let compare = |op: fn(Precision) -> Operation, a, b| {
            truth(single(op(Precision::Single), vec![flushed(a), flushed(b)]))
        };
        let absolute = |value| and(value, 0x7fff_ffff);
        match op {
            Float::Add => sum(a, b, false),
            Float::Subtract => sum(a, b, true),
            Float::Multiply => product(a, b),
            Float::MultiplyAdd => sum(accumulator, product(a, b), false),
            Float::MultiplySubtract => sum(accumulator, product(a, b), true),
            Float::AbsoluteDifference => absolute(sum(a, b, true)),
            Float::Equal => compare(Operation::FloatEqual, a, b),
            Float::GreaterEqual => compare(Operation::FloatLessEqual, b, a),
            Float::Greater => compare(Operation::FloatLess, b, a),
            Float::AbsoluteGreaterEqual => {
                compare(Operation::FloatLessEqual, absolute(b), absolute(a))
            }
            Float::AbsoluteGreater => compare(Operation::FloatLess, absolute(b), absolute(a)),
            Float::Max => extreme(a, b, true),
            Float::Min => extreme(a, b, false),
            Float::FusedMultiplyAdd => fused(a, b, accumulator),
            Float::FusedMultiplySubtract => {
                fused(Expr::bin(BinOp::Xor, a, Expr::number(SIGN)), b, accumulator)
            }
            Float::ReciprocalStep => step(2.0, false, a, b),
            Float::ReciprocalSquareRootStep => step(3.0, true, a, b),
        }
    })
}

/// The operation that wraps where `lane` saturates.
fn wrapping(lane: LaneOp) -> Option<LaneOp> {
    match lane {
        LaneOp::AddSaturatingSigned | LaneOp::AddSaturatingUnsigned => Some(LaneOp::Add),
        LaneOp::SubSaturatingSigned | LaneOp::SubSaturatingUnsigned => Some(LaneOp::Sub),
        _ => None,
    }
}

/// One half of `op` on halves `a` and `b` of the sources and `accumulator`
/// of the destination.
fn lanes(op: Op, bits: u8, a: Expr, b: Expr, accumulator: Expr) -> Outcome {
    match op {
        // Where it saturates, the sum is never the one that wraps.
        Op::Lane(lane) if let Some(wrapping) = wrapping(lane) => {
            let value = lanewise(lane, bits, a.clone(), b.clone());
            let wrapped = lanewise(wrapping, bits, a, b);
            return (value.clone(), Expr::bin(BinOp::Xor, value, wrapped)).into();
        }
        Op::ShiftVariable {
            signed,
            round,
            saturate: true,
        } => {
            let shifted = shift_lanes(bits, b.clone(), a.clone(), signed);
            let result = if round {
                rounded(bits, b.clone(), a.clone(), signed, shifted.clone())
            } else {
                shifted.clone()
            };
            let overflow = shift_overflow(bits, b.clone(), a, signed, shifted);
            let limit = limit(bits, b, (signed, !signed));
            return (selected(overflow.clone(), limit, result), overflow).into();
        }
        Op::DoublingMultiplyHigh { round } => {
            return doubling_multiply_high(bits, a, b, round).into();
        }
        Op::Lane(op) => lanewise(op, bits, a, b),
        Op::MultiplyAdd => lanewise(
            LaneOp::Add,
            bits,
            accumulator,
            lanewise(LaneOp::Mul, bits, a, b),
        ),
        Op::MultiplySubtract => lanewise(
            LaneOp::Sub,
            bits,
            accumulator,
            lanewise(LaneOp::Mul, bits, a, b),
        ),
        Op::And => Expr::bin(BinOp::And, a, b),
        Op::AndNot => Expr::bin(BinOp::And, a, complement(b)),
        Op::Or => Expr::bin(BinOp::Or, a, b),
        Op::OrNot => Expr::bin(BinOp::Or, a, complement(b)),
        Op::Xor => Expr::bin(BinOp::Xor, a, b),
        Op::Select => selected(accumulator, a, b),
        Op::Insert { where_set: true } => selected(b, a, accumulator),
        Op::Insert { where_set: false } => selected(b, accumulator, a),
        Op::Test => complement(lanewise(
            LaneOp::Equal,
            bits,
            Expr::bin(BinOp::And, a, b),
            Expr::number(0),
        )),
        Op::AbsoluteDifference { signed, accumulate } => {
            let difference = absolute_difference(bits, signed, a, b);
            if accumulate {
                lanewise(LaneOp::Add, bits, accumulator, difference)
            } else {
                difference
            }
        }
        Op::Halving {
            subtract,
            round,
            signed,
        } => {
            let of = match (subtract, round) {
                (true, _) => Halving::Difference,
                (false, true) => Halving::RoundedSum,
                (false, false) => Halving::Sum,
            };
            halved(of, bits, signed, a, b)
        }
        Op::ShiftVariable {
            signed,
            round,
            saturate: false,
        } => {
            let shifted = shift_lanes(bits, b.clone(), a.clone(), signed);
            if round {
                rounded(bits, b, a, signed, shifted)
            } else {
                shifted
            }
        }
        Op::PolynomialMultiply => polynomial_product(bits, a, b),
        Op::Float(op) => float_lanes(op, a, b, accumulator),
    }
    .into()
}

fn unary(op: Unary, bits: u8, value: Expr, accumulator: Expr) -> Expr {
    let zero = || Expr::number(0);
    let compare = |compare: Compare, value: Expr| match compare {
        Compare::Greater => lanewise(LaneOp::GreaterSigned, bits, value, zero()),
        Compare::GreaterEqual => lanewise(LaneOp::GreaterEqualSigned, bits, value, zero()),
        Compare::Equal => lanewise(LaneOp::Equal, bits, value, zero()),
        Compare::LessEqual => lanewise(LaneOp::GreaterEqualSigned, bits, zero(), value),
        Compare::Less => lanewise(LaneOp::GreaterSigned, bits, zero(), value),
    };
    let power = |fraction: u8| Expr::number(u64::from((2f32).powi(i32::from(fraction)).to_bits()));
    match op {
        Unary::Reverse { region } => reverse_lanes(value, bits, region),
        Unary::PairwiseAdd { signed, accumulate } => {
            let wide = 2 * bits;
            let pairs = neighbours_added(wide, value, signed);
            if accumulate {
                lanewise(LaneOp::Add, wide, accumulator, pairs)
            } else {
                pairs
            }
        }
        Unary::CountLeadingSigns => leading_signs(bits, value),
        Unary::CountLeadingZeros => lanewise(LaneOp::CountLeadingZeros, bits, value, zero()),
        Unary::PopCount => lanewise(LaneOp::PopCount, bits, value, zero()),
        Unary::Not => complement(value),
        Unary::SaturatingAbsolute => absolute(LaneOp::SubSaturatingSigned, bits, value),
        Unary::SaturatingNegate => negated(LaneOp::SubSaturatingSigned, bits, value),
        Unary::Compare(compare_with) => compare(compare_with, value),
        Unary::Absolute => absolute(LaneOp::Sub, bits, value),
        Unary::Negate => negated(LaneOp::Sub, bits, value),
        Unary::FloatCompare(compare_with) => singles(&[value], |mut lane| {
            let value = flushed(lane.remove(0));
            let test = |op: fn(Precision) -> Operation, a, b| {
                truth(single(op(Precision::Single), vec![a, b]))
            };
            match compare_with {
                Compare::Greater => test(Operation::FloatLess, zero(), value),
                Compare::GreaterEqual => test(Operation::FloatLessEqual, zero(), value),
                Compare::Equal => test(Operation::FloatEqual, value, zero()),
                Compare::LessEqual => test(Operation::FloatLessEqual, value, zero()),
                Compare::Less => test(Operation::FloatLess, value, zero()),
            }
        }),
        Unary::FloatAbsolute => and(value, replicated(0x7fff_ffff, 32)),
        Unary::FloatNegate => Expr::bin(BinOp::Xor, value, Expr::number(replicated(SIGN, 32))),
        // Scaling by a power of two is exact for these.
        Unary::ToFloat { signed, fraction } => singles(&[value], |lane| {
            let converted = single(
                Operation::IntToFloat {
                    signed,
                    bits: 32,
                    to: Precision::Single,
                },
                lane,
            );
            if fraction == 0 {
                converted
            } else {
                single(
                    Operation::FloatDiv(Precision::Single),
                    vec![converted, power(fraction)],
                )
            }
        }),
        Unary::Estimate { square_root, float } => singles(&[value], |lane| {
            let of = if float {
                Estimated::Single { flushed: true }
            } else {
                Estimated::Fraction
            };
            single(Operation::ReciprocalEstimate { square_root, of }, lane)
        }),
        Unary::ToInteger { signed, fraction } => singles(&[value], |mut lane| {
            let value = lane.remove(0);
            let value = if fraction == 0 {
                value
            } else {
                single(
                    Operation::FloatMul(Precision::Single),
                    vec![value, power(fraction)],
                )
            };
            single(
                Operation::FloatToInt {
                    signed,
                    bits: 32,
                    from: Precision::Single,
                    invalid: vlk_ir::ir::Unrepresentable::saturating(vlk_ir::ir::Limit::Zero),
                    rounding: Rounding::TowardZero,
                },
                vec![value],
            )
        }),
    }
}

fn shifted(op: Shift, bits: u8, amount: u8, value: Expr, accumulator: Expr) -> Outcome {
    let count = u64::from(amount);
    match op {
        Shift::Left => lane_shift(LaneOp::ShiftLeft, bits, value, count),
        Shift::Right {
            signed,
            round,
            accumulate,
        } => {
            let shifted = shifted_right(bits, value, count, (signed, round));
            if accumulate {
                lanewise(LaneOp::Add, bits, accumulator, shifted)
            } else {
                shifted
            }
        }
        Shift::InsertLeft => inserted(LaneOp::ShiftLeft, bits, value, count, accumulator),
        Shift::InsertRight => inserted(LaneOp::ShiftRight, bits, value, count, accumulator),
        Shift::SaturatingLeft(lanes) => {
            let shifted = lane_shift(LaneOp::ShiftLeft, bits, value.clone(), count);
            let Some(within) = left_within(bits, amount, value.clone(), lanes) else {
                return shifted.into();
            };
            let limit = limit(bits, value, (lanes.signed, lanes.unsigned));
            let value = selected(within.clone(), shifted, limit);
            return (value, complement(within)).into();
        }
    }
    .into()
}

/// What a lane that overflows to the left is held at: the limit on the side of its
/// value's sign, where the value is signed, of the signed or `unsigned` result.
fn limit(bits: u8, value: Expr, (signed, unsigned): (bool, bool)) -> Expr {
    match (signed, unsigned) {
        (true, false) => Expr::bin(
            BinOp::Xor,
            Expr::number(replicated(mask(u32::from(bits) - 1), bits)),
            signs(bits, value),
        ),
        (true, true) => complement(signs(bits, value)),
        (false, _) => Expr::number(u64::MAX),
    }
}

/// All ones in the lanes that `Shift::SaturatingLeft` leaves within the
/// limits: a signed lane to signed ones whose top `amount + 1` bits are all
/// equal, an unsigned lane whose top `amount` bits are clear, and a signed
/// lane to unsigned ones whose sign bit is clear too. None where every lane
/// is.
fn left_within(bits: u8, amount: u8, value: Expr, lanes: Saturation) -> Option<Expr> {
    let (value, below) = match (lanes.signed, lanes.unsigned) {
        (true, false) => (
            Expr::bin(BinOp::Xor, value.clone(), signs(bits, value)),
            bits - 1 - amount,
        ),
        (true, true) => (value, bits - amount.max(1)),
        (false, _) if amount == 0 => return None,
        (false, _) => (value, bits - amount),
    };
    Some(lanewise(
        LaneOp::Equal,
        bits,
        lane_shift(LaneOp::ShiftRight, bits, value, u64::from(below)),
        Expr::number(0),
    ))
}

/// All ones in the lanes that are negative.
fn signs(bits: u8, value: Expr) -> Expr {
    lane_shift(LaneOp::ShiftRightSigned, bits, value, u64::from(bits) - 1)
}

/// All ones in the lanes whose low byte is negative.
fn negative_counts(bits: u8, count: Expr) -> Expr {
    signs(
        bits,
        lane_shift(LaneOp::ShiftLeft, bits, count, u64::from(bits) - 8),
    )
}

/// Each lane shifted by the signed low byte of the count's lane.
fn shift_lanes(bits: u8, value: Expr, count: Expr, signed: bool) -> Expr {
    let op = if signed {
        LaneOp::ShiftVariableSigned
    } else {
        LaneOp::ShiftVariableUnsigned
    };
    lanewise(op, bits, value, count)
}

/// The shifted lanes plus the last bit a right shift drops, as VRSHL and
/// VQRSHL round.
fn rounded(bits: u8, value: Expr, count: Expr, signed: bool, shifted: Expr) -> Expr {
    let one = Expr::number(replicated(1, bits));
    let last = shift_lanes(
        bits,
        value,
        lanewise(LaneOp::Add, bits, count.clone(), one.clone()),
        signed,
    );
    lanewise(
        LaneOp::Add,
        bits,
        shifted,
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::And, last, one),
            negative_counts(bits, count),
        ),
    )
}

/// All ones in the lanes where the left shift `shifted` loses bits.
fn shift_overflow(bits: u8, value: Expr, count: Expr, signed: bool, shifted: Expr) -> Expr {
    let back = shift_lanes(
        bits,
        shifted,
        lanewise(LaneOp::Sub, bits, Expr::number(0), count.clone()),
        signed,
    );
    Expr::bin(
        BinOp::And,
        complement(lanewise(LaneOp::Equal, bits, back, value)),
        complement(negative_counts(bits, count)),
    )
}

/// The exclusive-or of the first source shifted left by each set bit of the
/// second's low byte.
fn polynomial_product(bits: u8, a: Expr, b: Expr) -> Expr {
    (0..8).fold(Expr::number(0), |product, bit| {
        let set = Expr::bin(
            BinOp::Mul,
            and(
                Expr::bin(BinOp::Shr, b.clone(), Expr::number(bit)),
                replicated(1, bits),
            ),
            Expr::number(mask(u32::from(bits))),
        );
        Expr::bin(
            BinOp::Xor,
            product,
            Expr::bin(
                BinOp::And,
                lane_shift(LaneOp::ShiftLeft, bits, a.clone(), bit),
                set,
            ),
        )
    })
}

/// Twice the wide product, and all ones in the lanes where it overflows: only the
/// square of the narrow lane's smallest number does.
fn doubled(wide: u8, product: Expr) -> (Expr, Expr) {
    let doubled = lanewise(LaneOp::Add, wide, product.clone(), product);
    let smallest = Expr::number(replicated(1 << (u64::from(wide) - 1), wide));
    let overflow = lanewise(LaneOp::Equal, wide, doubled.clone(), smallest);
    (Expr::bin(BinOp::Xor, doubled, overflow.clone()), overflow)
}

fn long(op: Long, bits: u8, signed: bool, a: Expr, b: Expr, accumulator: Expr) -> Outcome {
    let wide = 2 * bits;
    let product = |a, b| lanewise(LaneOp::Mul, wide, a, b);
    let accumulated = |a, b, accumulator: Expr, saturating, wrapping| {
        let (doubled, overflow) = doubled(wide, product(a, b));
        let value = lanewise(saturating, wide, accumulator.clone(), doubled.clone());
        let wrapped = lanewise(wrapping, wide, accumulator, doubled);
        let saturated = Expr::bin(BinOp::Xor, value.clone(), wrapped);
        Outcome::from((value, Expr::bin(BinOp::Or, overflow, saturated)))
    };
    match op {
        Long::Add => lanewise(LaneOp::Add, wide, a, b),
        Long::Subtract => lanewise(LaneOp::Sub, wide, a, b),
        Long::Multiply => product(a, b),
        Long::MultiplyAdd => lanewise(LaneOp::Add, wide, accumulator, product(a, b)),
        Long::MultiplySubtract => lanewise(LaneOp::Sub, wide, accumulator, product(a, b)),
        Long::AbsoluteDifference { accumulate } => {
            let difference = absolute_difference(wide, signed, a, b);
            if accumulate {
                lanewise(LaneOp::Add, wide, accumulator, difference)
            } else {
                difference
            }
        }
        Long::PolynomialMultiply => polynomial_product(wide, a, b),
        Long::DoublingMultiply => return doubled(wide, product(a, b)).into(),
        Long::DoublingMultiplyAdd => {
            let (saturating, wrapping) = (LaneOp::AddSaturatingSigned, LaneOp::Add);
            return accumulated(a, b, accumulator, saturating, wrapping);
        }
        Long::DoublingMultiplySubtract => {
            let (saturating, wrapping) = (LaneOp::SubSaturatingSigned, LaneOp::Sub);
            return accumulated(a, b, accumulator, saturating, wrapping);
        }
    }
    .into()
}

fn narrow(op: Narrow, bits: u8, n: u8, m: u8) -> Outcome {
    let wide = 2 * bits;
    let both = |f: &dyn Fn(u8) -> Expr| (f(0), f(1));
    let value = match op {
        Narrow::Truncate => both(&|part| half(n + part)),
        Narrow::Saturate {
            lanes: Saturation { signed, unsigned },
            round,
            amount,
        } => {
            // A shift right by one bit or more leaves room for the rounding.
            let exact = both(&|part| match amount {
                0 => half(n + part),
                _ => shifted_right(wide, half(n + part), amount.into(), (signed, round)),
            });
            let value = held_narrow(exact.clone(), wide, (signed, unsigned));
            let back = widened(value.clone(), bits, !unsigned);
            let changed = Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::Xor, back.0, exact.0),
                Expr::bin(BinOp::Xor, back.1, exact.1),
            );
            return (value, changed).into();
        }
        Narrow::ShiftRight { round, amount } => {
            both(&|part| shifted_right(wide, half(n + part), amount.into(), (false, round)))
        }
        Narrow::High { subtract, round } => {
            let op = if subtract { LaneOp::Sub } else { LaneOp::Add };
            both(&|part| high_half(op, wide, half(n + part), half(m + part), round))
        }
    };
    narrowed(value, wide).into()
}

/// Halves to and from singles: a subnormal single counts as zero, halves
/// are never flushed, and a NaN gives the default NaN.
fn half_convert(to_half: bool, d: u8, m: u8) -> Vec<(u8, Expr)> {
    let lane = |register: u8, index: u64, bits: u32| {
        and(
            Expr::bin(
                BinOp::Shr,
                half(register),
                Expr::number(index * u64::from(bits)),
            ),
            mask(bits),
        )
    };
    let placed = |value: Expr, at: u64| Expr::bin(BinOp::Shl, value, Expr::number(at));
    if to_half {
        let value = (0..4).fold(Expr::number(0), |value, index| {
            let x = lane(m + (index / 2) as u8, index % 2, 32);
            let converted = Expr::select(
                Cond::Ne,
                64,
                single(
                    Operation::FloatUnordered(Precision::Single),
                    vec![x.clone(), x.clone()],
                ),
                Expr::number(0),
                Expr::number(0x7e00),
                single(Operation::FloatToHalf(Precision::Single), vec![flushed(x)]),
            );
            Expr::bin(BinOp::Or, value, placed(converted, 16 * index))
        });
        return vec![(d, value)];
    }
    (0..2)
        .map(|offset| {
            let value = (0..2).fold(Expr::number(0), |value, index| {
                let x = lane(m, 2 * offset + index, 16);
                let converted = quieted(single(
                    Operation::HalfToFloat {
                        to: Precision::Single,
                        quiet: true,
                    },
                    vec![x],
                ));
                Expr::bin(BinOp::Or, value, placed(converted, 32 * index))
            });
            (d + offset as u8, value)
        })
        .collect()
}

fn permute(op: Permute, bits: u8, d: u8, m: u8, count: u8) -> Vec<(u8, Expr)> {
    let registers = |first: u8| (0..count).map(move |offset| first + offset);
    let pairs = || registers(d).map(half).zip(registers(m).map(half));
    let values: Vec<Expr> = match op {
        Permute::Swap => registers(m).chain(registers(d)).map(half).collect(),
        Permute::Transpose => {
            let (even, odd): (Vec<Expr>, Vec<Expr>) =
                pairs().map(|(x, y)| transposed(x, y, bits)).unzip();
            even.into_iter().chain(odd).collect()
        }
        Permute::Zip => pairs()
            .map(|(x, y)| interleaved(x, y, bits))
            .flat_map(|(low, high)| [low, high])
            .collect(),
        Permute::Unzip => {
            let all: Vec<Expr> = registers(d).chain(registers(m)).map(half).collect();
            [false, true]
                .into_iter()
                .flat_map(|odd| {
                    all.as_chunks()
                        .0
                        .iter()
                        .map(move |[low, high]| every_other((low.clone(), high.clone()), bits, odd))
                })
                .collect()
        }
    };
    registers(d).chain(registers(m)).zip(values).collect()
}

impl Structures {
    fn bytes(&self) -> u8 {
        self.bits / 8
    }

    fn transferred(&self) -> i64 {
        i64::from(match self.access {
            Access::Multiple => 8 * self.registers * self.structures,
            Access::Lane(_) | Access::AllLanes => self.bytes() * self.structures,
        })
    }

    fn register(&self, structure: u8, offset: u8) -> u8 {
        self.first + structure * self.spacing + offset
    }

    fn execute(self, lifter: &mut Lifter<'_>, pc: u64, thumb: bool) {
        let image = lifter.image;
        let bytes = self.bytes();
        let at =
            |lifter: &Lifter<'_>, offset: u64| lifter.located(self.base, offset as i64, pc, thumb);
        let load = |lifter: &Lifter<'_>, offset: u64, width: u8| {
            lifter.load(at(lifter, offset), width, false)
        };
        let mut writes = Vec::new();
        // What registers get from those a load has written, so that memory is read once.
        let mut copied = Vec::new();
        let mut stores = Vec::new();
        match self.access {
            // With one element per structure a register's lanes are a
            // doubleword in memory.
            Access::Multiple if self.structures == 1 => {
                let order = |value| lanes_in_memory(value, self.bits, image);
                for offset in 0..self.registers {
                    let register = self.register(0, offset);
                    if self.load {
                        writes.push((register, load(lifter, 8 * u64::from(offset), 8)));
                        copied.push((register, order(half(register))));
                    } else {
                        stores.push((8 * u64::from(offset), order(half(register)), 8));
                    }
                }
            }
            Access::Multiple => {
                let elements = 64 / self.bits;
                for structure in 0..self.structures {
                    for offset in 0..self.registers {
                        let register = self.register(structure, offset);
                        let mut value = Expr::number(0);
                        for element in 0..elements {
                            let at = u64::from(
                                ((offset * elements + element) * self.structures + structure)
                                    * bytes,
                            );
                            let shift = u64::from(element) * u64::from(self.bits);
                            if self.load {
                                value = Expr::bin(
                                    BinOp::Or,
                                    value,
                                    Expr::bin(
                                        BinOp::Shl,
                                        load(lifter, at, bytes),
                                        Expr::number(shift),
                                    ),
                                );
                            } else {
                                let lane = Scalar {
                                    register,
                                    index: element,
                                };
                                stores.push((at, lane_value(lane, self.bits), bytes));
                            }
                        }
                        if self.load {
                            writes.push((register, value));
                        }
                    }
                }
            }
            Access::Lane(index) => {
                let shift = u64::from(index) * u64::from(self.bits);
                for structure in 0..self.structures {
                    let register = self.register(structure, 0);
                    let at = u64::from(structure * bytes);
                    if self.load {
                        let kept = and(half(register), !(mask(u32::from(self.bits)) << shift));
                        let value = Expr::bin(
                            BinOp::Or,
                            kept,
                            Expr::bin(BinOp::Shl, load(lifter, at, bytes), Expr::number(shift)),
                        );
                        writes.push((register, value));
                    } else {
                        let lane = Scalar { register, index };
                        stores.push((at, lane_value(lane, self.bits), bytes));
                    }
                }
            }
            Access::AllLanes => {
                for structure in 0..self.structures {
                    let value =
                        replicate(load(lifter, u64::from(structure * bytes), bytes), self.bits);
                    let first = self.register(structure, 0);
                    writes.push((first, value));
                    for offset in 1..self.registers {
                        copied.push((self.register(structure, offset), half(first)));
                    }
                }
            }
        }
        write(lifter, writes);
        for (register, value) in copied {
            if value != half(register) {
                lifter.out.assign(D0 + RegisterIndex::from(register), value);
            }
        }
        for (offset, value, width) in stores {
            let addr = at(lifter, offset);
            lifter.out.store(addr, value, width);
        }
        let advance = match self.writeback {
            Writeback::None => return,
            Writeback::Transfer => Expr::number(self.transferred() as u64),
            Writeback::Register(register) => Expr::reg(RegisterIndex::from(register), 32),
        };
        let base = lifter.located(self.base, 0, pc, thumb);
        let moved = lifter.displaced(self.base, base, BinOp::Add, advance);
        lifter.assign(self.base, moved);
    }
}

impl Instruction {
    /// The general registers the instruction writes, each a bit.
    pub(super) fn written(&self) -> u16 {
        match *self {
            Self::FromLane { core, .. } => 1 << core,
            Self::Structures(Structures {
                base,
                writeback: Writeback::Transfer | Writeback::Register(_),
                ..
            }) => 1 << base,
            _ => 0,
        }
    }

    /// The register that addresses the memory the instruction accesses.
    pub(super) fn base(&self) -> Option<u8> {
        match self {
            Self::Structures(structures) => Some(structures.base),
            _ => None,
        }
    }

    pub(super) fn execute(self, lifter: &mut Lifter<'_>, pc: u64, thumb: bool) {
        let mut saturated = None;
        let mut value = |outcome: Outcome| {
            if let Some(more) = outcome.saturated {
                saturated = Some(match saturated.take() {
                    Some(all) => Expr::bin(BinOp::Or, all, more),
                    None => more,
                });
            }
            outcome.value
        };
        let writes: Vec<(u8, Expr)> = match self {
            Self::Lanes {
                op,
                bits,
                d,
                n,
                m,
                count,
            } => (0..count)
                .map(|offset| {
                    let (a, b) = (half(n + offset), source(m, bits, offset));
                    let d = d + offset;
                    (d, value(lanes(op, bits, a, b, half(d))))
                })
                .collect(),
            Self::Pairwise { op, bits, d, n, m } => {
                let [even, odd] =
                    [false, true].map(|odd| every_other((half(n), half(m)), bits, odd));
                vec![(d, value(lanes(op, bits, even, odd, half(d))))]
            }
            Self::Unary {
                op,
                bits,
                d,
                m,
                count,
            } => (0..count)
                .map(|offset| {
                    let (d, source) = (d + offset, half(m + offset));
                    let result = unary(op, bits, source.clone(), half(d));
                    let outcome = match op {
                        Unary::SaturatingAbsolute | Unary::SaturatingNegate => {
                            let smallest = replicated(1 << (u64::from(bits) - 1), bits);
                            let smallest = Expr::number(smallest);
                            (result, lanewise(LaneOp::Equal, bits, source, smallest)).into()
                        }
                        _ => result.into(),
                    };
                    (d, value(outcome))
                })
                .collect(),
            Self::Shift {
                op,
                bits,
                amount,
                d,
                m,
                count,
            } => (0..count)
                .map(|offset| {
                    let (d, source) = (d + offset, half(m + offset));
                    (d, value(shifted(op, bits, amount, source, half(d))))
                })
                .collect(),
            Self::Long {
                op,
                bits,
                signed,
                d,
                n,
                m,
                wide,
            } => {
                let a = if wide {
                    (half(n), half(n + 1))
                } else {
                    widened(half(n), bits, signed)
                };
                let b = widened(source(m, bits, 0), bits, signed);
                [(d, a.0, b.0), (d + 1, a.1, b.1)]
                    .map(|(d, a, b)| (d, value(long(op, bits, signed, a, b, half(d)))))
                    .into()
            }
            Self::ShiftLong {
                bits,
                signed,
                amount,
                d,
                m,
            } => {
                let shift = |value| match amount {
                    0 => value,
                    _ => lane_shift(LaneOp::ShiftLeft, 2 * bits, value, amount.into()),
                };
                let (low, high) = widened(half(m), bits, signed);
                vec![(d, shift(low)), (d + 1, shift(high))]
            }
            Self::Narrow { op, bits, d, n, m } => vec![(d, value(narrow(op, bits, n, m)))],
            // The standard status value takes the half-precision format
            // from the status register.
            Self::HalfConvert { to_half, d, m } => {
                if !lifter.out.control.clear(float::HALF_FORMAT) {
                    lifter.out.stmts.push(Stmt::unsupported(format!(
                        "ARM {self} after a write of the floating-point status register's half-precision format"
                    )));
                    return;
                }
                half_convert(to_half, d, m)
            }
            Self::Immediate {
                kind,
                value,
                d,
                count,
                ..
            } => (0..count)
                .map(|offset| {
                    let current = half(d + offset);
                    let value = match kind {
                        Immediate::Move | Immediate::Not => Expr::number(value),
                        Immediate::Or => Expr::bin(BinOp::Or, current, Expr::number(value)),
                        Immediate::Clear => and(current, value),
                    };
                    (d + offset, value)
                })
                .collect(),
            Self::Permute {
                op,
                bits,
                d,
                m,
                count,
            } => permute(op, bits, d, m, count),
            Self::Table {
                d,
                n,
                length,
                m,
                extend,
            } => {
                let outside = if extend { half(d) } else { Expr::number(0) };
                vec![(
                    d,
                    looked_up(half(m), outside, (0..length).map(|part| half(n + part))),
                )]
            }
            Self::Extract {
                bytes,
                d,
                n,
                m,
                count,
            } => {
                let parts: Vec<Expr> = (0..count)
                    .map(|offset| half(n + offset))
                    .chain((0..count).map(|offset| half(m + offset)))
                    .collect();
                (0..count)
                    .map(|offset| {
                        (
                            d + offset,
                            window(&parts, 8 * u64::from(bytes) + 64 * u64::from(offset)),
                        )
                    })
                    .collect()
            }
            Self::Duplicate {
                bits,
                d,
                count,
                lane,
            } => (0..count)
                .map(|offset| (d + offset, replicate(lane_value(lane, bits), bits)))
                .collect(),
            Self::DuplicateCore {
                bits,
                d,
                count,
                core,
            } => (0..count)
                .map(|offset| {
                    (
                        d + offset,
                        replicate(Expr::reg(RegisterIndex::from(core), 32), bits),
                    )
                })
                .collect(),
            Self::ToLane { bits, lane, core } => {
                let shift = u64::from(lane.index) * u64::from(bits);
                let mask = mask(u32::from(bits));
                vec![(
                    lane.register,
                    Expr::bin(
                        BinOp::Or,
                        and(half(lane.register), !(mask << shift)),
                        Expr::bin(
                            BinOp::Shl,
                            and(Expr::reg(RegisterIndex::from(core), 32), mask),
                            Expr::number(shift),
                        ),
                    ),
                )]
            }
            Self::FromLane {
                bits,
                signed,
                lane,
                core,
            } => {
                let value = lane_value(lane, bits);
                let value = if signed && bits < 32 {
                    Expr::SignExtend {
                        value: Box::new(value),
                        width: bits / 8,
                    }
                } else {
                    value
                };
                lifter.assign(core, value);
                return;
            }
            Self::Structures(structures) => {
                structures.execute(lifter, pc, thumb);
                return;
            }
        };
        if let Some(saturated) = saturated {
            let (zero, one) = (Expr::number(0), Expr::number(1));
            let set = Expr::select(Cond::Ne, 64, saturated, zero.clone(), one, zero);
            let value = Expr::bin(BinOp::Or, Expr::reg(QC, 64), set);
            lifter.out.assign(QC, value);
        }
        write(lifter, writes);
    }
}

fn vector(first: u8, count: u8) -> String {
    if count == 2 {
        format!("q{}", first / 2)
    } else {
        format!("d{first}")
    }
}

fn signedness(signed: bool) -> char {
    if signed { 's' } else { 'u' }
}

/// The mnemonic and the data type's letter of a lane operation.
fn op_name(op: Op) -> (&'static str, Element) {
    match op {
        Op::Lane(op) => match op {
            LaneOp::Add => ("vadd", Element::Of('i')),
            LaneOp::Sub => ("vsub", Element::Of('i')),
            LaneOp::Mul => ("vmul", Element::Of('i')),
            LaneOp::Equal => ("vceq", Element::Of('i')),
            LaneOp::GreaterSigned => ("vcgt", Element::Of('s')),
            LaneOp::GreaterUnsigned => ("vcgt", Element::Of('u')),
            LaneOp::GreaterEqualSigned => ("vcge", Element::Of('s')),
            LaneOp::GreaterEqualUnsigned => ("vcge", Element::Of('u')),
            LaneOp::MaxSigned => ("vmax", Element::Of('s')),
            LaneOp::MaxUnsigned => ("vmax", Element::Of('u')),
            LaneOp::MinSigned => ("vmin", Element::Of('s')),
            LaneOp::MinUnsigned => ("vmin", Element::Of('u')),
            LaneOp::AddSaturatingSigned => ("vqadd", Element::Of('s')),
            LaneOp::AddSaturatingUnsigned => ("vqadd", Element::Of('u')),
            LaneOp::SubSaturatingSigned => ("vqsub", Element::Of('s')),
            LaneOp::SubSaturatingUnsigned => ("vqsub", Element::Of('u')),
            _ => ("v?", Element::Untyped),
        },
        Op::MultiplyAdd => ("vmla", Element::Of('i')),
        Op::MultiplySubtract => ("vmls", Element::Of('i')),
        Op::And => ("vand", Element::Untyped),
        Op::AndNot => ("vbic", Element::Untyped),
        Op::Or => ("vorr", Element::Untyped),
        Op::OrNot => ("vorn", Element::Untyped),
        Op::Xor => ("veor", Element::Untyped),
        Op::Select => ("vbsl", Element::Untyped),
        Op::Insert { where_set: true } => ("vbit", Element::Untyped),
        Op::Insert { where_set: false } => ("vbif", Element::Untyped),
        Op::Test => ("vtst", Element::Bits),
        Op::AbsoluteDifference { signed, accumulate } => (
            if accumulate { "vaba" } else { "vabd" },
            Element::Of(signedness(signed)),
        ),
        Op::Halving {
            subtract,
            round,
            signed,
        } => (
            match (subtract, round) {
                (true, _) => "vhsub",
                (false, true) => "vrhadd",
                (false, false) => "vhadd",
            },
            Element::Of(signedness(signed)),
        ),
        Op::ShiftVariable {
            signed,
            round,
            saturate,
        } => (
            match (round, saturate) {
                (false, false) => "vshl",
                (false, true) => "vqshl",
                (true, false) => "vrshl",
                (true, true) => "vqrshl",
            },
            Element::Of(signedness(signed)),
        ),
        Op::PolynomialMultiply => ("vmul", Element::Of('p')),
        Op::DoublingMultiplyHigh { round } => {
            (if round { "vqrdmulh" } else { "vqdmulh" }, Element::Of('s'))
        }
        Op::Float(op) => (
            match op {
                Float::Add => "vadd",
                Float::Subtract => "vsub",
                Float::Multiply => "vmul",
                Float::MultiplyAdd => "vmla",
                Float::MultiplySubtract => "vmls",
                Float::AbsoluteDifference => "vabd",
                Float::Equal => "vceq",
                Float::GreaterEqual => "vcge",
                Float::Greater => "vcgt",
                Float::AbsoluteGreaterEqual => "vacge",
                Float::AbsoluteGreater => "vacgt",
                Float::Max => "vmax",
                Float::Min => "vmin",
                Float::FusedMultiplyAdd => "vfma",
                Float::FusedMultiplySubtract => "vfms",
                Float::ReciprocalStep => "vrecps",
                Float::ReciprocalSquareRootStep => "vrsqrts",
            },
            Element::Of('f'),
        ),
    }
}

/// The data type in a mnemonic.
enum Element {
    Untyped,
    /// Its size alone.
    Bits,
    /// Its size after a letter.
    Of(char),
}

fn typed(f: &mut fmt::Formatter<'_>, name: &str, element: Element, bits: u8) -> fmt::Result {
    match element {
        Element::Untyped => write!(f, "{name} "),
        Element::Bits => write!(f, "{name}.{bits} "),
        Element::Of(letter) => write!(f, "{name}.{letter}{bits} "),
    }
}

fn compare_name(compare: Compare) -> &'static str {
    match compare {
        Compare::Greater => "vcgt",
        Compare::GreaterEqual => "vcge",
        Compare::Equal => "vceq",
        Compare::LessEqual => "vcle",
        Compare::Less => "vclt",
    }
}

impl fmt::Display for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "d{}[{}]", self.register, self.index)
    }
}

impl fmt::Display for Instruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let second = |m: &Source, count| match m {
            Source::Register(m) => vector(*m, count),
            Source::Scalar(lane) => lane.to_string(),
        };
        match self {
            Self::Lanes {
                op,
                bits,
                d,
                n,
                m,
                count,
            } => {
                let (name, kind) = op_name(*op);
                typed(f, name, kind, *bits)?;
                let (first, second) = (vector(*n, *count), second(m, *count));
                // A shift by registers names the shifted one first.
                let (first, second) = if matches!(op, Op::ShiftVariable { .. }) {
                    (second, first)
                } else {
                    (first, second)
                };
                write!(f, "{}, {first}, {second}", vector(*d, *count))
            }
            Self::Pairwise { op, bits, d, n, m } => {
                let (name, kind) = op_name(*op);
                typed(f, &format!("vp{}", &name[1..]), kind, *bits)?;
                write!(f, "d{d}, d{n}, d{m}")
            }
            Self::Unary {
                op,
                bits,
                d,
                m,
                count,
            } => {
                let (name, kind, bits) = match op {
                    Unary::Reverse { region } => (format!("vrev{region}"), Element::Bits, *bits),
                    Unary::PairwiseAdd { signed, accumulate } => (
                        if *accumulate { "vpadal" } else { "vpaddl" }.into(),
                        Element::Of(signedness(*signed)),
                        *bits,
                    ),
                    Unary::CountLeadingSigns => ("vcls".into(), Element::Of('s'), *bits),
                    Unary::CountLeadingZeros => ("vclz".into(), Element::Of('i'), *bits),
                    Unary::PopCount => ("vcnt".into(), Element::Bits, *bits),
                    Unary::Not => ("vmvn".into(), Element::Untyped, *bits),
                    Unary::SaturatingAbsolute => ("vqabs".into(), Element::Of('s'), *bits),
                    Unary::SaturatingNegate => ("vqneg".into(), Element::Of('s'), *bits),
                    Unary::Compare(compare) => {
                        (compare_name(*compare).into(), Element::Of('s'), *bits)
                    }
                    Unary::Absolute => ("vabs".into(), Element::Of('s'), *bits),
                    Unary::Negate => ("vneg".into(), Element::Of('s'), *bits),
                    Unary::FloatCompare(compare) => {
                        (compare_name(*compare).into(), Element::Of('f'), 32)
                    }
                    Unary::FloatAbsolute => ("vabs".into(), Element::Of('f'), 32),
                    Unary::FloatNegate => ("vneg".into(), Element::Of('f'), 32),
                    Unary::ToFloat { signed, .. } => (
                        format!("vcvt.f32.{}32", signedness(*signed)),
                        Element::Untyped,
                        32,
                    ),
                    Unary::ToInteger { signed, .. } => (
                        format!("vcvt.{}32.f32", signedness(*signed)),
                        Element::Untyped,
                        32,
                    ),
                    Unary::Estimate { square_root, float } => (
                        if *square_root { "vrsqrte" } else { "vrecpe" }.into(),
                        Element::Of(if *float { 'f' } else { 'u' }),
                        32,
                    ),
                };
                typed(f, &name, kind, bits)?;
                write!(f, "{}, {}", vector(*d, *count), vector(*m, *count))?;
                match op {
                    Unary::ToFloat { fraction, .. } | Unary::ToInteger { fraction, .. }
                        if *fraction > 0 =>
                    {
                        write!(f, ", #{fraction}")
                    }
                    Unary::Compare(_) | Unary::FloatCompare(_) => write!(f, ", #0"),
                    _ => Ok(()),
                }
            }
            Self::Shift {
                op,
                bits,
                amount,
                d,
                m,
                count,
            } => {
                let (name, kind) = match op {
                    Shift::Left => ("vshl", Element::Of('i')),
                    Shift::Right {
                        signed,
                        round,
                        accumulate,
                    } => (
                        match (round, accumulate) {
                            (false, false) => "vshr",
                            (false, true) => "vsra",
                            (true, false) => "vrshr",
                            (true, true) => "vrsra",
                        },
                        Element::Of(signedness(*signed)),
                    ),
                    Shift::InsertLeft => ("vsli", Element::Bits),
                    Shift::InsertRight => ("vsri", Element::Bits),
                    Shift::SaturatingLeft(Saturation { signed, unsigned }) => (
                        if *signed && *unsigned {
                            "vqshlu"
                        } else {
                            "vqshl"
                        },
                        Element::Of(signedness(*signed)),
                    ),
                };
                typed(f, name, kind, *bits)?;
                write!(
                    f,
                    "{}, {}, #{amount}",
                    vector(*d, *count),
                    vector(*m, *count)
                )
            }
            Self::Long {
                op,
                bits,
                signed,
                d,
                n,
                m,
                wide,
            } => {
                let name = match op {
                    Long::Add => "vadd",
                    Long::Subtract => "vsub",
                    Long::Multiply => "vmull",
                    Long::MultiplyAdd => "vmlal",
                    Long::MultiplySubtract => "vmlsl",
                    Long::AbsoluteDifference { accumulate: true } => "vabal",
                    Long::AbsoluteDifference { accumulate: false } => "vabdl",
                    Long::PolynomialMultiply => "vmull",
                    Long::DoublingMultiply => "vqdmull",
                    Long::DoublingMultiplyAdd => "vqdmlal",
                    Long::DoublingMultiplySubtract => "vqdmlsl",
                };
                let suffix = match op {
                    Long::Add | Long::Subtract if *wide => "w",
                    Long::Add | Long::Subtract => "l",
                    _ => "",
                };
                typed(
                    f,
                    &format!("{name}{suffix}"),
                    Element::Of(if matches!(op, Long::PolynomialMultiply) {
                        'p'
                    } else {
                        signedness(*signed)
                    }),
                    *bits,
                )?;
                write!(
                    f,
                    "{}, {}, {}",
                    vector(*d, 2),
                    vector(*n, if *wide { 2 } else { 1 }),
                    second(m, 1)
                )
            }
            Self::ShiftLong {
                bits,
                signed,
                amount,
                d,
                m,
            } => {
                if *amount == 0 {
                    typed(f, "vmovl", Element::Of(signedness(*signed)), *bits)?;
                    write!(f, "{}, d{m}", vector(*d, 2))
                } else {
                    typed(f, "vshll", Element::Of(signedness(*signed)), *bits)?;
                    write!(f, "{}, d{m}, #{amount}", vector(*d, 2))
                }
            }
            Self::Narrow { op, bits, d, n, m } => {
                let (name, kind) = match op {
                    Narrow::Truncate => ("vmovn", 'i'),
                    Narrow::Saturate {
                        lanes: Saturation { signed, unsigned },
                        round,
                        amount,
                    } => (
                        match (amount, round, *signed && *unsigned) {
                            (0, _, false) => "vqmovn",
                            (0, _, true) => "vqmovun",
                            (_, false, false) => "vqshrn",
                            (_, false, true) => "vqshrun",
                            (_, true, false) => "vqrshrn",
                            (_, true, true) => "vqrshrun",
                        },
                        signedness(*signed),
                    ),
                    Narrow::ShiftRight { round: false, .. } => ("vshrn", 'i'),
                    Narrow::ShiftRight { round: true, .. } => ("vrshrn", 'i'),
                    Narrow::High { subtract, round } => (
                        match (subtract, round) {
                            (false, false) => "vaddhn",
                            (false, true) => "vraddhn",
                            (true, false) => "vsubhn",
                            (true, true) => "vrsubhn",
                        },
                        'i',
                    ),
                };
                typed(f, name, Element::Of(kind), 2 * bits)?;
                write!(f, "d{d}, {}", vector(*n, 2))?;
                match op {
                    Narrow::ShiftRight { amount, .. } | Narrow::Saturate { amount, .. }
                        if *amount > 0 =>
                    {
                        write!(f, ", #{amount}")
                    }
                    Narrow::High { .. } => write!(f, ", {}", vector(*m, 2)),
                    _ => Ok(()),
                }
            }
            Self::HalfConvert {
                to_half: true,
                d,
                m,
            } => write!(f, "vcvt.f16.f32 d{d}, {}", vector(*m, 2)),
            Self::HalfConvert {
                to_half: false,
                d,
                m,
            } => write!(f, "vcvt.f32.f16 {}, d{m}", vector(*d, 2)),
            Self::Immediate {
                kind,
                value,
                element: (letter, bits),
                d,
                count,
            } => {
                let name = match kind {
                    Immediate::Move => "vmov",
                    Immediate::Not => "vmvn",
                    Immediate::Or => "vorr",
                    Immediate::Clear => "vbic",
                };
                let shown = match kind {
                    Immediate::Move | Immediate::Or => *value,
                    Immediate::Not | Immediate::Clear => !*value,
                };
                let shown = shown & (u64::MAX >> (64 - bits));
                write!(f, "{name}.{letter}{bits} {}, ", vector(*d, *count))?;
                if *letter == 'f' {
                    write!(f, "#{:?}", f32::from_bits(shown as u32))
                } else {
                    write!(f, "#{shown:#x}")
                }
            }
            Self::Permute {
                op,
                bits,
                d,
                m,
                count,
            } => {
                let name = match op {
                    Permute::Swap => "vswp",
                    Permute::Transpose => "vtrn",
                    Permute::Unzip => "vuzp",
                    Permute::Zip => "vzip",
                };
                let element = match op {
                    Permute::Swap => Element::Untyped,
                    _ => Element::Bits,
                };
                typed(f, name, element, *bits)?;
                write!(f, "{}, {}", vector(*d, *count), vector(*m, *count))
            }
            Self::Table {
                d,
                n,
                length,
                m,
                extend,
            } => {
                let list = (0..*length)
                    .map(|offset| format!("d{}", n + offset))
                    .collect::<Vec<_>>()
                    .join(", ");
                let name = if *extend { "vtbx" } else { "vtbl" };
                write!(f, "{name}.8 d{d}, {{{list}}}, d{m}")
            }
            Self::Extract {
                bytes,
                d,
                n,
                m,
                count,
            } => write!(
                f,
                "vext.8 {}, {}, {}, #{bytes}",
                vector(*d, *count),
                vector(*n, *count),
                vector(*m, *count)
            ),
            Self::Duplicate {
                bits,
                d,
                count,
                lane,
            } => write!(f, "vdup.{bits} {}, {lane}", vector(*d, *count)),
            Self::DuplicateCore {
                bits,
                d,
                count,
                core,
            } => write!(
                f,
                "vdup.{bits} {}, {core}",
                vector(*d, *count),
                core = Name(*core)
            ),
            Self::ToLane { bits, lane, core } => {
                write!(f, "vmov.{bits} {lane}, {core}", core = Name(*core))
            }
            Self::FromLane {
                bits,
                signed,
                lane,
                core,
            } => {
                if *bits == 32 {
                    write!(f, "vmov.32 {core}, {lane}", core = Name(*core))
                } else {
                    write!(
                        f,
                        "vmov.{}{bits} {core}, {lane}",
                        signedness(*signed),
                        core = Name(*core)
                    )
                }
            }
            Self::Structures(structures) => {
                let registers: Vec<String> = (0..structures.structures)
                    .flat_map(|structure| {
                        (0..structures.registers).map(move |offset| {
                            let register = structures.register(structure, offset);
                            match structures.access {
                                Access::Multiple => format!("d{register}"),
                                Access::Lane(index) => format!("d{register}[{index}]"),
                                Access::AllLanes => format!("d{register}[]"),
                            }
                        })
                    })
                    .collect();
                write!(
                    f,
                    "v{}{}.{} {{{}}}, [{}{}]",
                    if structures.load { "ld" } else { "st" },
                    structures.structures,
                    structures.bits,
                    registers.join(", "),
                    Name(structures.base),
                    match structures.align {
                        0 => String::new(),
                        align => format!(":{align}"),
                    }
                )?;
                match structures.writeback {
                    Writeback::None => Ok(()),
                    Writeback::Transfer => write!(f, "!"),
                    Writeback::Register(register) => {
                        write!(f, ", {register}", register = Name(register))
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod smt_tests;
