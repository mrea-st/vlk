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

use rustc_hash::FxHashSet;

use super::Lifter;
use super::float::address;
use crate::lift::Write;
use crate::lift::lanes::{
    absolute_difference, complement, lane_shift, lanewise, narrowed, ones, replicate, replicated,
    reverse_lanes, rounding_shift, window,
};
use vlk_arch::arch::arm32::{D0, QC};
use vlk_ir::ir::{BinOp, Cond, Expr, LaneOp, Operation, RegRef, Rounding, Stmt};
use vlk_types::types::Precision;

pub(super) use decode::decode;

/// Where an instruction keeps the values it computes from registers it then
/// overwrites, until it has computed them all.
const HELD: u16 = vlk_ir::ir::temporaries::ARM32_HELD;

const DEFAULT_NAN: u64 = 0x7fc0_0000;
const SIGN: u64 = 0x8000_0000;

/// A lane of a D register.
#[derive(Clone, Copy)]
pub(in crate::lift) struct Scalar {
    register: u8,
    index: u8,
}

/// The second source of a lane operation: a register, or one lane copied
/// into every lane.
#[derive(Clone, Copy)]
pub(in crate::lift) enum Source {
    Register(u8),
    Scalar(Scalar),
}

#[derive(Clone, Copy)]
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

#[derive(Clone, Copy)]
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

#[derive(Clone, Copy)]
pub(in crate::lift) enum Compare {
    Greater,
    GreaterEqual,
    Equal,
    LessEqual,
    Less,
}

#[derive(Clone, Copy)]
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

#[derive(Clone, Copy)]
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
#[derive(Clone, Copy)]
pub(in crate::lift) struct Saturation {
    signed: bool,
    unsigned: bool,
}

/// Lanes extended to twice their width, the first source's already wide
/// when `wide` is set.
#[derive(Clone, Copy)]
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
#[derive(Clone, Copy)]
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

#[derive(Clone, Copy)]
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

#[derive(Clone, Copy)]
pub(in crate::lift) enum Immediate {
    Move,
    Not,
    Or,
    Clear,
}

#[derive(Clone, Copy)]
pub(in crate::lift) enum Access {
    /// Every lane of the registers, the structures one after another.
    Multiple,
    /// One lane of each register.
    Lane(u8),
    /// One structure copied into every lane.
    AllLanes,
}

#[derive(Clone, Copy)]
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
#[derive(Clone, Copy)]
pub(in crate::lift) struct Structures {
    access: Access,
    load: bool,
    structures: u8,
    registers: u8,
    spacing: u8,
    bits: u8,
    first: u8,
    base: u8,
    writeback: Writeback,
}

/// An Advanced SIMD instruction. Registers are D register numbers; `count`
/// is two for a Q register.
#[derive(Clone, Copy)]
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

fn half(number: u8) -> Expr {
    Expr::reg(D0 + u16::from(number), 64)
}

fn lane_value(lane: Scalar, bits: u8) -> Expr {
    let value = Expr::bin(
        BinOp::Shr,
        half(lane.register),
        Expr::constant(u64::from(lane.index) * u64::from(bits)),
    );
    if bits == 64 {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::constant(ones(u64::from(bits))))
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
    let slots: Vec<u16> = writes
        .iter()
        .map(|(number, _)| D0 + u16::from(*number))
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
        lifter.out.preserve(Write::Register(temporary, None));
        lifter.out.stmts.push(Stmt::Assign {
            dest: RegRef {
                index: temporary,
                width: 64,
            },
            value,
            at: None,
        });
        values.push(Expr::reg(temporary, 64));
    }
    for (slot, value) in slots.into_iter().zip(values) {
        lifter.out.preserve(Write::Register(slot, Some(&value)));
        lifter.out.stmts.push(Stmt::Assign {
            dest: RegRef {
                index: slot,
                width: 64,
            },
            value,
            at: None,
        });
    }
}

fn select(cond: Cond, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        then: Box::new(then),
        els: Box::new(els),
    }
}

fn and(value: Expr, mask: u64) -> Expr {
    Expr::bin(BinOp::And, value, Expr::constant(mask))
}

fn single(op: Operation, args: Vec<Expr>) -> Expr {
    Expr::apply(op, args)
}

/// A single that is subnormal as zero of its sign.
fn flushed(value: Expr) -> Expr {
    select(
        Cond::Eq,
        and(value.clone(), 0x7f80_0000),
        Expr::constant(0),
        and(value.clone(), SIGN),
        value,
    )
}

/// A NaN as the default NaN.
fn quieted(value: Expr) -> Expr {
    select(
        Cond::Ne,
        single(
            Operation::FloatUnordered(Precision::Single),
            vec![value.clone(), value.clone()],
        ),
        Expr::constant(0),
        Expr::constant(DEFAULT_NAN),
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
    select(
        Cond::Cc,
        and(exact.clone(), 0x7fff_ffff_ffff_ffff),
        Expr::constant(smallest_normal),
        and(
            Expr::bin(BinOp::Shr, exact.clone(), Expr::constant(32)),
            SIGN,
        ),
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
    let smallest_normal = || Expr::constant(0x3810_0000_0000_0000);
    let below = select(
        Cond::Eq,
        magnitude.clone(),
        smallest_normal(),
        double(
            Operation::FloatLess,
            double(Operation::FloatMul, sum, error),
            Expr::constant(0),
        ),
        double(Operation::FloatLess, magnitude, smallest_normal()),
    );
    quieted(select(
        Cond::Ne,
        below,
        Expr::constant(0),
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
        select(
            Cond::Eq,
            and(value.clone(), mask),
            Expr::constant(equal),
            Expr::constant(1),
            Expr::constant(0),
        )
    };
    let infinite = |value: &Expr| test(value, 0x7fff_ffff, 0x7f80_0000);
    let zero = |value: &Expr| test(value, 0x7f80_0000, 0);
    let invalid = Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, infinite(&a), zero(&b)),
        Expr::bin(BinOp::And, zero(&a), infinite(&b)),
    );
    let float = |value: f32| Expr::constant(u64::from(value.to_bits()));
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
    select(
        Cond::Ne,
        invalid,
        Expr::constant(0),
        float(special),
        quieted(value),
    )
}

fn truth(value: Expr) -> Expr {
    Expr::bin(BinOp::Mul, value, Expr::constant(0xffff_ffff))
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
    let ordered = select(
        Cond::Ne,
        single(Operation::FloatLess(Precision::Single), vec![low, high]),
        Expr::constant(0),
        b.clone(),
        a.clone(),
    );
    select(
        Cond::Ne,
        single(
            Operation::FloatUnordered(Precision::Single),
            vec![a.clone(), b.clone()],
        ),
        Expr::constant(0),
        Expr::constant(DEFAULT_NAN),
        select(
            Cond::Eq,
            and(Expr::bin(BinOp::Or, a, b), 0x7fff_ffff),
            Expr::constant(0),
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
                    Expr::bin(BinOp::Shr, arg.clone(), Expr::constant(32))
                } else {
                    and(arg.clone(), 0xffff_ffff)
                }
            })
            .collect())
    };
    Expr::bin(
        BinOp::Or,
        lane(false),
        Expr::bin(BinOp::Shl, lane(true), Expr::constant(32)),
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
            Float::FusedMultiplySubtract => fused(
                Expr::bin(BinOp::Xor, a, Expr::constant(SIGN)),
                b,
                accumulator,
            ),
            Float::ReciprocalStep => step(2.0, false, a, b),
            Float::ReciprocalSquareRootStep => step(3.0, true, a, b),
        }
    })
}

/// One half of `op` on halves `a` and `b` of the sources and `accumulator`
/// of the destination.
pub(super) fn lanes(op: Op, bits: u8, a: Expr, b: Expr, accumulator: Expr) -> Expr {
    let shift = |signed: bool| {
        if signed {
            LaneOp::ShiftRightSigned
        } else {
            LaneOp::ShiftRight
        }
    };
    match op {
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
        Op::Select => Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::And, a, accumulator.clone()),
            Expr::bin(BinOp::And, b, complement(accumulator)),
        ),
        Op::Insert { where_set } => {
            let (from_source, from_destination) = if where_set {
                (b.clone(), complement(b))
            } else {
                (complement(b.clone()), b)
            };
            Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, a, from_source),
                Expr::bin(BinOp::And, accumulator, from_destination),
            )
        }
        Op::Test => complement(lanewise(
            LaneOp::Equal,
            bits,
            Expr::bin(BinOp::And, a, b),
            Expr::constant(0),
        )),
        Op::AbsoluteDifference { signed, accumulate } => {
            let difference = absolute_difference(bits, signed, a, b);
            if accumulate {
                lanewise(LaneOp::Add, bits, accumulator, difference)
            } else {
                difference
            }
        }
        // a + b = 2 (a & b) + (a ^ b) = 2 (a | b) - (a ^ b), and
        // a - b = (a ^ b) - 2 (~a & b), so halving needs no wider lane.
        Op::Halving {
            subtract,
            round,
            signed,
        } => {
            let half = lane_shift(
                shift(signed),
                bits,
                Expr::bin(BinOp::Xor, a.clone(), b.clone()),
                1,
            );
            match (subtract, round) {
                (false, false) => lanewise(LaneOp::Add, bits, Expr::bin(BinOp::And, a, b), half),
                (false, true) => lanewise(LaneOp::Sub, bits, Expr::bin(BinOp::Or, a, b), half),
                (true, _) => lanewise(
                    LaneOp::Sub,
                    bits,
                    half,
                    Expr::bin(BinOp::And, complement(a), b),
                ),
            }
        }
        Op::ShiftVariable {
            signed,
            round,
            saturate,
        } => {
            let shifted = shift_lanes(bits, b.clone(), a.clone(), signed);
            let result = if round {
                rounded(bits, b.clone(), a.clone(), signed, shifted.clone())
            } else {
                shifted.clone()
            };
            if saturate {
                saturated(bits, b, a, signed, shifted, result)
            } else {
                result
            }
        }
        Op::PolynomialMultiply => polynomial_product(bits, a, b),
        Op::DoublingMultiplyHigh { round } => doubling_multiply_high(bits, a, b, round),
        Op::Float(op) => float_lanes(op, a, b, accumulator),
    }
}

fn unary(op: Unary, bits: u8, value: Expr, accumulator: Expr) -> Expr {
    let zero = || Expr::constant(0);
    let compare = |compare: Compare, value: Expr| match compare {
        Compare::Greater => lanewise(LaneOp::GreaterSigned, bits, value, zero()),
        Compare::GreaterEqual => lanewise(LaneOp::GreaterEqualSigned, bits, value, zero()),
        Compare::Equal => lanewise(LaneOp::Equal, bits, value, zero()),
        Compare::LessEqual => lanewise(LaneOp::GreaterEqualSigned, bits, zero(), value),
        Compare::Less => lanewise(LaneOp::GreaterSigned, bits, zero(), value),
    };
    let power =
        |fraction: u8| Expr::constant(u64::from((2f32).powi(i32::from(fraction)).to_bits()));
    match op {
        Unary::Reverse { region } => reverse_lanes(value, bits, region),
        Unary::PairwiseAdd { signed, accumulate } => {
            let wide = 2 * bits;
            let (even, odd) = if signed {
                (
                    lane_shift(
                        LaneOp::ShiftRightSigned,
                        wide,
                        lane_shift(LaneOp::ShiftLeft, wide, value.clone(), u64::from(bits)),
                        u64::from(bits),
                    ),
                    lane_shift(LaneOp::ShiftRightSigned, wide, value, u64::from(bits)),
                )
            } else {
                (
                    and(value.clone(), replicated(ones(u64::from(bits)), wide)),
                    lane_shift(LaneOp::ShiftRight, wide, value, u64::from(bits)),
                )
            };
            let pairs = lanewise(LaneOp::Add, wide, even, odd);
            if accumulate {
                lanewise(LaneOp::Add, wide, accumulator, pairs)
            } else {
                pairs
            }
        }
        // The bits below the sign that match it are the leading zeros of
        // the lane exclusive-ored with itself shifted right, less one.
        Unary::CountLeadingSigns => lanewise(
            LaneOp::Sub,
            bits,
            lanewise(
                LaneOp::CountLeadingZeros,
                bits,
                Expr::bin(
                    BinOp::Xor,
                    value.clone(),
                    lane_shift(LaneOp::ShiftRightSigned, bits, value, 1),
                ),
                zero(),
            ),
            Expr::constant(replicated(1, bits)),
        ),
        Unary::CountLeadingZeros => lanewise(LaneOp::CountLeadingZeros, bits, value, zero()),
        Unary::PopCount => lanewise(LaneOp::PopCount, bits, value, zero()),
        Unary::Not => complement(value),
        Unary::SaturatingAbsolute => lanewise(
            LaneOp::MaxSigned,
            bits,
            value.clone(),
            lanewise(LaneOp::SubSaturatingSigned, bits, zero(), value),
        ),
        Unary::SaturatingNegate => lanewise(LaneOp::SubSaturatingSigned, bits, zero(), value),
        Unary::Compare(compare_with) => compare(compare_with, value),
        Unary::Absolute => lanewise(
            LaneOp::MaxSigned,
            bits,
            value.clone(),
            lanewise(LaneOp::Sub, bits, zero(), value),
        ),
        Unary::Negate => lanewise(LaneOp::Sub, bits, zero(), value),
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
        Unary::FloatNegate => Expr::bin(BinOp::Xor, value, Expr::constant(replicated(SIGN, 32))),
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
            single(Operation::ReciprocalEstimate { square_root, float }, lane)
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

fn shifted(op: Shift, bits: u8, amount: u8, value: Expr, accumulator: Expr) -> Expr {
    let amount64 = u64::from(amount);
    match op {
        Shift::Left => lane_shift(LaneOp::ShiftLeft, bits, value, amount64),
        Shift::Right {
            signed,
            round,
            accumulate,
        } => {
            let shifted = if round {
                rounding_shift(bits, value, amount64, signed)
            } else {
                lane_shift(
                    if signed {
                        LaneOp::ShiftRightSigned
                    } else {
                        LaneOp::ShiftRight
                    },
                    bits,
                    value,
                    amount64,
                )
            };
            if accumulate {
                lanewise(LaneOp::Add, bits, accumulator, shifted)
            } else {
                shifted
            }
        }
        Shift::InsertLeft => Expr::bin(
            BinOp::Or,
            lane_shift(LaneOp::ShiftLeft, bits, value, amount64),
            and(accumulator, replicated(ones(amount64), bits)),
        ),
        Shift::SaturatingLeft(lanes) => {
            let shifted = lane_shift(LaneOp::ShiftLeft, bits, value.clone(), amount64);
            let Some(within) = left_within(bits, amount, value.clone(), lanes) else {
                return shifted;
            };
            let limit = match (lanes.signed, lanes.unsigned) {
                (true, false) => Expr::bin(
                    BinOp::Xor,
                    Expr::constant(replicated(ones(u64::from(bits) - 1), bits)),
                    signs(bits, value),
                ),
                (true, true) => complement(signs(bits, value)),
                (false, _) => Expr::constant(u64::MAX),
            };
            Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, shifted, within.clone()),
                Expr::bin(BinOp::And, limit, complement(within)),
            )
        }
        Shift::InsertRight => Expr::bin(
            BinOp::Or,
            lane_shift(LaneOp::ShiftRight, bits, value, amount64),
            and(
                accumulator,
                replicated(
                    (ones(u64::from(bits)) << (u64::from(bits) - amount64)) & ones(u64::from(bits)),
                    bits,
                ),
            ),
        ),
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
        Expr::constant(0),
    ))
}

/// A D register's lanes of `bits` extended to twice the width, as the two
/// halves of a Q register.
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

/// Each lane shifted by the signed low byte of the count's lane; a signed
/// right shift is the logical one of the complement, complemented.
fn shift_lanes(bits: u8, value: Expr, count: Expr, signed: bool) -> Expr {
    if !signed {
        return lanewise(LaneOp::ShiftVariableUnsigned, bits, value, count);
    }
    let flip = Expr::bin(
        BinOp::And,
        signs(bits, value.clone()),
        negative_counts(bits, count.clone()),
    );
    Expr::bin(
        BinOp::Xor,
        lanewise(
            LaneOp::ShiftVariableUnsigned,
            bits,
            Expr::bin(BinOp::Xor, value, flip.clone()),
            count,
        ),
        flip,
    )
}

/// The shifted lanes plus the last bit a right shift drops, as VRSHL and
/// VQRSHL round.
fn rounded(bits: u8, value: Expr, count: Expr, signed: bool, shifted: Expr) -> Expr {
    let one = Expr::constant(replicated(1, bits));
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

/// `result` where the left shift `shifted` of the lane keeps its value, as
/// shifting it back shows, and the lane's limit of the value's sign where it
/// does not, as VQSHL and VQRSHL saturate.
fn saturated(
    bits: u8,
    value: Expr,
    count: Expr,
    signed: bool,
    shifted: Expr,
    result: Expr,
) -> Expr {
    let overflow = shift_overflow(bits, value.clone(), count, signed, shifted);
    let limit = if signed {
        Expr::bin(
            BinOp::Xor,
            Expr::constant(replicated(ones(u64::from(bits) - 1), bits)),
            signs(bits, value),
        )
    } else {
        Expr::constant(u64::MAX)
    };
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::And, result, complement(overflow.clone())),
        Expr::bin(BinOp::And, limit, overflow),
    )
}

/// All ones in the lanes where the left shift `shifted` loses bits.
fn shift_overflow(bits: u8, value: Expr, count: Expr, signed: bool, shifted: Expr) -> Expr {
    let back = shift_lanes(
        bits,
        shifted,
        lanewise(LaneOp::Sub, bits, Expr::constant(0), count.clone()),
        signed,
    );
    Expr::bin(
        BinOp::And,
        complement(lanewise(LaneOp::Equal, bits, back, value)),
        complement(negative_counts(bits, count)),
    )
}

/// All ones in the lanes where both sources hold the most negative value.
fn both_minimum(bits: u8, a: Expr, b: Expr) -> Expr {
    let minimum = || Expr::constant(replicated(1 << (u64::from(bits) - 1), bits));
    Expr::bin(
        BinOp::And,
        lanewise(LaneOp::Equal, bits, a, minimum()),
        lanewise(LaneOp::Equal, bits, b, minimum()),
    )
}

/// Nonzero where a lane of `lanes` saturates. A saturating sum or difference
/// never equals the wrapped one where it saturates.
fn lanes_saturation(op: Op, bits: u8, a: Expr, b: Expr) -> Option<Expr> {
    match op {
        Op::Lane(
            lane @ (LaneOp::AddSaturatingSigned
            | LaneOp::AddSaturatingUnsigned
            | LaneOp::SubSaturatingSigned
            | LaneOp::SubSaturatingUnsigned),
        ) => {
            let wrapping = if matches!(
                lane,
                LaneOp::AddSaturatingSigned | LaneOp::AddSaturatingUnsigned
            ) {
                LaneOp::Add
            } else {
                LaneOp::Sub
            };
            Some(Expr::bin(
                BinOp::Xor,
                lanewise(lane, bits, a.clone(), b.clone()),
                lanewise(wrapping, bits, a, b),
            ))
        }
        Op::ShiftVariable {
            signed,
            saturate: true,
            ..
        } => {
            let shifted = shift_lanes(bits, b.clone(), a.clone(), signed);
            Some(shift_overflow(bits, b, a, signed, shifted))
        }
        Op::DoublingMultiplyHigh { .. } => Some(both_minimum(bits, a, b)),
        _ => None,
    }
}

fn long_saturation(op: Long, bits: u8, a: Expr, b: Expr, accumulator: Expr) -> Option<Expr> {
    let wide = 2 * bits;
    let doubled = || doubled(wide, lanewise(LaneOp::Mul, wide, a.clone(), b.clone()));
    let product = || {
        lanewise(
            LaneOp::Equal,
            wide,
            doubled(),
            Expr::constant(replicated(ones(u64::from(wide) - 1), wide)),
        )
    };
    let accumulated = |saturating, wrapping| {
        Expr::bin(
            BinOp::Or,
            product(),
            Expr::bin(
                BinOp::Xor,
                lanewise(saturating, wide, accumulator.clone(), doubled()),
                lanewise(wrapping, wide, accumulator.clone(), doubled()),
            ),
        )
    };
    match op {
        Long::DoublingMultiply => Some(product()),
        Long::DoublingMultiplyAdd => Some(accumulated(LaneOp::AddSaturatingSigned, LaneOp::Add)),
        Long::DoublingMultiplySubtract => {
            Some(accumulated(LaneOp::SubSaturatingSigned, LaneOp::Sub))
        }
        _ => None,
    }
}

/// The exclusive-or of the first source shifted left by each set bit of the
/// second's low byte.
fn polynomial_product(bits: u8, a: Expr, b: Expr) -> Expr {
    (0..8).fold(Expr::constant(0), |product, bit| {
        let set = Expr::bin(
            BinOp::Mul,
            and(
                Expr::bin(BinOp::Shr, b.clone(), Expr::constant(bit)),
                replicated(1, bits),
            ),
            Expr::constant(ones(u64::from(bits))),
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

/// Only the most negative value squared overflows; it gives the most
/// negative value, which the maximum replaces.
fn doubling_multiply_high(bits: u8, a: Expr, b: Expr, round: bool) -> Expr {
    let lane = u64::from(bits);
    let low = lanewise(LaneOp::Mul, bits, a.clone(), b.clone());
    let high = lanewise(LaneOp::MulHighSigned, bits, a.clone(), b.clone());
    let doubled = Expr::bin(
        BinOp::Or,
        lane_shift(LaneOp::ShiftLeft, bits, high, 1),
        lane_shift(LaneOp::ShiftRight, bits, low.clone(), lane - 1),
    );
    let doubled = if round {
        lanewise(
            LaneOp::Add,
            bits,
            doubled,
            and(
                lane_shift(LaneOp::ShiftRight, bits, low, lane - 2),
                replicated(1, bits),
            ),
        )
    } else {
        doubled
    };
    Expr::bin(BinOp::Xor, doubled, both_minimum(bits, a, b))
}

/// Twice the wide product; only the square of the narrow lane's most
/// negative value overflows, to the wide lane's most negative value.
fn doubled(wide: u8, product: Expr) -> Expr {
    let doubled = lanewise(LaneOp::Add, wide, product.clone(), product);
    let overflow = lanewise(
        LaneOp::Equal,
        wide,
        doubled.clone(),
        Expr::constant(replicated(1 << (u64::from(wide) - 1), wide)),
    );
    Expr::bin(BinOp::Xor, doubled, overflow)
}

fn table_lookup(n: u8, length: u8, indices: Expr, destination: Option<Expr>) -> Expr {
    (0..8).fold(Expr::constant(0), |result, byte| {
        let index = and(
            Expr::bin(BinOp::Shr, indices.clone(), Expr::constant(8 * byte)),
            255,
        );
        let outside = destination.as_ref().map_or(Expr::constant(0), |value| {
            and(
                Expr::bin(BinOp::Shr, value.clone(), Expr::constant(8 * byte)),
                255,
            )
        });
        let value = (0..length).rev().fold(outside, |value, part| {
            let byte = and(
                Expr::bin(
                    BinOp::Shr,
                    half(n + part),
                    Expr::bin(BinOp::Mul, and(index.clone(), 7), Expr::constant(8)),
                ),
                255,
            );
            select(
                Cond::Eq,
                Expr::bin(BinOp::Shr, index.clone(), Expr::constant(3)),
                Expr::constant(u64::from(part)),
                byte,
                value,
            )
        });
        Expr::bin(
            BinOp::Or,
            result,
            Expr::bin(BinOp::Shl, value, Expr::constant(8 * byte)),
        )
    })
}

fn widened(value: &Expr, bits: u8, signed: bool) -> [Expr; 2] {
    [false, true]
        .map(|high| Expr::apply(Operation::Widen { bits, signed, high }, vec![value.clone()]))
}

fn long(op: Long, bits: u8, signed: bool, a: Expr, b: Expr, accumulator: Expr) -> Expr {
    let wide = 2 * bits;
    let product = || lanewise(LaneOp::Mul, wide, a.clone(), b.clone());
    match op {
        Long::Add => lanewise(LaneOp::Add, wide, a, b),
        Long::Subtract => lanewise(LaneOp::Sub, wide, a, b),
        Long::Multiply => product(),
        Long::MultiplyAdd => lanewise(LaneOp::Add, wide, accumulator, product()),
        Long::MultiplySubtract => lanewise(LaneOp::Sub, wide, accumulator, product()),
        Long::AbsoluteDifference { accumulate } => {
            let difference = absolute_difference(wide, signed, a, b);
            if accumulate {
                lanewise(LaneOp::Add, wide, accumulator, difference)
            } else {
                difference
            }
        }
        Long::PolynomialMultiply => polynomial_product(wide, a, b),
        Long::DoublingMultiply => doubled(wide, product()),
        Long::DoublingMultiplyAdd => lanewise(
            LaneOp::AddSaturatingSigned,
            wide,
            accumulator,
            doubled(wide, product()),
        ),
        Long::DoublingMultiplySubtract => lanewise(
            LaneOp::SubSaturatingSigned,
            wide,
            accumulator,
            doubled(wide, product()),
        ),
    }
}

/// The wide lanes of the Q register `n` that the narrow `op` holds at the
/// narrow lane's limits, when it saturates: shifted right and rounded,
/// exactly, as a right shift of at least one leaves room for the rounding
/// bit.
fn before_saturation(bits: u8, op: Narrow, n: u8) -> [Expr; 2] {
    let wide = 2 * bits;
    let halves = [half(n), half(n + 1)];
    let Narrow::Saturate {
        lanes: Saturation { signed, .. },
        round,
        amount,
    } = op
    else {
        return halves;
    };
    halves.map(|value| match (amount, round) {
        (0, _) => value,
        (_, true) => rounding_shift(wide, value, u64::from(amount), signed),
        (_, false) => lane_shift(
            if signed {
                LaneOp::ShiftRightSigned
            } else {
                LaneOp::ShiftRight
            },
            wide,
            value,
            u64::from(amount),
        ),
    })
}

fn narrow(op: Narrow, bits: u8, n: u8, m: u8) -> Expr {
    let wide = 2 * bits;
    let halves = |first: u8| [half(first), half(first + 1)];
    let [low, high] = match op {
        Narrow::Truncate => halves(n),
        Narrow::Saturate { lanes, .. } => {
            let [low, high] = before_saturation(bits, op, n);
            if lanes.signed {
                return Expr::apply(
                    Operation::Pack {
                        from: wide,
                        unsigned: lanes.unsigned,
                    },
                    vec![low, high],
                );
            }
            [low, high].map(|value| {
                lanewise(
                    LaneOp::MinUnsigned,
                    wide,
                    value,
                    Expr::constant(replicated(ones(u64::from(bits)), wide)),
                )
            })
        }
        Narrow::ShiftRight { round, amount } => halves(n).map(|value| {
            if round {
                rounding_shift(wide, value, u64::from(amount), false)
            } else {
                lane_shift(LaneOp::ShiftRight, wide, value, u64::from(amount))
            }
        }),
        Narrow::High { subtract, round } => {
            let [n_low, n_high] = halves(n);
            let [m_low, m_high] = halves(m);
            [(n_low, m_low), (n_high, m_high)].map(|(a, b)| {
                let value = lanewise(if subtract { LaneOp::Sub } else { LaneOp::Add }, wide, a, b);
                let value = if round {
                    lanewise(
                        LaneOp::Add,
                        wide,
                        value,
                        Expr::constant(replicated(1 << (bits - 1), wide)),
                    )
                } else {
                    value
                };
                lane_shift(LaneOp::ShiftRight, wide, value, u64::from(bits))
            })
        }
    };
    narrowed((low, high), wide)
}

/// Halves to and from singles: a subnormal single counts as zero, halves
/// are never flushed, and a NaN gives the default NaN.
fn half_convert(to_half: bool, d: u8, m: u8) -> Vec<(u8, Expr)> {
    let lane = |register: u8, index: u64, bits: u64| {
        and(
            Expr::bin(BinOp::Shr, half(register), Expr::constant(index * bits)),
            ones(bits),
        )
    };
    let placed = |value: Expr, at: u64| Expr::bin(BinOp::Shl, value, Expr::constant(at));
    if to_half {
        let value = (0..4).fold(Expr::constant(0), |value, index| {
            let x = lane(m + (index / 2) as u8, index % 2, 32);
            let converted = select(
                Cond::Ne,
                single(
                    Operation::FloatUnordered(Precision::Single),
                    vec![x.clone(), x.clone()],
                ),
                Expr::constant(0),
                Expr::constant(0x7e00),
                single(Operation::FloatToHalf(Precision::Single), vec![flushed(x)]),
            );
            Expr::bin(BinOp::Or, value, placed(converted, 16 * index))
        });
        return vec![(d, value)];
    }
    (0..2)
        .map(|offset| {
            let value = (0..2).fold(Expr::constant(0), |value, index| {
                let x = lane(m, 2 * offset + index, 16);
                let converted = quieted(single(Operation::HalfToFloat(Precision::Single), vec![x]));
                Expr::bin(BinOp::Or, value, placed(converted, 32 * index))
            });
            (d + offset as u8, value)
        })
        .collect()
}

fn permute(op: Permute, bits: u8, d: u8, m: u8, count: u8) -> Vec<(u8, Expr)> {
    let wide = 2 * bits;
    let destination: Vec<Expr> = (0..count).map(|offset| half(d + offset)).collect();
    let source: Vec<Expr> = (0..count).map(|offset| half(m + offset)).collect();
    let odd = |value: &Expr| lane_shift(LaneOp::ShiftRight, wide, value.clone(), u64::from(bits));
    let interleave = |high: bool, a: &Expr, b: &Expr| {
        Expr::apply(
            if high {
                Operation::InterleaveHigh(bits)
            } else {
                Operation::InterleaveLow(bits)
            },
            vec![a.clone(), b.clone()],
        )
    };
    let (new_destination, new_source): (Vec<Expr>, Vec<Expr>) = match op {
        Permute::Swap => (source, destination),
        Permute::Transpose => destination
            .iter()
            .zip(&source)
            .map(|(x, y)| {
                let even = replicated(ones(u64::from(bits)), wide);
                (
                    Expr::bin(
                        BinOp::Or,
                        and(x.clone(), even),
                        lane_shift(LaneOp::ShiftLeft, wide, y.clone(), u64::from(bits)),
                    ),
                    Expr::bin(BinOp::Or, and(y.clone(), !even), odd(x)),
                )
            })
            .unzip(),
        Permute::Zip => {
            let zipped: Vec<Expr> = destination
                .iter()
                .zip(&source)
                .flat_map(|(x, y)| [interleave(false, x, y), interleave(true, x, y)])
                .collect();
            let (first, second) = zipped.split_at(usize::from(count));
            (first.to_vec(), second.to_vec())
        }
        Permute::Unzip => {
            let all: Vec<Expr> = destination.into_iter().chain(source).collect();
            let pick = |parity: fn(&Expr) -> Expr| -> Vec<Expr> {
                all.chunks(2)
                    .map(|pair| narrowed((parity(&pair[0]), parity(&pair[1])), wide))
                    .collect()
            };
            let even = pick(Expr::clone);
            let odd = all
                .chunks(2)
                .map(|pair| narrowed((odd(&pair[0]), odd(&pair[1])), wide))
                .collect();
            (even, odd)
        }
    };
    (0..count)
        .map(|offset| d + offset)
        .zip(new_destination)
        .chain((0..count).map(|offset| m + offset).zip(new_source))
        .collect()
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
        let big = lifter.image.byte_order() == Some(object::Endianness::Big);
        let bytes = self.bytes();
        let at = |offset: u64| address(self.base, offset as i64, pc, thumb);
        let load = |offset: u64, width: u8| Expr::Load {
            addr: Box::new(at(offset)),
            width,
            signed: false,
        };
        if !self.load {
            lifter.out.preserve(Write::Memory);
        }
        let mut writes = Vec::new();
        let mut stores = Vec::new();
        match self.access {
            // With one element per structure a register's lanes are a
            // doubleword in memory, its first lane lowest; in a big-endian
            // image the lanes of the doubleword come in reverse order.
            Access::Multiple if self.structures == 1 => {
                let order = |value| {
                    if big && self.bits < 64 {
                        reverse_lanes(value, self.bits, 64)
                    } else {
                        value
                    }
                };
                for offset in 0..self.registers {
                    let register = self.register(0, offset);
                    if self.load {
                        writes.push((register, order(load(8 * u64::from(offset), 8))));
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
                        let mut value = Expr::constant(0);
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
                                    Expr::bin(BinOp::Shl, load(at, bytes), Expr::constant(shift)),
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
                        let kept = and(half(register), !(ones(u64::from(self.bits)) << shift));
                        let value = Expr::bin(
                            BinOp::Or,
                            kept,
                            Expr::bin(BinOp::Shl, load(at, bytes), Expr::constant(shift)),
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
                    let value = replicate(load(u64::from(structure * bytes), bytes), self.bits);
                    for offset in 0..self.registers {
                        writes.push((self.register(structure, offset), value.clone()));
                    }
                }
            }
        }
        write(lifter, writes);
        for (offset, value, width) in stores {
            lifter.out.stmts.push(Stmt::Store {
                addr: at(offset),
                value,
                width,
                at: None,
            });
        }
        let advance = match self.writeback {
            Writeback::None => return,
            Writeback::Transfer => Expr::constant(self.transferred() as u64),
            Writeback::Register(register) => Lifter::read(register, pc, thumb),
        };
        let base = address(self.base, 0, pc, thumb);
        lifter.assign(self.base, Expr::bin(BinOp::Add, base, advance));
    }
}

impl Instruction {
    /// Nonzero when a lane saturates, from the registers before the
    /// instruction writes any.
    fn saturation(&self) -> Option<Expr> {
        let any = |parts: Vec<Expr>| {
            parts
                .into_iter()
                .reduce(|all, part| Expr::bin(BinOp::Or, all, part))
        };
        match *self {
            Self::Lanes {
                op,
                bits,
                n,
                m,
                count,
                ..
            } => any((0..count)
                .map(|offset| lanes_saturation(op, bits, half(n + offset), source(m, bits, offset)))
                .collect::<Option<_>>()?),
            Self::Unary {
                op: Unary::SaturatingAbsolute | Unary::SaturatingNegate,
                bits,
                m,
                count,
                ..
            } => any((0..count)
                .map(|offset| {
                    lanewise(
                        LaneOp::Equal,
                        bits,
                        half(m + offset),
                        Expr::constant(replicated(1 << (u64::from(bits) - 1), bits)),
                    )
                })
                .collect()),
            Self::Long {
                op,
                bits,
                signed,
                d,
                n,
                m,
                wide: false,
            } => {
                let a = widened(&half(n), bits, signed);
                let b = widened(&source(m, bits, 0), bits, signed);
                any(a
                    .into_iter()
                    .zip(b)
                    .enumerate()
                    .map(|(offset, (a, b))| long_saturation(op, bits, a, b, half(d + offset as u8)))
                    .collect::<Option<_>>()?)
            }
            Self::Shift {
                op: Shift::SaturatingLeft(lanes),
                bits,
                amount,
                m,
                count,
                ..
            } => any((0..count)
                .map(|offset| left_within(bits, amount, half(m + offset), lanes).map(complement))
                .collect::<Option<_>>()?),
            Self::Narrow {
                op: op @ Narrow::Saturate { lanes, .. },
                bits,
                n,
                m,
                ..
            } => {
                let result = widened(&narrow(op, bits, n, m), bits, !lanes.unsigned);
                let exact = before_saturation(bits, op, n);
                any(result
                    .into_iter()
                    .zip(exact)
                    .map(|(result, exact)| Expr::bin(BinOp::Xor, result, exact))
                    .collect())
            }
            _ => None,
        }
    }

    pub(super) fn execute(self, lifter: &mut Lifter<'_>, pc: u64, thumb: bool) {
        if let Some(saturation) = self.saturation() {
            let value = Expr::bin(
                BinOp::Or,
                Expr::reg(QC, 64),
                select(
                    Cond::Ne,
                    saturation,
                    Expr::constant(0),
                    Expr::constant(1),
                    Expr::constant(0),
                ),
            );
            lifter.out.preserve(Write::Register(QC, Some(&value)));
            lifter.out.stmts.push(Stmt::Assign {
                dest: RegRef {
                    index: QC,
                    width: 64,
                },
                value,
                at: None,
            });
        }
        let writes = match self {
            Self::Lanes {
                op,
                bits,
                d,
                n,
                m,
                count,
            } => (0..count)
                .map(|offset| {
                    (
                        d + offset,
                        lanes(
                            op,
                            bits,
                            half(n + offset),
                            source(m, bits, offset),
                            half(d + offset),
                        ),
                    )
                })
                .collect(),
            Self::Pairwise { op, bits, d, n, m } => {
                let wide = 2 * bits;
                let (a, b) = (half(n), half(m));
                let odd = |value| lane_shift(LaneOp::ShiftRight, wide, value, u64::from(bits));
                let even = narrowed((a.clone(), b.clone()), wide);
                let odd = narrowed((odd(a), odd(b)), wide);
                vec![(d, lanes(op, bits, even, odd, half(d)))]
            }
            Self::Unary {
                op,
                bits,
                d,
                m,
                count,
            } => (0..count)
                .map(|offset| {
                    (
                        d + offset,
                        unary(op, bits, half(m + offset), half(d + offset)),
                    )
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
                    (
                        d + offset,
                        shifted(op, bits, amount, half(m + offset), half(d + offset)),
                    )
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
                    [half(n), half(n + 1)]
                } else {
                    widened(&half(n), bits, signed)
                };
                let b = widened(&source(m, bits, 0), bits, signed);
                a.into_iter()
                    .zip(b)
                    .enumerate()
                    .map(|(offset, (a, b))| {
                        let offset = offset as u8;
                        (d + offset, long(op, bits, signed, a, b, half(d + offset)))
                    })
                    .collect()
            }
            Self::ShiftLong {
                bits,
                signed,
                amount,
                d,
                m,
            } => widened(&half(m), bits, signed)
                .into_iter()
                .enumerate()
                .map(|(offset, value)| {
                    let value = if amount == 0 {
                        value
                    } else {
                        lane_shift(LaneOp::ShiftLeft, 2 * bits, value, u64::from(amount))
                    };
                    (d + offset as u8, value)
                })
                .collect(),
            Self::Narrow { op, bits, d, n, m } => vec![(d, narrow(op, bits, n, m))],
            // The standard status value takes the half-precision format
            // from the status register.
            Self::HalfConvert { to_half, d, m } => match lifter.float_control {
                super::FloatControl::Unwritten => half_convert(to_half, d, m),
                super::FloatControl::Written(value) if value & 1 << 26 == 0 => {
                    half_convert(to_half, d, m)
                }
                _ => {
                    lifter.out.stmts.push(Stmt::unsupported(format!(
                        "ARM {self} after a write of the floating-point status register's half-precision format"
                    )));
                    return;
                }
            },
            Self::Immediate {
                kind,
                value,
                d,
                count,
            } => (0..count)
                .map(|offset| {
                    let current = half(d + offset);
                    let value = match kind {
                        Immediate::Move | Immediate::Not => Expr::constant(value),
                        Immediate::Or => Expr::bin(BinOp::Or, current, Expr::constant(value)),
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
            } => vec![(d, table_lookup(n, length, half(m), extend.then(|| half(d))))],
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
                .map(|offset| (d + offset, replicate(Expr::reg(u16::from(core), 32), bits)))
                .collect(),
            Self::ToLane { bits, lane, core } => {
                let shift = u64::from(lane.index) * u64::from(bits);
                let mask = ones(u64::from(bits));
                vec![(
                    lane.register,
                    Expr::bin(
                        BinOp::Or,
                        and(half(lane.register), !(mask << shift)),
                        Expr::bin(
                            BinOp::Shl,
                            and(Expr::reg(u16::from(core), 32), mask),
                            Expr::constant(shift),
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
fn op_name(op: Op) -> (&'static str, Option<char>) {
    match op {
        Op::Lane(op) => match op {
            LaneOp::Add => ("vadd", Some('i')),
            LaneOp::Sub => ("vsub", Some('i')),
            LaneOp::Mul => ("vmul", Some('i')),
            LaneOp::Equal => ("vceq", Some('i')),
            LaneOp::GreaterSigned => ("vcgt", Some('s')),
            LaneOp::GreaterUnsigned => ("vcgt", Some('u')),
            LaneOp::GreaterEqualSigned => ("vcge", Some('s')),
            LaneOp::GreaterEqualUnsigned => ("vcge", Some('u')),
            LaneOp::MaxSigned => ("vmax", Some('s')),
            LaneOp::MaxUnsigned => ("vmax", Some('u')),
            LaneOp::MinSigned => ("vmin", Some('s')),
            LaneOp::MinUnsigned => ("vmin", Some('u')),
            LaneOp::AddSaturatingSigned => ("vqadd", Some('s')),
            LaneOp::AddSaturatingUnsigned => ("vqadd", Some('u')),
            LaneOp::SubSaturatingSigned => ("vqsub", Some('s')),
            LaneOp::SubSaturatingUnsigned => ("vqsub", Some('u')),
            _ => ("v?", None),
        },
        Op::MultiplyAdd => ("vmla", Some('i')),
        Op::MultiplySubtract => ("vmls", Some('i')),
        Op::And => ("vand", None),
        Op::AndNot => ("vbic", None),
        Op::Or => ("vorr", None),
        Op::OrNot => ("vorn", None),
        Op::Xor => ("veor", None),
        Op::Select => ("vbsl", None),
        Op::Insert { where_set: true } => ("vbit", None),
        Op::Insert { where_set: false } => ("vbif", None),
        Op::Test => ("vtst", Some('i')),
        Op::AbsoluteDifference { signed, accumulate } => (
            if accumulate { "vaba" } else { "vabd" },
            Some(signedness(signed)),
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
            Some(signedness(signed)),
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
            Some(signedness(signed)),
        ),
        Op::PolynomialMultiply => ("vmul", Some('p')),
        Op::DoublingMultiplyHigh { round } => {
            (if round { "vqrdmulh" } else { "vqdmulh" }, Some('s'))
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
            Some('f'),
        ),
    }
}

fn typed(f: &mut fmt::Formatter<'_>, name: &str, kind: Option<char>, bits: u8) -> fmt::Result {
    match kind {
        Some(kind) => write!(f, "{name}.{kind}{bits} "),
        None => write!(f, "{name} "),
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
                    Unary::Reverse { region } => (format!("vrev{region}"), Some('i'), *bits),
                    Unary::PairwiseAdd { signed, accumulate } => (
                        if *accumulate { "vpadal" } else { "vpaddl" }.into(),
                        Some(signedness(*signed)),
                        *bits,
                    ),
                    Unary::CountLeadingSigns => ("vcls".into(), Some('s'), *bits),
                    Unary::CountLeadingZeros => ("vclz".into(), Some('i'), *bits),
                    Unary::PopCount => ("vcnt".into(), None, *bits),
                    Unary::Not => ("vmvn".into(), None, *bits),
                    Unary::SaturatingAbsolute => ("vqabs".into(), Some('s'), *bits),
                    Unary::SaturatingNegate => ("vqneg".into(), Some('s'), *bits),
                    Unary::Compare(compare) => (compare_name(*compare).into(), Some('s'), *bits),
                    Unary::Absolute => ("vabs".into(), Some('s'), *bits),
                    Unary::Negate => ("vneg".into(), Some('s'), *bits),
                    Unary::FloatCompare(compare) => (compare_name(*compare).into(), Some('f'), 32),
                    Unary::FloatAbsolute => ("vabs".into(), Some('f'), 32),
                    Unary::FloatNegate => ("vneg".into(), Some('f'), 32),
                    Unary::ToFloat { signed, .. } => {
                        (format!("vcvt.f32.{}32", signedness(*signed)), None, 32)
                    }
                    Unary::ToInteger { signed, .. } => {
                        (format!("vcvt.{}32.f32", signedness(*signed)), None, 32)
                    }
                    Unary::Estimate { square_root, float } => (
                        if *square_root { "vrsqrte" } else { "vrecpe" }.into(),
                        Some(if *float { 'f' } else { 'u' }),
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
                    Shift::Left => ("vshl", 'i'),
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
                        signedness(*signed),
                    ),
                    Shift::InsertLeft => ("vsli", 'i'),
                    Shift::InsertRight => ("vsri", 'i'),
                    Shift::SaturatingLeft(Saturation { signed, unsigned }) => (
                        if *signed && *unsigned {
                            "vqshlu"
                        } else {
                            "vqshl"
                        },
                        signedness(*signed),
                    ),
                };
                typed(f, name, Some(kind), *bits)?;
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
                    Some(if matches!(op, Long::PolynomialMultiply) {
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
                    typed(f, "vmovl", Some(signedness(*signed)), *bits)?;
                    write!(f, "{}, d{m}", vector(*d, 2))
                } else {
                    typed(f, "vshll", Some(signedness(*signed)), *bits)?;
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
                typed(f, name, Some(kind), 2 * bits)?;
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
                write!(
                    f,
                    "{name}.i{} {}, #0x{shown:x}",
                    u64::BITS,
                    vector(*d, *count)
                )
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
                typed(f, name, Some('i'), *bits)?;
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
            } => write!(f, "vdup.{bits} {}, r{core}", vector(*d, *count)),
            Self::ToLane { bits, lane, core } => write!(f, "vmov.{bits} {lane}, r{core}"),
            Self::FromLane {
                bits,
                signed,
                lane,
                core,
            } => {
                if *bits == 32 {
                    write!(f, "vmov.32 r{core}, {lane}")
                } else {
                    write!(f, "vmov.{}{bits} r{core}, {lane}", signedness(*signed))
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
                    "v{}{}.{} {{{}}}, [r{}]",
                    if structures.load { "ld" } else { "st" },
                    structures.structures,
                    structures.bits,
                    registers.join(", "),
                    structures.base
                )?;
                match structures.writeback {
                    Writeback::None => Ok(()),
                    Writeback::Transfer => write!(f, "!"),
                    Writeback::Register(register) => write!(f, ", r{register}"),
                }
            }
        }
    }
}

#[cfg(test)]
mod smt_tests;
