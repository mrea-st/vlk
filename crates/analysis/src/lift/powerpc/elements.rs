//! The vector instructions on elements that the decoder names by one table: comparisons,
//! orders of elements, sums and products of other widths, and conversions.

use super::super::lanes::{
    Halving, absolute_difference, complement, doubled_high, halved, held_narrow, interleaved,
    lane_shift, lanewise, narrowed, negated, neighbours_added, replicate, replicated,
    reverse_lanes, rotated, selected, shifted_right, widened, window,
};
use super::super::reverse_bytes;
use super::decode::{FloatArith, FloatTest, Instruction, LaneOp, ScalarOperands};
use super::vector::{first, on_floats, second, shifted_whole};
use super::{Lifter, low, precision, sign_extend};
use vlk_arch::arch::powerpc::doublewords;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{
    AesRound, BinOp, Cond, Expr, Limit, MachineInstruction, Operation, RegRef, Rounding, Stmt,
    Unrepresentable,
};
use vlk_types::types::Precision;

/// What an instruction makes of the elements of its sources, A and B, and of C, the third
/// one or the target as it was. Elements are numbered from the most significant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Elements {
    Lanes(LaneOp, u8),
    /// All ones where the test holds. The record form also sets cr6 to whether it held for all
    /// elements and for none.
    Compare(Test, u8),
    /// The bits of B where C has ones and those of A where it has zeros.
    Select,
    /// The elements of the first or, with `low`, the second halves of A and B in turn.
    Merge {
        bits: u8,
        low: bool,
    },
    /// The even or, with `odd`, the odd words of A and B in turn.
    MergeEveryOther {
        odd: bool,
    },
    /// The signed elements of the first or second half of B at twice their width.
    Unpack {
        bits: u8,
        low: bool,
    },
    /// The elements of A and B at half their width, held at its limits.
    PackSaturating {
        from: u8,
        signed: bool,
        unsigned: bool,
    },
    /// The whole products of the even or odd elements.
    MultiplyLong {
        bits: u8,
        signed: bool,
        odd: bool,
    },
    /// The sum or difference of the registers as integers of 128 bits.
    Quadword {
        subtract: bool,
    },
    /// The carry of each word's sum, or with `subtract` whether its difference borrows none.
    Carry {
        subtract: bool,
    },
    Average {
        bits: u8,
        signed: bool,
    },
    AbsoluteDifference(u8),
    Count {
        of: Counted,
        bits: u8,
    },
    /// How many bytes of B before the first or, with `trailing`, after the last odd one.
    CountEvenBytes {
        trailing: bool,
    },
    Negate(u8),
    /// The low `from` bits of each element of `to` with their sign.
    SignExtend {
        from: u8,
        to: u8,
    },
    /// The elements of `bits` of A within each word added to the word of B, and held.
    SumWithin {
        bits: u8,
        signed: bool,
    },
    /// The words of each doubleword of A, or with `whole` all four, and the last word of B
    /// added to its last word, and held.
    SumWords {
        whole: bool,
    },
    /// The products of the elements of A and B within each word added to the word of C.
    MultiplySum {
        bits: u8,
        signed: (bool, bool),
        held: bool,
    },
    /// The low half of each product plus the halfword of C.
    MultiplyAdd,
    /// The high 17 bits of each product plus the halfword of C, held.
    MultiplyHighAdd {
        rounded: bool,
    },
    /// The bytes of A and then C, or with `reversed` counted from the last, that B chooses.
    PermuteTarget {
        reversed: bool,
    },
    /// The bytes of A and B counted from the last that C chooses.
    PermuteReversed,
    /// The bytes of A that the high halves of the bytes of C choose, and those of B that the
    /// low ones do, without a carry added.
    PermuteXor,
    /// The bits of A that the bytes of B number, in the last halfword of the first half.
    PermuteBits,
    /// A round of AES on A, big-endian, with the key B.
    Cipher {
        inverse: bool,
        last: bool,
    },
    SubstituteBytes,
    /// The sum without carries of the two products without carries in each doubled element.
    PolynomialSum(u8),
    /// The sigma functions of SHA-2, which bits of the instruction choose for each element.
    Sigma(u8),
    /// The element the instruction names, zero-extended in the first half.
    Extract(u8),
    /// The element of the first half of B at the place in C the instruction names.
    Insert(u8),
    ReverseBytes(u8),
    SplatByte,
    Float {
        op: FloatElement,
        single: bool,
    },
    /// The first double as an integer in the mode in force.
    RoundFirst,
    /// On singles, as the comparison is.
    Arithmetic(FloatArith),
    CompareFloats(FloatTest),
    /// The larger or smaller float of A and B. With `ordered` it is A where the comparison
    /// with B holds and else B, and only of the first halves.
    Extreme {
        larger: bool,
        of: Scope,
        single: bool,
    },
    /// All ones in the first half where the comparison of the first halves holds.
    ScalarCompare(FloatTest),
    CopySign {
        single: bool,
    },
    /// The first is the format or the width of integers converted from.
    ToInteger {
        single: bool,
        bits: u8,
        unsigned: bool,
    },
    FromInteger {
        bits: u8,
        unsigned: bool,
    },
    Convert {
        to_single: bool,
    },
    /// Sixteen bytes counting from the low bits of an address, or with `right` from sixteen
    /// less those.
    ShiftControl {
        right: bool,
    },
    /// The element that would lie at an address, loaded from there or stored there. What the
    /// load leaves in the others is not defined.
    LoadElement(u8),
    StoreElement(u8),
    /// As many bytes as the top byte of a register says, up to all.
    LoadCounted,
    StoreCounted,
    /// The bytes of memory, or halfwords, words or the whole, with the first as the first
    /// element whatever the byte order.
    LoadElements(u8),
    StoreElements(u8),
    LoadSplat,
    LoadZero(u8),
    StoreLow(u8),
    /// The second half in a general register, and two of those in the halves, or the low
    /// word of one in each word.
    MoveFromSecond,
    MoveDoubles,
    MoveSplat,
    /// The element at the byte a register numbers from the first or, with `right`, the last.
    ExtractIndexed {
        bits: u8,
        right: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Test {
    Equal,
    Different,
    /// Different, or either of them zero.
    DifferentOrZero,
    Greater {
        signed: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Counted {
    LeadingZeros,
    TrailingZeros,
    Ones,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatElement {
    SquareRoot,
    Absolute,
    NegativeAbsolute,
    Negate,
    /// To an integer, as the mode in force says where none is named.
    Round(Option<Rounding>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scope {
    Elements,
    First,
    /// `xsmaxcdp` and `xsmincdp`.
    Ordered,
}

/// How an instruction is written: its opcode in the field of its form, and its name.
type Entry = (u16, Elements, &'static str);

use Elements as E;
use FloatElement as F;

const fn greater(bits: u8, signed: bool) -> Elements {
    E::Compare(Test::Greater { signed }, bits)
}

const fn long(bits: u8, signed: bool, odd: bool) -> Elements {
    E::MultiplyLong { bits, signed, odd }
}

const fn packed(from: u8, signed: bool, unsigned: bool) -> Elements {
    E::PackSaturating {
        from,
        signed,
        unsigned,
    }
}

const fn sum(bits: u8, signed: (bool, bool), held: bool) -> Elements {
    E::MultiplySum { bits, signed, held }
}

const fn float(op: FloatElement, single: bool) -> Elements {
    E::Float { op, single }
}

const fn count(of: Counted, bits: u8) -> Elements {
    E::Count { of, bits }
}

/// Primary opcode 4 with three operands, by the lowest eleven bits.
#[rustfmt::skip]
const THREE: &[Entry] = &[
    (512, E::Lanes(LaneOp::AddSaturatingUnsigned, 8), "vaddubs"),
    (576, E::Lanes(LaneOp::AddSaturatingUnsigned, 16), "vadduhs"),
    (640, E::Lanes(LaneOp::AddSaturatingUnsigned, 32), "vadduws"),
    (768, E::Lanes(LaneOp::AddSaturatingSigned, 8), "vaddsbs"),
    (832, E::Lanes(LaneOp::AddSaturatingSigned, 16), "vaddshs"),
    (896, E::Lanes(LaneOp::AddSaturatingSigned, 32), "vaddsws"),
    (1536, E::Lanes(LaneOp::SubSaturatingUnsigned, 8), "vsububs"),
    (1600, E::Lanes(LaneOp::SubSaturatingUnsigned, 16), "vsubuhs"),
    (1664, E::Lanes(LaneOp::SubSaturatingUnsigned, 32), "vsubuws"),
    (1792, E::Lanes(LaneOp::SubSaturatingSigned, 8), "vsubsbs"),
    (1856, E::Lanes(LaneOp::SubSaturatingSigned, 16), "vsubshs"),
    (1920, E::Lanes(LaneOp::SubSaturatingSigned, 32), "vsubsws"),
    (256, E::Quadword { subtract: false }, "vadduqm"),
    (1280, E::Quadword { subtract: true }, "vsubuqm"),
    (384, E::Carry { subtract: false }, "vaddcuw"),
    (1408, E::Carry { subtract: true }, "vsubcuw"),
    (1026, E::Average { bits: 8, signed: false }, "vavgub"),
    (1090, E::Average { bits: 16, signed: false }, "vavguh"),
    (1154, E::Average { bits: 32, signed: false }, "vavguw"),
    (1282, E::Average { bits: 8, signed: true }, "vavgsb"),
    (1346, E::Average { bits: 16, signed: true }, "vavgsh"),
    (1410, E::Average { bits: 32, signed: true }, "vavgsw"),
    (1027, E::AbsoluteDifference(8), "vabsdub"),
    (1091, E::AbsoluteDifference(16), "vabsduh"),
    (1155, E::AbsoluteDifference(32), "vabsduw"),
    (12, E::Merge { bits: 8, low: false }, "vmrghb"),
    (76, E::Merge { bits: 16, low: false }, "vmrghh"),
    (140, E::Merge { bits: 32, low: false }, "vmrghw"),
    (268, E::Merge { bits: 8, low: true }, "vmrglb"),
    (332, E::Merge { bits: 16, low: true }, "vmrglh"),
    (396, E::Merge { bits: 32, low: true }, "vmrglw"),
    (1932, E::MergeEveryOther { odd: false }, "vmrgew"),
    (1676, E::MergeEveryOther { odd: true }, "vmrgow"),
    (142, packed(16, false, true), "vpkuhus"),
    (206, packed(32, false, true), "vpkuwus"),
    (1230, packed(64, false, true), "vpkudus"),
    (270, packed(16, true, true), "vpkshus"),
    (334, packed(32, true, true), "vpkswus"),
    (1358, packed(64, true, true), "vpksdus"),
    (398, packed(16, true, false), "vpkshss"),
    (462, packed(32, true, false), "vpkswss"),
    (1486, packed(64, true, false), "vpksdss"),
    (8, long(8, false, true), "vmuloub"),
    (72, long(16, false, true), "vmulouh"),
    (136, long(32, false, true), "vmulouw"),
    (264, long(8, true, true), "vmulosb"),
    (328, long(16, true, true), "vmulosh"),
    (392, long(32, true, true), "vmulosw"),
    (520, long(8, false, false), "vmuleub"),
    (584, long(16, false, false), "vmuleuh"),
    (648, long(32, false, false), "vmuleuw"),
    (776, long(8, true, false), "vmulesb"),
    (840, long(16, true, false), "vmulesh"),
    (904, long(32, true, false), "vmulesw"),
    (1544, E::SumWithin { bits: 8, signed: false }, "vsum4ubs"),
    (1800, E::SumWithin { bits: 8, signed: true }, "vsum4sbs"),
    (1608, E::SumWithin { bits: 16, signed: true }, "vsum4shs"),
    (1672, E::SumWords { whole: false }, "vsum2sws"),
    (1928, E::SumWords { whole: true }, "vsumsws"),
    (1356, E::PermuteBits, "vbpermq"),
    (1288, E::Cipher { inverse: false, last: false }, "vcipher"),
    (1289, E::Cipher { inverse: false, last: true }, "vcipherlast"),
    (1352, E::Cipher { inverse: true, last: false }, "vncipher"),
    (1353, E::Cipher { inverse: true, last: true }, "vncipherlast"),
    (1032, E::PolynomialSum(8), "vpmsumb"),
    (1096, E::PolynomialSum(16), "vpmsumh"),
    (1160, E::PolynomialSum(32), "vpmsumw"),
    (1224, E::PolynomialSum(64), "vpmsumd"),
];

/// The comparisons of primary opcode 4, by the lowest ten bits below that of the record form.
#[rustfmt::skip]
const COMPARISONS: &[Entry] = &[
    (6, E::Compare(Test::Equal, 8), "vcmpequb"),
    (70, E::Compare(Test::Equal, 16), "vcmpequh"),
    (134, E::Compare(Test::Equal, 32), "vcmpequw"),
    (199, E::Compare(Test::Equal, 64), "vcmpequd"),
    (518, greater(8, false), "vcmpgtub"),
    (582, greater(16, false), "vcmpgtuh"),
    (646, greater(32, false), "vcmpgtuw"),
    (711, greater(64, false), "vcmpgtud"),
    (774, greater(8, true), "vcmpgtsb"),
    (838, greater(16, true), "vcmpgtsh"),
    (902, greater(32, true), "vcmpgtsw"),
    (967, greater(64, true), "vcmpgtsd"),
    (7, E::Compare(Test::Different, 8), "vcmpneb"),
    (71, E::Compare(Test::Different, 16), "vcmpneh"),
    (135, E::Compare(Test::Different, 32), "vcmpnew"),
    (263, E::Compare(Test::DifferentOrZero, 8), "vcmpnezb"),
    (327, E::Compare(Test::DifferentOrZero, 16), "vcmpnezh"),
    (391, E::Compare(Test::DifferentOrZero, 32), "vcmpnezw"),
];

/// Primary opcode 4 with B alone, by the lowest eleven bits.
#[rustfmt::skip]
const ONE: &[Entry] = &[
    (526, E::Unpack { bits: 8, low: false }, "vupkhsb"),
    (590, E::Unpack { bits: 16, low: false }, "vupkhsh"),
    (1614, E::Unpack { bits: 32, low: false }, "vupkhsw"),
    (654, E::Unpack { bits: 8, low: true }, "vupklsb"),
    (718, E::Unpack { bits: 16, low: true }, "vupklsh"),
    (1742, E::Unpack { bits: 32, low: true }, "vupklsw"),
    (1794, count(Counted::LeadingZeros, 8), "vclzb"),
    (1858, count(Counted::LeadingZeros, 16), "vclzh"),
    (1922, count(Counted::LeadingZeros, 32), "vclzw"),
    (1986, count(Counted::LeadingZeros, 64), "vclzd"),
    (1795, count(Counted::Ones, 8), "vpopcntb"),
    (1859, count(Counted::Ones, 16), "vpopcnth"),
    (1923, count(Counted::Ones, 32), "vpopcntw"),
    (1987, count(Counted::Ones, 64), "vpopcntd"),
];

/// Primary opcode 4 with 1538 in the lowest eleven bits, by the field of A.
#[rustfmt::skip]
const ONE_BY_A: &[Entry] = &[
    (0, E::CountEvenBytes { trailing: false }, "vclzlsbb"),
    (1, E::CountEvenBytes { trailing: true }, "vctzlsbb"),
    (6, E::Negate(32), "vnegw"),
    (7, E::Negate(64), "vnegd"),
    (16, E::SignExtend { from: 8, to: 32 }, "vextsb2w"),
    (17, E::SignExtend { from: 16, to: 32 }, "vextsh2w"),
    (24, E::SignExtend { from: 8, to: 64 }, "vextsb2d"),
    (25, E::SignExtend { from: 16, to: 64 }, "vextsh2d"),
    (26, E::SignExtend { from: 32, to: 64 }, "vextsw2d"),
    (28, count(Counted::TrailingZeros, 8), "vctzb"),
    (29, count(Counted::TrailingZeros, 16), "vctzh"),
    (30, count(Counted::TrailingZeros, 32), "vctzw"),
    (31, count(Counted::TrailingZeros, 64), "vctzd"),
];

/// Primary opcode 4 with four operands, by the lowest six bits.
#[rustfmt::skip]
const FOUR: &[Entry] = &[
    (32, E::MultiplyHighAdd { rounded: false }, "vmhaddshs"),
    (33, E::MultiplyHighAdd { rounded: true }, "vmhraddshs"),
    (34, E::MultiplyAdd, "vmladduhm"),
    (36, sum(8, (false, false), false), "vmsumubm"),
    (37, sum(8, (true, false), false), "vmsummbm"),
    (38, sum(16, (false, false), false), "vmsumuhm"),
    (39, sum(16, (false, false), true), "vmsumuhs"),
    (40, sum(16, (true, true), false), "vmsumshm"),
    (41, sum(16, (true, true), true), "vmsumshs"),
    (42, E::Select, "vsel"),
    (45, E::PermuteXor, "vpermxor"),
    (59, E::PermuteReversed, "vpermr"),
];

/// Primary opcode 4 with B and a number in the field of A, by the lowest eleven bits.
#[rustfmt::skip]
const NUMBERED: &[Entry] = &[
    (525, E::Extract(8), "vextractub"),
    (589, E::Extract(16), "vextractuh"),
    (653, E::Extract(32), "vextractuw"),
    (717, E::Extract(64), "vextractd"),
    (781, E::Insert(8), "vinsertb"),
    (845, E::Insert(16), "vinserth"),
    (909, E::Insert(32), "vinsertw"),
    (973, E::Insert(64), "vinsertd"),
];

/// Primary opcode 4 with general registers as the target and A, by the lowest eleven bits.
#[rustfmt::skip]
const INDEXED: &[Entry] = &[
    (1549, E::ExtractIndexed { bits: 8, right: false }, "vextublx"),
    (1613, E::ExtractIndexed { bits: 16, right: false }, "vextuhlx"),
    (1677, E::ExtractIndexed { bits: 32, right: false }, "vextuwlx"),
    (1805, E::ExtractIndexed { bits: 8, right: true }, "vextubrx"),
    (1869, E::ExtractIndexed { bits: 16, right: true }, "vextuhrx"),
    (1933, E::ExtractIndexed { bits: 32, right: true }, "vextuwrx"),
];

const fn extreme(larger: bool, of: Scope, single: bool) -> Elements {
    E::Extreme { larger, of, single }
}

/// Primary opcode 60 with three operands, by the eight bits above the three lowest.
#[rustfmt::skip]
const SCALAR_THREE: &[Entry] = &[
    (64, E::Arithmetic(FloatArith::Add), "xvaddsp"),
    (72, E::Arithmetic(FloatArith::Subtract), "xvsubsp"),
    (80, E::Arithmetic(FloatArith::Multiply), "xvmulsp"),
    (88, E::Arithmetic(FloatArith::Divide), "xvdivsp"),
    (65, E::Arithmetic(FloatArith::MultiplyAdd), "xvmaddasp"),
    (73, E::Arithmetic(FloatArith::MultiplyAdd), "xvmaddmsp"),
    (81, E::Arithmetic(FloatArith::MultiplySubtract), "xvmsubasp"),
    (89, E::Arithmetic(FloatArith::MultiplySubtract), "xvmsubmsp"),
    (193, E::Arithmetic(FloatArith::NegativeMultiplyAdd), "xvnmaddasp"),
    (201, E::Arithmetic(FloatArith::NegativeMultiplyAdd), "xvnmaddmsp"),
    (209, E::Arithmetic(FloatArith::NegativeMultiplySubtract), "xvnmsubasp"),
    (217, E::Arithmetic(FloatArith::NegativeMultiplySubtract), "xvnmsubmsp"),
    (67, E::CompareFloats(FloatTest::Equal), "xvcmpeqsp"),
    (75, E::CompareFloats(FloatTest::Greater), "xvcmpgtsp"),
    (83, E::CompareFloats(FloatTest::GreaterEqual), "xvcmpgesp"),
    (195, E::CompareFloats(FloatTest::Equal), "xvcmpeqsp"),
    (203, E::CompareFloats(FloatTest::Greater), "xvcmpgtsp"),
    (211, E::CompareFloats(FloatTest::GreaterEqual), "xvcmpgesp"),
    (3, E::ScalarCompare(FloatTest::Equal), "xscmpeqdp"),
    (11, E::ScalarCompare(FloatTest::Greater), "xscmpgtdp"),
    (19, E::ScalarCompare(FloatTest::GreaterEqual), "xscmpgedp"),
    (26, E::PermuteTarget { reversed: false }, "xxperm"),
    (58, E::PermuteTarget { reversed: true }, "xxpermr"),
    (128, extreme(true, Scope::Ordered, false), "xsmaxcdp"),
    (136, extreme(false, Scope::Ordered, false), "xsmincdp"),
    (160, extreme(true, Scope::First, false), "xsmaxdp"),
    (168, extreme(false, Scope::First, false), "xsmindp"),
    (192, extreme(true, Scope::Elements, true), "xvmaxsp"),
    (200, extreme(false, Scope::Elements, true), "xvminsp"),
    (224, extreme(true, Scope::Elements, false), "xvmaxdp"),
    (232, extreme(false, Scope::Elements, false), "xvmindp"),
    (208, E::CopySign { single: true }, "xvcpsgnsp"),
    (240, E::CopySign { single: false }, "xvcpsgndp"),
];

const NEAREST: Option<Rounding> = Some(Rounding::NearestAway);
const ZERO: Option<Rounding> = Some(Rounding::TowardZero);
const UP: Option<Rounding> = Some(Rounding::Up);
const DOWN: Option<Rounding> = Some(Rounding::Down);

const fn to(single: bool, bits: u8, unsigned: bool) -> Elements {
    E::ToInteger {
        single,
        bits,
        unsigned,
    }
}

const fn from(bits: u8, unsigned: bool) -> Elements {
    E::FromInteger { bits, unsigned }
}

/// Primary opcode 60 with B alone, by the nine bits above the two lowest.
#[rustfmt::skip]
const SCALAR_ONE: &[Entry] = &[
    (107, E::RoundFirst, "xsrdpic"),
    (139, float(F::SquareRoot, true), "xvsqrtsp"),
    (203, float(F::SquareRoot, false), "xvsqrtdp"),
    (409, float(F::Absolute, true), "xvabssp"),
    (473, float(F::Absolute, false), "xvabsdp"),
    (425, float(F::NegativeAbsolute, true), "xvnabssp"),
    (489, float(F::NegativeAbsolute, false), "xvnabsdp"),
    (441, float(F::Negate, true), "xvnegsp"),
    (505, float(F::Negate, false), "xvnegdp"),
    (137, float(F::Round(NEAREST), true), "xvrspi"),
    (201, float(F::Round(NEAREST), false), "xvrdpi"),
    (153, float(F::Round(ZERO), true), "xvrspiz"),
    (217, float(F::Round(ZERO), false), "xvrdpiz"),
    (169, float(F::Round(UP), true), "xvrspip"),
    (233, float(F::Round(UP), false), "xvrdpip"),
    (185, float(F::Round(DOWN), true), "xvrspim"),
    (249, float(F::Round(DOWN), false), "xvrdpim"),
    (171, float(F::Round(None), true), "xvrspic"),
    (235, float(F::Round(None), false), "xvrdpic"),
    (136, to(true, 32, true), "xvcvspuxws"),
    (152, to(true, 32, false), "xvcvspsxws"),
    (200, to(false, 32, true), "xvcvdpuxws"),
    (216, to(false, 32, false), "xvcvdpsxws"),
    (392, to(true, 64, true), "xvcvspuxds"),
    (408, to(true, 64, false), "xvcvspsxds"),
    (456, to(false, 64, true), "xvcvdpuxds"),
    (472, to(false, 64, false), "xvcvdpsxds"),
    (168, from(32, true), "xvcvuxwsp"),
    (184, from(32, false), "xvcvsxwsp"),
    (424, from(64, true), "xvcvuxdsp"),
    (440, from(64, false), "xvcvsxdsp"),
    (393, E::Convert { to_single: true }, "xvcvdpsp"),
    (457, E::Convert { to_single: false }, "xvcvspdp"),
];

/// Primary opcode 60 with 475 in those bits, by the field of A.
#[rustfmt::skip]
const REVERSED: &[Entry] = &[
    (7, E::ReverseBytes(16), "xxbrh"),
    (15, E::ReverseBytes(32), "xxbrw"),
    (23, E::ReverseBytes(64), "xxbrd"),
    (31, E::ReverseBytes(128), "xxbrq"),
];

/// Primary opcode 31, by the ten bits above the lowest.
#[rustfmt::skip]
const EXTENDED: &[Entry] = &[
    (6, E::ShiftControl { right: false }, "lvsl"),
    (38, E::ShiftControl { right: true }, "lvsr"),
    (7, E::LoadElement(8), "lvebx"),
    (39, E::LoadElement(16), "lvehx"),
    (71, E::LoadElement(32), "lvewx"),
    (135, E::StoreElement(8), "stvebx"),
    (167, E::StoreElement(16), "stvehx"),
    (199, E::StoreElement(32), "stvewx"),
    (269, E::LoadCounted, "lxvl"),
    (397, E::StoreCounted, "stxvl"),
    (268, E::LoadElements(128), "lxvx"),
    (396, E::StoreElements(128), "stxvx"),
    (812, E::LoadElements(16), "lxvh8x"),
    (940, E::StoreElements(16), "stxvh8x"),
    (876, E::LoadElements(8), "lxvb16x"),
    (1004, E::StoreElements(8), "stxvb16x"),
    (364, E::LoadSplat, "lxvwsx"),
    (781, E::LoadZero(8), "lxsibzx"),
    (813, E::LoadZero(16), "lxsihzx"),
    (909, E::StoreLow(8), "stxsibx"),
    (941, E::StoreLow(16), "stxsihx"),
    (307, E::MoveFromSecond, "mfvsrld"),
    (435, E::MoveDoubles, "mtvsrdd"),
    (403, E::MoveSplat, "mtvsrws"),
];

fn found(table: &[Entry], opcode: u32) -> Option<&Entry> {
    table.iter().find(|entry| u32::from(entry.0) == opcode)
}

/// The entry of an instruction of the primary opcodes 4, 31 and 60.
fn entry(word: u32) -> Option<&'static Entry> {
    const SELECT: Entry = (0, E::Select, "xxsel");
    const SPLAT: Entry = (0, E::SplatByte, "xxspltib");
    const WORD_OUT: Entry = (0, E::Extract(32), "xxextractuw");
    const WORD_IN: Entry = (0, E::Insert(32), "xxinsertw");
    let field = |shift: u32, bits: u32| word >> shift & ((1 << bits) - 1);
    let a = field(16, 5);
    match word >> 26 {
        4 => {
            let opcode = field(0, 11);
            let numbered = || {
                let (_, E::Extract(bits) | E::Insert(bits), _) = found(NUMBERED, opcode)? else {
                    return None;
                };
                (a + u32::from(*bits) / 8 <= 16).then(|| found(NUMBERED, opcode))?
            };
            let one = || found(ONE, opcode).filter(|_| a == 0);
            let bytes = || {
                const SUBSTITUTED: Entry = (1480, E::SubstituteBytes, "vsbox");
                const SIGMAS: &[Entry] = &[
                    (1666, E::Sigma(32), "vshasigmaw"),
                    (1730, E::Sigma(64), "vshasigmad"),
                ];
                if opcode == 1480 && field(11, 5) == 0 {
                    Some(&SUBSTITUTED)
                } else {
                    found(SIGMAS, opcode)
                }
            };
            found(THREE, opcode)
                .or_else(|| found(COMPARISONS, opcode & 0x3ff))
                .or_else(one)
                .or_else(|| found(ONE_BY_A, a).filter(|_| opcode == 1538))
                .or_else(numbered)
                .or_else(|| found(INDEXED, opcode))
                .or_else(bytes)
                .or_else(|| found(FOUR, field(0, 6)))
        }
        31 => {
            let opcode = field(1, 10);
            let entry = found(EXTENDED, opcode)?;
            let plain = match entry.1 {
                E::ShiftControl { .. } | E::LoadElement(_) | E::StoreElement(_) => field(0, 1) == 0,
                E::MoveFromSecond | E::MoveSplat => field(11, 5) == 0,
                _ => true,
            };
            plain.then_some(entry)
        }
        60 if field(4, 2) == 3 => Some(&SELECT),
        60 if field(1, 10) == 360 && field(19, 2) == 0 => Some(&SPLAT),
        60 => {
            let one = field(2, 9);
            match one {
                165 if a <= 12 => Some(&WORD_OUT),
                181 if a <= 12 => Some(&WORD_IN),
                475 => found(REVERSED, a),
                _ => found(SCALAR_THREE, field(3, 8))
                    .or_else(|| found(SCALAR_ONE, one).filter(|_| a == 0)),
            }
        }
        _ => None,
    }
}

pub(super) fn decoded(word: u32) -> Option<Elements> {
    entry(word).map(|entry| entry.1)
}

pub(super) fn text(instruction: &Instruction, of: Elements) -> String {
    let name = entry(instruction.word).map_or("", |entry| entry.2);
    let vectors = instruction.names_vectors();
    let vector = |register: u8| {
        if vectors { register - 32 } else { register }
    };
    let (t, a, b) = (
        vector(instruction.xt()),
        vector(instruction.xa()),
        vector(instruction.xb()),
    );
    let (ra, rb) = (instruction.ra(), instruction.rb());
    match of {
        E::Compare(..) | E::CompareFloats(_) => {
            let dot = if records(instruction) { "." } else { "" };
            format!("{name}{dot} {t}, {a}, {b}")
        }
        E::Select | E::PermuteReversed | E::PermuteXor => {
            format!("{name} {t}, {a}, {b}, {}", vector(third(instruction)))
        }
        E::MultiplySum { .. } | E::MultiplyAdd | E::MultiplyHighAdd { .. } => {
            format!("{name} {t}, {a}, {b}, {}", instruction.rc())
        }
        E::Extract(_) | E::Insert(_) => format!("{name} {t}, {b}, {ra}"),
        E::CountEvenBytes { .. } => format!("{name} {}, {b}", instruction.rt()),
        E::ExtractIndexed { .. } => format!("{name} {}, {ra}, {b}", instruction.rt()),
        E::SplatByte => format!("{name} {t}, {}", instruction.word >> 11 & 0xff),
        E::Sigma(_) => {
            let (choice, each) = sigma_choice(instruction);
            format!("{name} {t}, {a}, {}, {each}", u8::from(choice))
        }
        E::SubstituteBytes => format!("{name} {t}, {a}"),
        E::Unpack { .. }
        | E::Count { .. }
        | E::Negate(_)
        | E::SignExtend { .. }
        | E::Float { .. }
        | E::RoundFirst
        | E::ToInteger { .. }
        | E::FromInteger { .. }
        | E::Convert { .. }
        | E::ReverseBytes(_) => format!("{name} {t}, {b}"),
        E::ShiftControl { .. } | E::LoadElement(_) | E::StoreElement(_) => {
            format!("{name} {}, {ra}, {rb}", instruction.rt())
        }
        E::LoadCounted
        | E::StoreCounted
        | E::LoadElements(_)
        | E::StoreElements(_)
        | E::LoadSplat
        | E::LoadZero(_)
        | E::StoreLow(_)
        | E::MoveDoubles => format!("{name} {t}, {ra}, {rb}"),
        E::MoveFromSecond => format!("{name} {ra}, {t}"),
        E::MoveSplat => format!("{name} {t}, {ra}"),
        _ => format!("{name} {t}, {a}, {b}"),
    }
}

/// Whether a comparison sets cr6.
fn records(instruction: &Instruction) -> bool {
    instruction.word & 1 << 10 != 0
}

/// The third source register.
fn third(instruction: &Instruction) -> u8 {
    if instruction.names_vectors() {
        32 + instruction.rc()
    } else {
        instruction.rc() | ((instruction.word >> 3 & 1) as u8) << 5
    }
}

/// Whether the sigma functions are the large ones, and which elements take the second.
fn sigma_choice(instruction: &Instruction) -> (bool, u8) {
    (instruction.rb() & 16 != 0, instruction.rb() & 15)
}

/// Both halves of a register.
type Halves = (Expr, Expr);

fn halves(register: u8) -> Halves {
    (first(register), second(register))
}

fn both(a: Halves, b: Halves, f: impl Fn(Expr, Expr) -> Expr) -> Halves {
    (f(a.0, b.0), f(a.1, b.1))
}

fn each((high, low): Halves, f: impl Fn(Expr) -> Expr) -> Halves {
    (f(high), f(low))
}

fn high_word(value: Expr) -> Expr {
    Expr::bin(BinOp::Shr, value, Expr::number(32))
}

fn words(high: Expr, low: Expr) -> Expr {
    let high = Expr::bin(BinOp::Shl, high, Expr::number(32));
    Expr::bin(BinOp::Or, high, low)
}

/// `f` of the double in a half, or of the single in each of its words.
fn floats(single: bool, args: &[Expr], f: impl Fn(Vec<Expr>) -> Expr) -> Expr {
    if !single {
        return f(args.to_vec());
    }
    let of = |word: fn(Expr) -> Expr| f(args.iter().cloned().map(word).collect());
    words(of(high_word), of(low))
}

/// The lower or upper half of each element of `wide` bits, extended to all of it.
fn extended_half(wide: u8, value: Expr, upper: bool, signed: bool) -> Expr {
    let count = u64::from(wide / 2);
    let up = if upper {
        value
    } else {
        lane_shift(LaneOp::ShiftLeft, wide, value, count)
    };
    shifted_right(wide, up, count, (signed, false))
}

fn multiplied(bits: u8, a: Expr, b: Expr) -> Expr {
    match bits {
        64 => Expr::bin(BinOp::Mul, a, b),
        _ => lanewise(LaneOp::Mul, bits, a, b),
    }
}

/// The products of the even or odd elements of `bits` of two halves, at twice the width.
fn long_product(bits: u8, (a, b): (Expr, Expr), signed: (bool, bool), odd: bool) -> Expr {
    let wide = 2 * bits;
    // The first of two elements is the upper one.
    let part = |value, signed| extended_half(wide, value, !odd, signed);
    multiplied(wide, part(a, signed.0), part(b, signed.1))
}

/// The sum of a sum that wraps only from its one value past the largest, and of `other`,
/// held at the limits.
fn held_sum(bits: u8, sum: Expr, other: Expr) -> Expr {
    let smallest = Expr::number(replicated(1 << (bits - 1), bits));
    let wrapped = lanewise(LaneOp::Equal, bits, sum.clone(), smallest);
    // There it is the largest and one, which `other` takes.
    let other = lanewise(LaneOp::SubSaturatingSigned, bits, other, wrapped.clone());
    let sum = Expr::bin(BinOp::Xor, sum, wrapped);
    lanewise(LaneOp::AddSaturatingSigned, bits, sum, other)
}

/// A signed doubleword held at the limits of a signed word.
fn held_word(value: Expr) -> Expr {
    let (least, most) = (i64::from(i32::MIN) as u64, i64::from(i32::MAX) as u64);
    let value = lanewise(LaneOp::MaxSigned, 64, value, Expr::number(least));
    low(lanewise(LaneOp::MinSigned, 64, value, Expr::number(most)))
}

/// The bytes of `tables`, the last first, that `control` numbers from the last one.
fn permuted(tables: &[Expr], control: Expr) -> Expr {
    let op = Operation::Permute {
        bits: 8,
        tables: tables.len() as u8,
    };
    let mut args = vec![control];
    args.extend(tables.iter().cloned());
    Expr::apply(op, args)
}

fn byte_reversed(value: Expr) -> Expr {
    reverse_bytes(value, 64, 8)
}

/// The two halves of a round of AES, the first bytes in the lowest bits.
fn aes(round: AesRound, [low, high]: [Expr; 2], key: [Expr; 2]) -> [Expr; 2] {
    let [key_low, key_high] = key;
    let args = vec![low, high, key_low, key_high];
    [false, true].map(|high| Expr::apply(Operation::Aes { round, high }, args.clone()))
}

fn packed_saturating(from: u8, (high, low): Halves, signed: bool, unsigned: bool) -> Expr {
    if from < 64 || !signed {
        return held_narrow((low, high), from, (signed, unsigned));
    }
    let (least, most) = if unsigned {
        (0, mask(32))
    } else {
        (i64::from(i32::MIN) as u64, i64::from(i32::MAX) as u64)
    };
    let held = |value| {
        let value = lanewise(LaneOp::MaxSigned, 64, value, Expr::number(least));
        lanewise(LaneOp::MinSigned, 64, value, Expr::number(most))
    };
    narrowed((held(low), held(high)), from)
}

/// One of the functions of SHA-2 on each element: two rotations to the right and a third or,
/// in the small ones, a shift.
fn sigma(bits: u8, value: &Expr, large: bool, second: bool) -> Expr {
    let counts: [u64; 3] = match (bits, large, second) {
        (32, false, false) => [7, 18, 3],
        (32, false, true) => [17, 19, 10],
        (32, true, false) => [2, 13, 22],
        (32, true, true) => [6, 11, 25],
        (_, false, false) => [1, 8, 7],
        (_, false, true) => [19, 61, 6],
        (_, true, false) => [28, 34, 39],
        (_, true, true) => [14, 18, 41],
    };
    let turned = |count| rotated(bits, value.clone(), u64::from(bits) - count);
    let last = if large {
        turned(counts[2])
    } else {
        lane_shift(LaneOp::ShiftRight, bits, value.clone(), counts[2])
    };
    let xor = |a, b| Expr::bin(BinOp::Xor, a, b);
    xor(xor(turned(counts[0]), turned(counts[1])), last)
}

/// All ones in each element where the comparison holds.
fn compared(of: Elements, a: Expr, b: Expr) -> Expr {
    let holds = |test, args: [Expr; 2]| {
        let (operation, args) = float_test(test, Precision::Single, args);
        Expr::apply(operation, args)
    };
    match of {
        E::CompareFloats(test) => {
            let of = |word: fn(Expr) -> Expr| {
                let holds = holds(test, [a.clone(), b.clone()].map(word));
                low(Expr::bin(BinOp::Sub, Expr::number(0), holds))
            };
            words(of(high_word), of(low))
        }
        E::Compare(test, bits) => {
            let is = |a, b| lanewise(LaneOp::Equal, bits, a, b);
            let or = |a, b| Expr::bin(BinOp::Or, a, b);
            match test {
                Test::Equal => is(a, b),
                Test::Different => complement(is(a, b)),
                Test::DifferentOrZero => {
                    let zero = |value: &Expr| is(value.clone(), Expr::number(0));
                    let ends = or(zero(&a), zero(&b));
                    or(complement(is(a, b)), ends)
                }
                Test::Greater { signed: true } => lanewise(LaneOp::GreaterSigned, bits, a, b),
                Test::Greater { signed: false } => lanewise(LaneOp::GreaterUnsigned, bits, a, b),
            }
        }
        _ => unreachable!("{of:?} as a comparison"),
    }
}

fn float_test(test: FloatTest, p: Precision, [a, b]: [Expr; 2]) -> (Operation, Vec<Expr>) {
    match test {
        FloatTest::Equal => (Operation::FloatEqual(p), vec![a, b]),
        FloatTest::Greater => (Operation::FloatLess(p), vec![b, a]),
        FloatTest::GreaterEqual => (Operation::FloatLessEqual(p), vec![b, a]),
    }
}

fn counted(of: Counted, bits: u8, value: Expr) -> Expr {
    let lanes = |op, value| lanewise(op, bits, value, Expr::number(0));
    match (of, bits) {
        (Counted::LeadingZeros, 64) => Expr::apply(Operation::CountLeadingZeros(64), vec![value]),
        (Counted::LeadingZeros, _) => lanes(LaneOp::CountLeadingZeros, value),
        (Counted::Ones, 64) => Expr::apply(Operation::PopCount(64), vec![value]),
        (Counted::Ones, _) => lanes(LaneOp::PopCount, value),
        (Counted::TrailingZeros, 64) => Expr::apply(Operation::CountTrailingZeros(64), vec![value]),
        (Counted::TrailingZeros, _) => {
            let ones = Expr::number(replicated(1, bits));
            let below = lanewise(LaneOp::Sub, bits, value.clone(), ones);
            lanes(
                LaneOp::PopCount,
                Expr::bin(BinOp::And, below, complement(value)),
            )
        }
    }
}

impl Lifter<'_> {
    pub(super) fn elements(&mut self, instruction: &Instruction, of: Elements, pc: u64) {
        if self.elements_in_memory(instruction, of, pc) || self.elements_moved(instruction, of) {
            return;
        }
        let (target, xa, xb) = (instruction.xt(), instruction.xa(), instruction.xb());
        let (a, b) = (halves(xa), halves(xb));
        let result = match of {
            E::Float { op, single } => {
                let op = self.float_element(op, single);
                each(b, |half| floats(single, &[half], &op))
            }
            E::ToInteger { .. } | E::FromInteger { .. } | E::Convert { .. } => {
                each(b, self.converted(of))
            }
            E::RoundFirst => {
                let op = self.float_element(F::Round(None), false);
                self.assign(doublewords(target).0, op(vec![b.0]));
                return;
            }
            E::Arithmetic(op) => {
                let operands = instruction.scalar_operands();
                let single = Precision::Single;
                let of = |half: fn(u8) -> Expr| {
                    if let Some(operation) = on_floats(op, single) {
                        let operation = self.out.rounded(operation);
                        return floats(true, &[half(xa), half(xb)], |args| {
                            Expr::apply(operation, args)
                        });
                    }
                    let ScalarOperands {
                        a,
                        multiplier,
                        addend,
                        ..
                    } = operands;
                    let values = [a, multiplier, addend].map(half);
                    words(
                        self.fused(op, single, values.clone().map(high_word)),
                        self.fused(op, single, values.map(low)),
                    )
                };
                (of(first), of(second))
            }
            E::Cipher { inverse, last } => {
                let round = match (inverse, last) {
                    (false, false) => AesRound::Encrypt,
                    (false, true) => AesRound::EncryptLast,
                    (true, _) => AesRound::DecryptLast,
                };
                let bytes = |(high, low)| [byte_reversed(high), byte_reversed(low)];
                let [low, high] = aes(round, bytes(a), bytes(b));
                let state = [self.hold_in(0, low), self.hold_in(1, high)];
                // The inverse round adds the key before it mixes the columns.
                let [low, high] = if inverse && !last {
                    let zeros = [0, 0].map(Expr::number);
                    let [low, high] = aes(AesRound::InverseMixColumns, state, zeros);
                    self.assign(doublewords(target).0, low);
                    self.assign(doublewords(target).1, high);
                    [first(target), second(target)]
                } else {
                    state
                };
                (byte_reversed(low), byte_reversed(high))
            }
            E::SubstituteBytes => {
                // The last round also moves the rows: here they are moved back before it.
                const MOVED: [u64; 2] = [0x0b0e_0104_070a_0d00, 0x0306_090c_0f02_0508];
                let tables = [a.1, a.0];
                let state = MOVED.map(|from| permuted(&tables, Expr::number(!from)));
                let [low, high] = aes(AesRound::EncryptLast, state, [0, 0].map(Expr::number));
                let (low, high) = (self.hold_in(0, low), self.hold_in(1, high));
                (byte_reversed(low), byte_reversed(high))
            }
            E::Extreme { larger, of, single } => {
                let precision = precision(single);
                let op = |args: Vec<Expr>| match of {
                    Scope::Ordered => {
                        let test = Operation::FloatLess(precision);
                        let (x, y) = (args[0].clone(), args[1].clone());
                        let sides = if larger { [&y, &x] } else { [&x, &y] };
                        let test = Expr::apply(test, sides.map(Expr::clone).to_vec());
                        Expr::select(Cond::Ne, 64, test, Expr::number(0), x, y)
                    }
                    _ => Expr::apply(
                        Operation::FloatExtreme {
                            precision,
                            larger,
                            numbers: true,
                        },
                        args,
                    ),
                };
                if of != Scope::Elements {
                    self.assign(doublewords(target).0, op(vec![a.0, b.0]));
                    return;
                }
                both(a, b, |a, b| floats(single, &[a, b], op))
            }
            E::Compare(..) | E::CompareFloats(_) => {
                let result = both(a, b, |a, b| compared(of, a, b));
                self.write_vector(target, result.0, result.1);
                if records(instruction) {
                    self.whole_or_none(target);
                }
                return;
            }
            E::Select => {
                let c = halves(third(instruction));
                (selected(c.0, b.0, a.0), selected(c.1, b.1, a.1))
            }
            E::Insert(bits) => {
                // The place of the element from the lowest bit of the register.
                let place = 128 - 8 * u32::from(instruction.ra()) - u32::from(bits);
                let ones = u128::from(mask(bits.into())) << place;
                let moved = [Expr::number(0), b.0.clone(), Expr::number(0)];
                let old = halves(target);
                let within = |from: u32, old: Expr| {
                    let ones = (ones >> from) as u64;
                    if ones == 0 {
                        return old;
                    }
                    let moved = window(&moved, u64::from(64 + from - place));
                    selected(Expr::number(ones), moved, old)
                };
                (within(64, old.0), within(0, old.1))
            }
            E::PermuteTarget { reversed } => {
                let old = halves(target);
                each(b, |control| {
                    let control = if reversed {
                        control
                    } else {
                        complement(control)
                    };
                    let tables = [&old.1, &old.0, &a.1, &a.0].map(Expr::clone);
                    permuted(&tables, control)
                })
            }
            _ => elements(instruction, of, a, b),
        };
        self.write_vector(target, result.0, result.1);
    }

    /// The function a float element goes through, which may depend on the mode in force.
    fn float_element(&self, op: FloatElement, single: bool) -> impl Fn(Vec<Expr>) -> Expr + use<> {
        let precision = precision(single);
        let operations: Vec<Operation> = match op {
            F::SquareRoot => vec![self.out.rounded(Operation::FloatSqrt(precision))],
            F::Absolute => vec![Operation::FloatAbs(precision)],
            F::NegativeAbsolute => vec![
                Operation::FloatAbs(precision),
                Operation::FloatNegate(precision),
            ],
            F::Negate => vec![Operation::FloatNegate(precision)],
            F::Round(rounding) => {
                let rounding = rounding.unwrap_or_else(|| self.out.current_rounding());
                vec![Operation::FloatRound(precision, rounding)]
            }
        };
        move |args| {
            operations
                .iter()
                .fold(args, |args, op| vec![Expr::apply(*op, args)])
                .swap_remove(0)
        }
    }

    /// Conversions of each half. Elements of 32 bits beside those of 64 are the upper words,
    /// which the lower ones repeat where they are written.
    fn converted(&self, of: Elements) -> impl Fn(Expr) -> Expr {
        let (from, op, to) = match of {
            E::ToInteger {
                single,
                bits,
                unsigned,
            } => {
                let op = Operation::FloatToInt {
                    signed: !unsigned,
                    bits,
                    from: precision(single),
                    invalid: Unrepresentable::saturating(Limit::Least),
                    rounding: Rounding::TowardZero,
                };
                (if single { 32 } else { 64 }, op, bits)
            }
            E::FromInteger { bits, unsigned } => {
                let op = Operation::IntToFloat {
                    signed: !unsigned,
                    bits,
                    to: Precision::Single,
                };
                (bits, op, 32)
            }
            _ => {
                let to_single = of == E::Convert { to_single: true };
                let op = Operation::FloatConvert {
                    from: precision(!to_single),
                    to: precision(to_single),
                };
                if to_single {
                    (64, op, 32)
                } else {
                    (32, op, 64)
                }
            }
        };
        let op = self.out.rounded(op);
        move |half| match (from, to) {
            (32, 32) => floats(true, &[half], |args| Expr::apply(op, args)),
            (32, _) => Expr::apply(op, vec![high_word(half)]),
            (_, 32) => replicate(Expr::apply(op, vec![half]), 32),
            _ => Expr::apply(op, vec![half]),
        }
    }

    /// Sets cr6 by a register whose elements are all ones or zeros: whether all are ones and
    /// whether none is.
    fn whole_or_none(&mut self, register: u8) {
        let (high, low) = halves(register);
        let holds = |op, value| {
            let folded = Expr::bin(op, high.clone(), low.clone());
            Expr::holds(Cond::Eq, 64, folded, Expr::number(value))
        };
        let (whole, none) = (holds(BinOp::And, u64::MAX), holds(BinOp::Or, 0));
        self.set_bit(24, whole);
        self.set_bit(25, Expr::number(0));
        self.set_bit(26, none);
        self.set_bit(27, Expr::number(0));
    }

    /// The instructions between vector-scalar and general registers.
    fn elements_moved(&mut self, instruction: &Instruction, of: Elements) -> bool {
        let (rt, ra) = (instruction.rt(), instruction.ra());
        let target = doublewords(instruction.xt());
        match of {
            E::MoveFromSecond => self.write(ra, second(instruction.xt())),
            E::MoveDoubles => {
                let high = if ra == 0 {
                    Expr::number(0)
                } else {
                    self.operand(ra)
                };
                self.assign(target.0, high);
                let low = self.operand(instruction.rb());
                self.assign(target.1, low);
            }
            E::MoveSplat => {
                let value = replicate(Self::word(ra), 32);
                self.assign(target.0, value);
                self.assign(target.1, Expr::reg(target.0, 64));
            }
            E::CountEvenBytes { trailing } => {
                let odd = |half| {
                    let top = Expr::bin(BinOp::Shl, half, Expr::number(7));
                    Expr::apply(Operation::SignBits(8), vec![top])
                };
                let (high, below) = each(halves(instruction.xb()), odd);
                let odd = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::Shl, high, Expr::number(8)),
                    below,
                );
                // A bit past the last byte, at which the count stops.
                let or = |a, bit| Expr::bin(BinOp::Or, a, Expr::number(bit));
                let count = if trailing {
                    Expr::apply(Operation::CountTrailingZeros(32), vec![or(odd, 1 << 16)])
                } else {
                    let odd = Expr::bin(BinOp::Shl, odd, Expr::number(16));
                    Expr::apply(Operation::CountLeadingZeros(32), vec![or(odd, 1 << 15)])
                };
                self.write(rt, count);
            }
            E::ExtractIndexed { bits, right } => {
                let bytes = Expr::bin(BinOp::Shl, self.operand(ra), Expr::number(3));
                let count = if right {
                    bytes
                } else {
                    let last = Expr::number(128 - u64::from(bits));
                    Expr::bin(BinOp::Sub, last, bytes)
                };
                let (_, value) = shifted_whole(true, 0x78, halves(instruction.xb()), count);
                let ones = Expr::number(mask(bits.into()));
                self.write(rt, Expr::bin(BinOp::And, value, ones));
            }
            _ => return false,
        }
        true
    }

    /// The loads and stores, and the control that comes from an address.
    fn elements_in_memory(&mut self, instruction: &Instruction, of: Elements, pc: u64) -> bool {
        let (ra, xt) = (instruction.ra(), instruction.xt());
        let target = doublewords(xt);
        let load = |address: Expr, width| Expr::Load {
            addr: Box::new(address),
            width,
            signed: false,
        };
        let big = self.big();
        match of {
            E::ShiftControl { right } => {
                let address = self.indexed_address(ra, instruction.rb());
                let start = Expr::bin(BinOp::And, address, Expr::number(15));
                let start = if right {
                    Expr::bin(BinOp::Sub, Expr::number(16), start)
                } else {
                    start
                };
                let start = self.hold(replicate(start, 8));
                let from = |bytes: u64| Expr::bin(BinOp::Add, start.clone(), Expr::number(bytes));
                self.assign(target.0, from(0x0001_0203_0405_0607));
                self.assign(target.1, from(0x0809_0a0b_0c0d_0e0f));
            }
            E::LoadElement(bits) | E::StoreElement(bits) => {
                let bytes = u64::from(bits / 8);
                let address = self.indexed_address(ra, instruction.rb());
                let address = Expr::bin(BinOp::And, address, Expr::number(bytes.wrapping_neg()));
                let address = self.hold(address);
                let place = Expr::bin(BinOp::Shl, address.clone(), Expr::number(3));
                let count = if big {
                    Expr::bin(BinOp::Sub, Expr::number(128 - u64::from(bits)), place)
                } else {
                    place
                };
                if matches!(of, E::LoadElement(_)) {
                    let value = load(address, bits / 8);
                    self.assign(target.1, value);
                    let value = (Expr::number(0), second(xt));
                    let (high, low) = shifted_whole(false, 0x78, value, count);
                    self.write_vector(xt, high, low);
                    return true;
                }
                let (_, value) = shifted_whole(true, 0x78, halves(xt), count);
                let ones = Expr::number(mask(bits.into()));
                self.store(address, Expr::bin(BinOp::And, value, ones), bits / 8);
            }
            E::LoadCounted | E::StoreCounted => {
                // The lanes of such an access are the lowest first, as only little-endian
                // memory has them in a register.
                if big {
                    let writes = if of == E::LoadCounted {
                        vec![target.0, target.1]
                    } else {
                        Vec::new()
                    };
                    self.unsupported(instruction, pc, writes);
                    return true;
                }
                let address = if ra == 0 {
                    Expr::number(0)
                } else {
                    self.operand(ra)
                };
                let count = Expr::bin(BinOp::Shr, self.operand(instruction.rb()), Expr::number(56));
                let count = self.hold(count);
                let some = Expr::bin(BinOp::Shl, Expr::number(1), count.clone());
                let some = Expr::bin(BinOp::Sub, some, Expr::number(1));
                let most = Expr::number(16);
                let mask = Expr::select(Cond::Cc, 64, count, most, some, Expr::number(0xffff));
                let slot = |index| RegRef { index, width: 64 };
                let (lanes, bits) = (16, 8);
                let access = if of == E::LoadCounted {
                    Stmt::machine(
                        MachineInstruction::LoadLanes { lanes, bits },
                        vec![address, mask],
                        vec![slot(target.1), slot(target.0)],
                    )
                } else {
                    Stmt::machine(
                        MachineInstruction::StoreLanes { lanes, bits },
                        vec![address, mask, second(xt), first(xt)],
                        Vec::new(),
                    )
                };
                self.out.stmts.push(access);
            }
            E::LoadElements(bits) | E::StoreElements(bits) => {
                let address = self.indexed_address(ra, instruction.rb());
                let next = self.fit(Expr::bin(BinOp::Add, address.clone(), Expr::number(8)));
                // The whole register is one element, whose first half little-endian memory
                // has last.
                let (at_first, at_second) = if bits == 128 && !big {
                    (next, address)
                } else {
                    (address, next)
                };
                // Elsewhere the first element is the lowest one of what is loaded.
                let turned = |value| match bits {
                    128 => value,
                    _ if big => value,
                    8 => byte_reversed(value),
                    _ => reverse_lanes(value, bits, 64),
                };
                if matches!(of, E::LoadElements(_)) {
                    self.assign(target.0, load(at_first, 8));
                    self.assign(target.1, load(at_second, 8));
                    self.assign(target.0, turned(first(xt)));
                    self.assign(target.1, turned(second(xt)));
                } else {
                    self.store(at_first, turned(first(xt)), 8);
                    self.store(at_second, turned(second(xt)), 8);
                }
            }
            E::LoadSplat => {
                let address = self.indexed_address(ra, instruction.rb());
                let value = replicate(self.hold(load(address, 4)), 32);
                self.assign(target.0, value);
                self.assign(target.1, Expr::reg(target.0, 64));
            }
            E::LoadZero(bits) => {
                let address = self.indexed_address(ra, instruction.rb());
                self.assign(target.0, load(address, bits / 8));
            }
            E::StoreLow(bits) => {
                let address = self.indexed_address(ra, instruction.rb());
                let ones = Expr::number(mask(bits.into()));
                let value = Expr::bin(BinOp::And, first(xt), ones);
                self.store(address, value, bits / 8);
            }
            _ => return false,
        }
        true
    }
}

/// What depends on the sources alone.
fn elements(instruction: &Instruction, of: Elements, a: Halves, b: Halves) -> Halves {
    let c = || halves(32 + instruction.rc());
    match of {
        E::Lanes(op, bits) => both(a, b, |a, b| lanewise(op, bits, a, b)),
        E::Merge { bits, low } => {
            let (a, b) = if low { (a.1, b.1) } else { (a.0, b.0) };
            let (below, above) = interleaved(b, a, bits);
            (above, below)
        }
        E::MergeEveryOther { odd } => both(a, b, |a, b| {
            if odd {
                words(a, low(b))
            } else {
                let kept = Expr::number(!mask(32));
                Expr::bin(BinOp::Or, Expr::bin(BinOp::And, a, kept), high_word(b))
            }
        }),
        E::Unpack { bits, low } => {
            let (below, above) = widened(if low { b.1 } else { b.0 }, bits, true);
            (above, below)
        }
        E::PackSaturating {
            from,
            signed,
            unsigned,
        } => (
            packed_saturating(from, a, signed, unsigned),
            packed_saturating(from, b, signed, unsigned),
        ),
        E::MultiplyLong { bits, signed, odd } => both(a, b, |a, b| {
            long_product(bits, (a, b), (signed, signed), odd)
        }),
        E::Quadword { subtract } => {
            let op = if subtract { BinOp::Sub } else { BinOp::Add };
            let low = Expr::bin(op, a.1.clone(), b.1.clone());
            let carried = if subtract {
                Expr::holds(Cond::Cc, 64, a.1, b.1)
            } else {
                Expr::holds(Cond::Cc, 64, low.clone(), a.1)
            };
            (Expr::bin(op, Expr::bin(op, a.0, b.0), carried), low)
        }
        E::Carry { subtract } => both(a, b, |a, b| {
            let greater = |a, b| lanewise(LaneOp::GreaterUnsigned, 32, a, b);
            let carries = if subtract {
                complement(greater(b, a))
            } else {
                greater(b, complement(a))
            };
            Expr::bin(BinOp::And, carries, Expr::number(replicated(1, 32)))
        }),
        E::Average {
            bits: bits @ (8 | 16),
            signed: false,
        } => both(a, b, |a, b| lanewise(LaneOp::Average, bits, a, b)),
        E::Average { bits, signed } => {
            both(a, b, |a, b| halved(Halving::RoundedSum, bits, signed, a, b))
        }
        E::AbsoluteDifference(bits) => both(a, b, |a, b| absolute_difference(bits, false, a, b)),
        E::Count { of, bits } => each(b, |value| counted(of, bits, value)),
        E::Negate(64) => each(b, |value| Expr::bin(BinOp::Sub, Expr::number(0), value)),
        E::Negate(bits) => each(b, |value| negated(LaneOp::Sub, bits, value)),
        E::SignExtend { from, to: 64 } => each(b, |value| {
            sign_extend(
                Expr::bin(BinOp::And, value, Expr::number(mask(from.into()))),
                from / 8,
            )
        }),
        E::SignExtend { from, to } => each(b, |value| {
            let count = u64::from(to - from);
            let up = lane_shift(LaneOp::ShiftLeft, to, value, count);
            shifted_right(to, up, count, (true, false))
        }),
        E::SumWithin { bits, signed } => both(a, b, |mut sums, b| {
            for wide in [16, 32] {
                if wide > bits {
                    sums = neighbours_added(wide, sums, signed);
                }
            }
            let op = if signed {
                LaneOp::AddSaturatingSigned
            } else {
                LaneOp::AddSaturatingUnsigned
            };
            lanewise(op, 32, sums, b)
        }),
        E::SumWords { whole } => {
            let signed_low = |value| sign_extend(low(value), 4);
            let add = |a, b| Expr::bin(BinOp::Add, a, b);
            let both_words =
                |value: Expr| add(sign_extend(high_word(value.clone()), 4), signed_low(value));
            if whole {
                let sum = add(add(both_words(a.0), both_words(a.1)), signed_low(b.1));
                (Expr::number(0), held_word(sum))
            } else {
                both(a, b, |a, b| held_word(add(both_words(a), signed_low(b))))
            }
        }
        E::MultiplySum { bits, signed, held } => {
            let of = |a: Expr, b: Expr, c: Expr| {
                let product = |odd| long_product(bits, (a.clone(), b.clone()), signed, odd);
                let (even, odd) = (product(false), product(true));
                let any = signed.0 || signed.1;
                if bits == 8 {
                    let sums = lanewise(
                        LaneOp::Add,
                        32,
                        neighbours_added(32, even, any),
                        neighbours_added(32, odd, any),
                    );
                    lanewise(LaneOp::Add, 32, sums, c)
                } else if !held {
                    lanewise(LaneOp::Add, 32, lanewise(LaneOp::Add, 32, even, odd), c)
                } else if any {
                    held_sum(32, lanewise(LaneOp::Add, 32, even, odd), c)
                } else {
                    let add = |a, b| lanewise(LaneOp::AddSaturatingUnsigned, 32, a, b);
                    add(add(even, odd), c)
                }
            };
            let c = c();
            (of(a.0, b.0, c.0), of(a.1, b.1, c.1))
        }
        E::MultiplyAdd => {
            let of = |a, b, c| lanewise(LaneOp::Add, 16, multiplied(16, a, b), c);
            let c = c();
            (of(a.0, b.0, c.0), of(a.1, b.1, c.1))
        }
        E::MultiplyHighAdd { rounded } => {
            let of = |a, b, c| {
                let high = doubled_high(16, a, b, rounded);
                held_sum(16, high, c)
            };
            let c = c();
            (of(a.0, b.0, c.0), of(a.1, b.1, c.1))
        }
        E::PermuteReversed => each(c(), |control| {
            permuted(&[&b.1, &b.0, &a.1, &a.0].map(Expr::clone), control)
        }),
        E::PermuteXor => each(c(), |control| {
            let of = |table: &Halves, control| {
                permuted(&[&table.1, &table.0].map(Expr::clone), complement(control))
            };
            let high = Expr::bin(BinOp::Shr, control.clone(), Expr::number(4));
            Expr::bin(BinOp::Xor, of(&a, high), of(&b, control))
        }),
        E::PermuteBits => {
            let bits = |control: Expr| {
                let byte = Expr::bin(BinOp::Shr, control.clone(), Expr::number(3));
                let bytes = permuted(&[&a.1, &a.0].map(Expr::clone), complement(byte));
                let count = Expr::bin(BinOp::And, control.clone(), Expr::number(replicated(7, 8)));
                // The bit at the top of its byte, but none for a number past the last.
                let top = lanewise(LaneOp::ShiftVariableUnsigned, 8, bytes, count);
                let top = Expr::bin(BinOp::And, top, complement(control));
                Expr::apply(Operation::SignBits(8), vec![top])
            };
            let high = Expr::bin(BinOp::Shl, bits(b.0), Expr::number(8));
            (Expr::bin(BinOp::Or, high, bits(b.1)), Expr::number(0))
        }
        E::PolynomialSum(64) => {
            let of = |op| {
                let product = |a, b| lanewise(op, 64, a, b);
                let (high, low) = both(a.clone(), b.clone(), product);
                Expr::bin(BinOp::Xor, high, low)
            };
            (of(LaneOp::MulHighCarryless), of(LaneOp::MulCarryless))
        }
        E::PolynomialSum(bits) => both(a, b, |a, b| {
            let wide = 2 * bits;
            let product = |upper| {
                let part = |value: &Expr| extended_half(wide, value.clone(), upper, false);
                lanewise(LaneOp::MulCarryless, wide, part(&a), part(&b))
            };
            Expr::bin(BinOp::Xor, product(true), product(false))
        }),
        E::Sigma(bits) => {
            let (large, second) = sigma_choice(instruction);
            let of = |value: Expr, choice: u8| {
                let sigma = |second| sigma(bits, &value, large, second);
                match (bits, choice) {
                    (64, _) => sigma(choice & 2 != 0),
                    (_, 0 | 3) => sigma(choice == 3),
                    _ => {
                        let ones = mask(32) << if choice == 2 { 32 } else { 0 };
                        selected(Expr::number(ones), sigma(true), sigma(false))
                    }
                }
            };
            (of(a.0, second >> 2), of(a.1, second & 3))
        }
        E::Extract(bits) => {
            let place = 128 - 8 * u64::from(instruction.ra()) - u64::from(bits);
            let value = window(&[b.1, b.0], place);
            let value = Expr::bin(BinOp::And, value, Expr::number(mask(bits.into())));
            (value, Expr::number(0))
        }
        E::ReverseBytes(128) => (byte_reversed(b.1), byte_reversed(b.0)),
        E::ReverseBytes(bits) => each(b, |value| reverse_lanes(value, 8, bits)),
        E::SplatByte => {
            let value = Expr::number(replicated(u64::from(instruction.word >> 11 & 0xff), 8));
            (value.clone(), value)
        }
        E::ScalarCompare(test) => {
            let (operation, args) = float_test(test, Precision::Double, [a.0, b.0]);
            let holds = Expr::apply(operation, args);
            let mask = Expr::bin(BinOp::Sub, Expr::number(0), holds);
            (mask, Expr::number(0))
        }
        E::CopySign { single } => {
            let bits = if single { 32 } else { 64 };
            let sign = replicated(1 << (bits - 1), bits);
            both(a, b, |a, b| {
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, a, Expr::number(sign)),
                    Expr::bin(BinOp::And, b, Expr::number(!sign)),
                )
            })
        }
        _ => unreachable!("{of:?} on whole registers"),
    }
}
