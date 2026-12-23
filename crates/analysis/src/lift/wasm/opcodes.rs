//! The instructions that take their operands from the stack, leave at most
//! one value there and go on to the next: names, types and meanings.

use vlk_ir::ir::{AtomicOp, BinOp, Cond, Operation, Rounding};
use vlk_loader::loader::wasm::ValType::{self, F32, F64, I32, I64, Ref, V128};
use vlk_types::types::Precision;

use Follows::{Access, AccessLane, Indices, Lane, Lanes, Nothing, Words, Zero};
use Meaning::{
    Atomic, Bits, Compare, CompareFloats, CopySign, Count, DropSegment, EqualsZero, Extreme, Fence,
    Float, Integer, Load, MemoryCopy, MemoryFill, MemoryGrow, MemorySize, Resize, Rotate, Round,
    Shift, SignExtend, Store, ToFloat, ToInteger, Unmodelled,
};

/// What follows the opcode in the code.
#[derive(Debug, Clone, Copy)]
pub enum Follows {
    Nothing,
    /// The alignment, as a power of two, and the offset of an access to memory.
    Access,
    /// These, and the number of a lane.
    AccessLane,
    Lane,
    /// Sixteen lanes' numbers.
    Lanes,
    /// The four words of a vector.
    Words,
    /// So many indices, of which the last `memories` name a memory.
    Indices {
        count: usize,
        memories: usize,
    },
    /// A byte that is zero.
    Zero,
}

#[derive(Debug, Clone, Copy)]
pub enum Relation {
    Equal,
    Unequal,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
}

#[derive(Debug, Clone, Copy)]
pub enum Meaning {
    EqualsZero,
    Compare(Cond),
    CompareFloats(Relation),
    Count(fn(u8) -> Operation),
    Integer(BinOp),
    Shift(BinOp),
    Rotate {
        right: bool,
    },
    Float(fn(Precision) -> Operation),
    Round(Rounding),
    Extreme {
        larger: bool,
    },
    CopySign,
    /// The operand's low bits as they are.
    Bits,
    /// The operand's low bytes, extended by their sign.
    SignExtend(u8),
    /// The trapping conversions agree with the saturating ones wherever they
    /// do not trap.
    ToInteger {
        signed: bool,
    },
    ToFloat {
        signed: bool,
    },
    /// A float in the other precision.
    Resize,
    Load {
        bytes: u8,
        signed: bool,
    },
    Store {
        bytes: u8,
    },
    /// An access of so many bytes that other threads see whole and in order.
    Atomic(AtomicOp, u8),
    Fence,
    MemorySize,
    MemoryGrow,
    MemoryCopy,
    MemoryFill,
    /// Gives up a segment that `memory.init` or `table.init` reads.
    DropSegment,
    Unmodelled,
}

impl Meaning {
    /// Whether the first operand is an address in memory.
    pub fn accesses(self) -> bool {
        matches!(
            self,
            Self::Load { .. } | Self::Store { .. } | Self::Atomic(..)
        )
    }
}

#[derive(Debug)]
pub struct Row {
    pub name: &'static str,
    pub takes: &'static [ValType],
    pub gives: Option<ValType>,
    pub follows: Follows,
    pub meaning: Meaning,
}

/// The operands of an instruction that takes `count` of `ty`.
const fn alike(ty: ValType, count: usize) -> &'static [ValType] {
    let all: &[ValType; 3] = match ty {
        I32 => &[I32; 3],
        I64 => &[I64; 3],
        F32 => &[F32; 3],
        F64 => &[F64; 3],
        V128 => &[V128; 3],
        Ref => &[Ref; 3],
    };
    all.split_at(count).0
}

/// An address and `ty`, once or twice.
const fn addressed(ty: ValType, count: usize) -> &'static [ValType] {
    let all: &[ValType; 3] = match ty {
        I32 => &[I32; 3],
        I64 => &[I32, I64, I64],
        F32 => &[I32, F32, F32],
        F64 => &[I32, F64, F64],
        V128 => &[I32, V128, V128],
        Ref => &[I32, Ref, Ref],
    };
    all.split_at(count + 1).0
}

const fn row(
    name: &'static str,
    takes: &'static [ValType],
    gives: Option<ValType>,
    follows: Follows,
    meaning: Meaning,
) -> Row {
    Row {
        name,
        takes,
        gives,
        follows,
        meaning,
    }
}

const fn one(name: &'static str, takes: ValType, gives: ValType, meaning: Meaning) -> Row {
    row(name, alike(takes, 1), Some(gives), Nothing, meaning)
}

const fn two(name: &'static str, takes: ValType, gives: ValType, meaning: Meaning) -> Row {
    row(name, alike(takes, 2), Some(gives), Nothing, meaning)
}

const fn load(name: &'static str, ty: ValType, bytes: u8, signed: bool) -> Row {
    let meaning = Load { bytes, signed };
    row(name, &[I32], Some(ty), Access, meaning)
}

const fn store(name: &'static str, ty: ValType, bytes: u8) -> Row {
    row(name, addressed(ty, 1), None, Access, Store { bytes })
}

const fn atomic(name: &'static str, ty: ValType, op: AtomicOp, bytes: u8) -> Row {
    let (count, gives) = match op {
        AtomicOp::Load => (0, Some(ty)),
        AtomicOp::Store => (1, None),
        AtomicOp::CompareExchange => (2, Some(ty)),
        _ => (1, Some(ty)),
    };
    let meaning = Atomic(op, bytes);
    row(name, addressed(ty, count), gives, Access, meaning)
}

/// An instruction with `count` indices, of which the last `memories` name a
/// memory.
const fn indexed(
    name: &'static str,
    takes: &'static [ValType],
    gives: Option<ValType>,
    (count, memories): (usize, usize),
    meaning: Meaning,
) -> Row {
    row(name, takes, gives, Indices { count, memories }, meaning)
}

/// An operation on `count` vectors.
const fn vectors(name: &'static str, count: usize) -> Row {
    row(name, alike(V128, count), Some(V128), Nothing, Unmodelled)
}

const fn unary(name: &'static str) -> Row {
    vectors(name, 1)
}

const fn binary(name: &'static str) -> Row {
    vectors(name, 2)
}

const fn ternary(name: &'static str) -> Row {
    vectors(name, 3)
}

const fn shift(name: &'static str) -> Row {
    row(name, &[V128, I32], Some(V128), Nothing, Unmodelled)
}

/// A vector's lanes as one number.
const fn summary(name: &'static str) -> Row {
    one(name, V128, I32, Unmodelled)
}

const fn splat(name: &'static str, lane: ValType) -> Row {
    one(name, lane, V128, Unmodelled)
}

const fn extract(name: &'static str, lane: ValType) -> Row {
    row(name, &[V128], Some(lane), Lane, Unmodelled)
}

const fn replace(name: &'static str, lane: ValType) -> Row {
    let takes: &[ValType] = match lane {
        I64 => &[V128, I64],
        F32 => &[V128, F32],
        F64 => &[V128, F64],
        _ => &[V128, I32],
    };
    row(name, takes, Some(V128), Lane, Unmodelled)
}

const fn load_vector(name: &'static str) -> Row {
    row(name, &[I32], Some(V128), Access, Unmodelled)
}

const fn load_lane(name: &'static str) -> Row {
    row(name, &[I32, V128], Some(V128), AccessLane, Unmodelled)
}

const fn store_lane(name: &'static str) -> Row {
    row(name, &[I32, V128], None, AccessLane, Unmodelled)
}

/// The instruction of a one-byte opcode, or of the opcode `sub` after the
/// prefix `opcode`; None for the opcodes that take part in control flow, name
/// a local, global or function, or give a constant, and for those not assigned.
pub fn find(opcode: u8, sub: u32) -> Option<&'static Row> {
    let sparse = |rows: &'static [(u16, Row)]| {
        rows.binary_search_by_key(&sub, |(number, _)| u32::from(*number))
            .ok()
            .map(|index| &rows[index].1)
    };
    match opcode {
        0x25 | 0x26 => TABLE.get(usize::from(opcode - 0x25)),
        0x28..=0x40 => MEMORY.get(usize::from(opcode - 0x28)),
        0x45..=0xc4 => NUMERIC.get(usize::from(opcode - 0x45)),
        0xd1 => Some(&REF_IS_NULL),
        0xfc => BULK.get(sub as usize),
        0xfd => sparse(&VECTOR),
        0xfe => sparse(&ATOMIC),
        _ => None,
    }
}

static REF_IS_NULL: Row = one("ref.is_null", Ref, I32, EqualsZero);

/// The opcodes 0x25 and 0x26.
static TABLE: [Row; 2] = [
    indexed("table.get", &[I32], Some(Ref), (1, 0), Unmodelled),
    indexed("table.set", &[I32, Ref], None, (1, 0), Unmodelled),
];

/// The opcodes 0x28 to 0x40.
static MEMORY: [Row; 25] = [
    load("i32.load", I32, 4, false),
    load("i64.load", I64, 8, false),
    load("f32.load", F32, 4, false),
    load("f64.load", F64, 8, false),
    load("i32.load8_s", I32, 1, true),
    load("i32.load8_u", I32, 1, false),
    load("i32.load16_s", I32, 2, true),
    load("i32.load16_u", I32, 2, false),
    load("i64.load8_s", I64, 1, true),
    load("i64.load8_u", I64, 1, false),
    load("i64.load16_s", I64, 2, true),
    load("i64.load16_u", I64, 2, false),
    load("i64.load32_s", I64, 4, true),
    load("i64.load32_u", I64, 4, false),
    store("i32.store", I32, 4),
    store("i64.store", I64, 8),
    store("f32.store", F32, 4),
    store("f64.store", F64, 8),
    store("i32.store8", I32, 1),
    store("i32.store16", I32, 2),
    store("i64.store8", I64, 1),
    store("i64.store16", I64, 2),
    store("i64.store32", I64, 4),
    indexed("memory.size", &[], Some(I32), (1, 1), MemorySize),
    indexed("memory.grow", &[I32], Some(I32), (1, 1), MemoryGrow),
];

/// The opcodes 0x45 to 0xc4.
static NUMERIC: [Row; 128] = [
    one("i32.eqz", I32, I32, EqualsZero),
    two("i32.eq", I32, I32, Compare(Cond::Eq)),
    two("i32.ne", I32, I32, Compare(Cond::Ne)),
    two("i32.lt_s", I32, I32, Compare(Cond::Lt)),
    two("i32.lt_u", I32, I32, Compare(Cond::Cc)),
    two("i32.gt_s", I32, I32, Compare(Cond::Gt)),
    two("i32.gt_u", I32, I32, Compare(Cond::Hi)),
    two("i32.le_s", I32, I32, Compare(Cond::Le)),
    two("i32.le_u", I32, I32, Compare(Cond::Ls)),
    two("i32.ge_s", I32, I32, Compare(Cond::Ge)),
    two("i32.ge_u", I32, I32, Compare(Cond::Cs)),
    one("i64.eqz", I64, I32, EqualsZero),
    two("i64.eq", I64, I32, Compare(Cond::Eq)),
    two("i64.ne", I64, I32, Compare(Cond::Ne)),
    two("i64.lt_s", I64, I32, Compare(Cond::Lt)),
    two("i64.lt_u", I64, I32, Compare(Cond::Cc)),
    two("i64.gt_s", I64, I32, Compare(Cond::Gt)),
    two("i64.gt_u", I64, I32, Compare(Cond::Hi)),
    two("i64.le_s", I64, I32, Compare(Cond::Le)),
    two("i64.le_u", I64, I32, Compare(Cond::Ls)),
    two("i64.ge_s", I64, I32, Compare(Cond::Ge)),
    two("i64.ge_u", I64, I32, Compare(Cond::Cs)),
    two("f32.eq", F32, I32, CompareFloats(Relation::Equal)),
    two("f32.ne", F32, I32, CompareFloats(Relation::Unequal)),
    two("f32.lt", F32, I32, CompareFloats(Relation::Less)),
    two("f32.gt", F32, I32, CompareFloats(Relation::Greater)),
    two("f32.le", F32, I32, CompareFloats(Relation::LessEqual)),
    two("f32.ge", F32, I32, CompareFloats(Relation::GreaterEqual)),
    two("f64.eq", F64, I32, CompareFloats(Relation::Equal)),
    two("f64.ne", F64, I32, CompareFloats(Relation::Unequal)),
    two("f64.lt", F64, I32, CompareFloats(Relation::Less)),
    two("f64.gt", F64, I32, CompareFloats(Relation::Greater)),
    two("f64.le", F64, I32, CompareFloats(Relation::LessEqual)),
    two("f64.ge", F64, I32, CompareFloats(Relation::GreaterEqual)),
    one("i32.clz", I32, I32, Count(Operation::CountLeadingZeros)),
    one("i32.ctz", I32, I32, Count(Operation::CountTrailingZeros)),
    one("i32.popcnt", I32, I32, Count(Operation::PopCount)),
    two("i32.add", I32, I32, Integer(BinOp::Add)),
    two("i32.sub", I32, I32, Integer(BinOp::Sub)),
    two("i32.mul", I32, I32, Integer(BinOp::Mul)),
    two("i32.div_s", I32, I32, Integer(BinOp::DivS)),
    two("i32.div_u", I32, I32, Integer(BinOp::DivU)),
    two("i32.rem_s", I32, I32, Integer(BinOp::ModS)),
    two("i32.rem_u", I32, I32, Integer(BinOp::ModU)),
    two("i32.and", I32, I32, Integer(BinOp::And)),
    two("i32.or", I32, I32, Integer(BinOp::Or)),
    two("i32.xor", I32, I32, Integer(BinOp::Xor)),
    two("i32.shl", I32, I32, Shift(BinOp::Shl)),
    two("i32.shr_s", I32, I32, Shift(BinOp::Sar)),
    two("i32.shr_u", I32, I32, Shift(BinOp::Shr)),
    two("i32.rotl", I32, I32, Rotate { right: false }),
    two("i32.rotr", I32, I32, Rotate { right: true }),
    one("i64.clz", I64, I64, Count(Operation::CountLeadingZeros)),
    one("i64.ctz", I64, I64, Count(Operation::CountTrailingZeros)),
    one("i64.popcnt", I64, I64, Count(Operation::PopCount)),
    two("i64.add", I64, I64, Integer(BinOp::Add)),
    two("i64.sub", I64, I64, Integer(BinOp::Sub)),
    two("i64.mul", I64, I64, Integer(BinOp::Mul)),
    two("i64.div_s", I64, I64, Integer(BinOp::DivS)),
    two("i64.div_u", I64, I64, Integer(BinOp::DivU)),
    two("i64.rem_s", I64, I64, Integer(BinOp::ModS)),
    two("i64.rem_u", I64, I64, Integer(BinOp::ModU)),
    two("i64.and", I64, I64, Integer(BinOp::And)),
    two("i64.or", I64, I64, Integer(BinOp::Or)),
    two("i64.xor", I64, I64, Integer(BinOp::Xor)),
    two("i64.shl", I64, I64, Shift(BinOp::Shl)),
    two("i64.shr_s", I64, I64, Shift(BinOp::Sar)),
    two("i64.shr_u", I64, I64, Shift(BinOp::Shr)),
    two("i64.rotl", I64, I64, Rotate { right: false }),
    two("i64.rotr", I64, I64, Rotate { right: true }),
    one("f32.abs", F32, F32, Float(Operation::FloatAbs)),
    one("f32.neg", F32, F32, Float(Operation::FloatNegate)),
    one("f32.ceil", F32, F32, Round(Rounding::Up)),
    one("f32.floor", F32, F32, Round(Rounding::Down)),
    one("f32.trunc", F32, F32, Round(Rounding::TowardZero)),
    one("f32.nearest", F32, F32, Round(Rounding::NearestEven)),
    one("f32.sqrt", F32, F32, Float(Operation::FloatSqrt)),
    two("f32.add", F32, F32, Float(Operation::FloatAdd)),
    two("f32.sub", F32, F32, Float(Operation::FloatSub)),
    two("f32.mul", F32, F32, Float(Operation::FloatMul)),
    two("f32.div", F32, F32, Float(Operation::FloatDiv)),
    two("f32.min", F32, F32, Extreme { larger: false }),
    two("f32.max", F32, F32, Extreme { larger: true }),
    two("f32.copysign", F32, F32, CopySign),
    one("f64.abs", F64, F64, Float(Operation::FloatAbs)),
    one("f64.neg", F64, F64, Float(Operation::FloatNegate)),
    one("f64.ceil", F64, F64, Round(Rounding::Up)),
    one("f64.floor", F64, F64, Round(Rounding::Down)),
    one("f64.trunc", F64, F64, Round(Rounding::TowardZero)),
    one("f64.nearest", F64, F64, Round(Rounding::NearestEven)),
    one("f64.sqrt", F64, F64, Float(Operation::FloatSqrt)),
    two("f64.add", F64, F64, Float(Operation::FloatAdd)),
    two("f64.sub", F64, F64, Float(Operation::FloatSub)),
    two("f64.mul", F64, F64, Float(Operation::FloatMul)),
    two("f64.div", F64, F64, Float(Operation::FloatDiv)),
    two("f64.min", F64, F64, Extreme { larger: false }),
    two("f64.max", F64, F64, Extreme { larger: true }),
    two("f64.copysign", F64, F64, CopySign),
    one("i32.wrap_i64", I64, I32, Bits),
    one("i32.trunc_f32_s", F32, I32, ToInteger { signed: true }),
    one("i32.trunc_f32_u", F32, I32, ToInteger { signed: false }),
    one("i32.trunc_f64_s", F64, I32, ToInteger { signed: true }),
    one("i32.trunc_f64_u", F64, I32, ToInteger { signed: false }),
    one("i64.extend_i32_s", I32, I64, SignExtend(4)),
    one("i64.extend_i32_u", I32, I64, Bits),
    one("i64.trunc_f32_s", F32, I64, ToInteger { signed: true }),
    one("i64.trunc_f32_u", F32, I64, ToInteger { signed: false }),
    one("i64.trunc_f64_s", F64, I64, ToInteger { signed: true }),
    one("i64.trunc_f64_u", F64, I64, ToInteger { signed: false }),
    one("f32.convert_i32_s", I32, F32, ToFloat { signed: true }),
    one("f32.convert_i32_u", I32, F32, ToFloat { signed: false }),
    one("f32.convert_i64_s", I64, F32, ToFloat { signed: true }),
    one("f32.convert_i64_u", I64, F32, ToFloat { signed: false }),
    one("f32.demote_f64", F64, F32, Resize),
    one("f64.convert_i32_s", I32, F64, ToFloat { signed: true }),
    one("f64.convert_i32_u", I32, F64, ToFloat { signed: false }),
    one("f64.convert_i64_s", I64, F64, ToFloat { signed: true }),
    one("f64.convert_i64_u", I64, F64, ToFloat { signed: false }),
    one("f64.promote_f32", F32, F64, Resize),
    one("i32.reinterpret_f32", F32, I32, Bits),
    one("i64.reinterpret_f64", F64, I64, Bits),
    one("f32.reinterpret_i32", I32, F32, Bits),
    one("f64.reinterpret_i64", I64, F64, Bits),
    one("i32.extend8_s", I32, I32, SignExtend(1)),
    one("i32.extend16_s", I32, I32, SignExtend(2)),
    one("i64.extend8_s", I64, I64, SignExtend(1)),
    one("i64.extend16_s", I64, I64, SignExtend(2)),
    one("i64.extend32_s", I64, I64, SignExtend(4)),
];

/// The opcodes after the prefix 0xfc.
static BULK: [Row; 18] = [
    one("i32.trunc_sat_f32_s", F32, I32, ToInteger { signed: true }),
    one("i32.trunc_sat_f32_u", F32, I32, ToInteger { signed: false }),
    one("i32.trunc_sat_f64_s", F64, I32, ToInteger { signed: true }),
    one("i32.trunc_sat_f64_u", F64, I32, ToInteger { signed: false }),
    one("i64.trunc_sat_f32_s", F32, I64, ToInteger { signed: true }),
    one("i64.trunc_sat_f32_u", F32, I64, ToInteger { signed: false }),
    one("i64.trunc_sat_f64_s", F64, I64, ToInteger { signed: true }),
    one("i64.trunc_sat_f64_u", F64, I64, ToInteger { signed: false }),
    indexed("memory.init", &[I32; 3], None, (2, 1), Unmodelled),
    indexed("data.drop", &[], None, (1, 0), DropSegment),
    indexed("memory.copy", &[I32; 3], None, (2, 2), MemoryCopy),
    indexed("memory.fill", &[I32; 3], None, (1, 1), MemoryFill),
    indexed("table.init", &[I32; 3], None, (2, 0), Unmodelled),
    indexed("elem.drop", &[], None, (1, 0), DropSegment),
    indexed("table.copy", &[I32; 3], None, (2, 0), Unmodelled),
    indexed("table.grow", &[Ref, I32], Some(I32), (1, 0), Unmodelled),
    indexed("table.size", &[], Some(I32), (1, 0), Unmodelled),
    indexed("table.fill", &[I32, Ref, I32], None, (1, 0), Unmodelled),
];

/// The opcodes after the prefix 0xfd.
static VECTOR: [(u16, Row); 256] = [
    (0x00, load_vector("v128.load")),
    (0x01, load_vector("v128.load8x8_s")),
    (0x02, load_vector("v128.load8x8_u")),
    (0x03, load_vector("v128.load16x4_s")),
    (0x04, load_vector("v128.load16x4_u")),
    (0x05, load_vector("v128.load32x2_s")),
    (0x06, load_vector("v128.load32x2_u")),
    (0x07, load_vector("v128.load8_splat")),
    (0x08, load_vector("v128.load16_splat")),
    (0x09, load_vector("v128.load32_splat")),
    (0x0a, load_vector("v128.load64_splat")),
    (
        0x0b,
        row("v128.store", &[I32, V128], None, Access, Unmodelled),
    ),
    (
        0x0c,
        row("v128.const i32x4", &[], Some(V128), Words, Unmodelled),
    ),
    (
        0x0d,
        row("i8x16.shuffle", &[V128; 2], Some(V128), Lanes, Unmodelled),
    ),
    (0x0e, binary("i8x16.swizzle")),
    (0x0f, splat("i8x16.splat", I32)),
    (0x10, splat("i16x8.splat", I32)),
    (0x11, splat("i32x4.splat", I32)),
    (0x12, splat("i64x2.splat", I64)),
    (0x13, splat("f32x4.splat", F32)),
    (0x14, splat("f64x2.splat", F64)),
    (0x15, extract("i8x16.extract_lane_s", I32)),
    (0x16, extract("i8x16.extract_lane_u", I32)),
    (0x17, replace("i8x16.replace_lane", I32)),
    (0x18, extract("i16x8.extract_lane_s", I32)),
    (0x19, extract("i16x8.extract_lane_u", I32)),
    (0x1a, replace("i16x8.replace_lane", I32)),
    (0x1b, extract("i32x4.extract_lane", I32)),
    (0x1c, replace("i32x4.replace_lane", I32)),
    (0x1d, extract("i64x2.extract_lane", I64)),
    (0x1e, replace("i64x2.replace_lane", I64)),
    (0x1f, extract("f32x4.extract_lane", F32)),
    (0x20, replace("f32x4.replace_lane", F32)),
    (0x21, extract("f64x2.extract_lane", F64)),
    (0x22, replace("f64x2.replace_lane", F64)),
    (0x23, binary("i8x16.eq")),
    (0x24, binary("i8x16.ne")),
    (0x25, binary("i8x16.lt_s")),
    (0x26, binary("i8x16.lt_u")),
    (0x27, binary("i8x16.gt_s")),
    (0x28, binary("i8x16.gt_u")),
    (0x29, binary("i8x16.le_s")),
    (0x2a, binary("i8x16.le_u")),
    (0x2b, binary("i8x16.ge_s")),
    (0x2c, binary("i8x16.ge_u")),
    (0x2d, binary("i16x8.eq")),
    (0x2e, binary("i16x8.ne")),
    (0x2f, binary("i16x8.lt_s")),
    (0x30, binary("i16x8.lt_u")),
    (0x31, binary("i16x8.gt_s")),
    (0x32, binary("i16x8.gt_u")),
    (0x33, binary("i16x8.le_s")),
    (0x34, binary("i16x8.le_u")),
    (0x35, binary("i16x8.ge_s")),
    (0x36, binary("i16x8.ge_u")),
    (0x37, binary("i32x4.eq")),
    (0x38, binary("i32x4.ne")),
    (0x39, binary("i32x4.lt_s")),
    (0x3a, binary("i32x4.lt_u")),
    (0x3b, binary("i32x4.gt_s")),
    (0x3c, binary("i32x4.gt_u")),
    (0x3d, binary("i32x4.le_s")),
    (0x3e, binary("i32x4.le_u")),
    (0x3f, binary("i32x4.ge_s")),
    (0x40, binary("i32x4.ge_u")),
    (0x41, binary("f32x4.eq")),
    (0x42, binary("f32x4.ne")),
    (0x43, binary("f32x4.lt")),
    (0x44, binary("f32x4.gt")),
    (0x45, binary("f32x4.le")),
    (0x46, binary("f32x4.ge")),
    (0x47, binary("f64x2.eq")),
    (0x48, binary("f64x2.ne")),
    (0x49, binary("f64x2.lt")),
    (0x4a, binary("f64x2.gt")),
    (0x4b, binary("f64x2.le")),
    (0x4c, binary("f64x2.ge")),
    (0x4d, unary("v128.not")),
    (0x4e, binary("v128.and")),
    (0x4f, binary("v128.andnot")),
    (0x50, binary("v128.or")),
    (0x51, binary("v128.xor")),
    (0x52, ternary("v128.bitselect")),
    (0x53, summary("v128.any_true")),
    (0x54, load_lane("v128.load8_lane")),
    (0x55, load_lane("v128.load16_lane")),
    (0x56, load_lane("v128.load32_lane")),
    (0x57, load_lane("v128.load64_lane")),
    (0x58, store_lane("v128.store8_lane")),
    (0x59, store_lane("v128.store16_lane")),
    (0x5a, store_lane("v128.store32_lane")),
    (0x5b, store_lane("v128.store64_lane")),
    (0x5c, load_vector("v128.load32_zero")),
    (0x5d, load_vector("v128.load64_zero")),
    (0x5e, unary("f32x4.demote_f64x2_zero")),
    (0x5f, unary("f64x2.promote_low_f32x4")),
    (0x60, unary("i8x16.abs")),
    (0x61, unary("i8x16.neg")),
    (0x62, unary("i8x16.popcnt")),
    (0x63, summary("i8x16.all_true")),
    (0x64, summary("i8x16.bitmask")),
    (0x65, binary("i8x16.narrow_i16x8_s")),
    (0x66, binary("i8x16.narrow_i16x8_u")),
    (0x67, unary("f32x4.ceil")),
    (0x68, unary("f32x4.floor")),
    (0x69, unary("f32x4.trunc")),
    (0x6a, unary("f32x4.nearest")),
    (0x6b, shift("i8x16.shl")),
    (0x6c, shift("i8x16.shr_s")),
    (0x6d, shift("i8x16.shr_u")),
    (0x6e, binary("i8x16.add")),
    (0x6f, binary("i8x16.add_sat_s")),
    (0x70, binary("i8x16.add_sat_u")),
    (0x71, binary("i8x16.sub")),
    (0x72, binary("i8x16.sub_sat_s")),
    (0x73, binary("i8x16.sub_sat_u")),
    (0x74, unary("f64x2.ceil")),
    (0x75, unary("f64x2.floor")),
    (0x76, binary("i8x16.min_s")),
    (0x77, binary("i8x16.min_u")),
    (0x78, binary("i8x16.max_s")),
    (0x79, binary("i8x16.max_u")),
    (0x7a, unary("f64x2.trunc")),
    (0x7b, binary("i8x16.avgr_u")),
    (0x7c, unary("i16x8.extadd_pairwise_i8x16_s")),
    (0x7d, unary("i16x8.extadd_pairwise_i8x16_u")),
    (0x7e, unary("i32x4.extadd_pairwise_i16x8_s")),
    (0x7f, unary("i32x4.extadd_pairwise_i16x8_u")),
    (0x80, unary("i16x8.abs")),
    (0x81, unary("i16x8.neg")),
    (0x82, binary("i16x8.q15mulr_sat_s")),
    (0x83, summary("i16x8.all_true")),
    (0x84, summary("i16x8.bitmask")),
    (0x85, binary("i16x8.narrow_i32x4_s")),
    (0x86, binary("i16x8.narrow_i32x4_u")),
    (0x87, unary("i16x8.extend_low_i8x16_s")),
    (0x88, unary("i16x8.extend_high_i8x16_s")),
    (0x89, unary("i16x8.extend_low_i8x16_u")),
    (0x8a, unary("i16x8.extend_high_i8x16_u")),
    (0x8b, shift("i16x8.shl")),
    (0x8c, shift("i16x8.shr_s")),
    (0x8d, shift("i16x8.shr_u")),
    (0x8e, binary("i16x8.add")),
    (0x8f, binary("i16x8.add_sat_s")),
    (0x90, binary("i16x8.add_sat_u")),
    (0x91, binary("i16x8.sub")),
    (0x92, binary("i16x8.sub_sat_s")),
    (0x93, binary("i16x8.sub_sat_u")),
    (0x94, unary("f64x2.nearest")),
    (0x95, binary("i16x8.mul")),
    (0x96, binary("i16x8.min_s")),
    (0x97, binary("i16x8.min_u")),
    (0x98, binary("i16x8.max_s")),
    (0x99, binary("i16x8.max_u")),
    (0x9b, binary("i16x8.avgr_u")),
    (0x9c, binary("i16x8.extmul_low_i8x16_s")),
    (0x9d, binary("i16x8.extmul_high_i8x16_s")),
    (0x9e, binary("i16x8.extmul_low_i8x16_u")),
    (0x9f, binary("i16x8.extmul_high_i8x16_u")),
    (0xa0, unary("i32x4.abs")),
    (0xa1, unary("i32x4.neg")),
    (0xa3, summary("i32x4.all_true")),
    (0xa4, summary("i32x4.bitmask")),
    (0xa7, unary("i32x4.extend_low_i16x8_s")),
    (0xa8, unary("i32x4.extend_high_i16x8_s")),
    (0xa9, unary("i32x4.extend_low_i16x8_u")),
    (0xaa, unary("i32x4.extend_high_i16x8_u")),
    (0xab, shift("i32x4.shl")),
    (0xac, shift("i32x4.shr_s")),
    (0xad, shift("i32x4.shr_u")),
    (0xae, binary("i32x4.add")),
    (0xb1, binary("i32x4.sub")),
    (0xb5, binary("i32x4.mul")),
    (0xb6, binary("i32x4.min_s")),
    (0xb7, binary("i32x4.min_u")),
    (0xb8, binary("i32x4.max_s")),
    (0xb9, binary("i32x4.max_u")),
    (0xba, binary("i32x4.dot_i16x8_s")),
    (0xbc, binary("i32x4.extmul_low_i16x8_s")),
    (0xbd, binary("i32x4.extmul_high_i16x8_s")),
    (0xbe, binary("i32x4.extmul_low_i16x8_u")),
    (0xbf, binary("i32x4.extmul_high_i16x8_u")),
    (0xc0, unary("i64x2.abs")),
    (0xc1, unary("i64x2.neg")),
    (0xc3, summary("i64x2.all_true")),
    (0xc4, summary("i64x2.bitmask")),
    (0xc7, unary("i64x2.extend_low_i32x4_s")),
    (0xc8, unary("i64x2.extend_high_i32x4_s")),
    (0xc9, unary("i64x2.extend_low_i32x4_u")),
    (0xca, unary("i64x2.extend_high_i32x4_u")),
    (0xcb, shift("i64x2.shl")),
    (0xcc, shift("i64x2.shr_s")),
    (0xcd, shift("i64x2.shr_u")),
    (0xce, binary("i64x2.add")),
    (0xd1, binary("i64x2.sub")),
    (0xd5, binary("i64x2.mul")),
    (0xd6, binary("i64x2.eq")),
    (0xd7, binary("i64x2.ne")),
    (0xd8, binary("i64x2.lt_s")),
    (0xd9, binary("i64x2.gt_s")),
    (0xda, binary("i64x2.le_s")),
    (0xdb, binary("i64x2.ge_s")),
    (0xdc, binary("i64x2.extmul_low_i32x4_s")),
    (0xdd, binary("i64x2.extmul_high_i32x4_s")),
    (0xde, binary("i64x2.extmul_low_i32x4_u")),
    (0xdf, binary("i64x2.extmul_high_i32x4_u")),
    (0xe0, unary("f32x4.abs")),
    (0xe1, unary("f32x4.neg")),
    (0xe3, unary("f32x4.sqrt")),
    (0xe4, binary("f32x4.add")),
    (0xe5, binary("f32x4.sub")),
    (0xe6, binary("f32x4.mul")),
    (0xe7, binary("f32x4.div")),
    (0xe8, binary("f32x4.min")),
    (0xe9, binary("f32x4.max")),
    (0xea, binary("f32x4.pmin")),
    (0xeb, binary("f32x4.pmax")),
    (0xec, unary("f64x2.abs")),
    (0xed, unary("f64x2.neg")),
    (0xef, unary("f64x2.sqrt")),
    (0xf0, binary("f64x2.add")),
    (0xf1, binary("f64x2.sub")),
    (0xf2, binary("f64x2.mul")),
    (0xf3, binary("f64x2.div")),
    (0xf4, binary("f64x2.min")),
    (0xf5, binary("f64x2.max")),
    (0xf6, binary("f64x2.pmin")),
    (0xf7, binary("f64x2.pmax")),
    (0xf8, unary("i32x4.trunc_sat_f32x4_s")),
    (0xf9, unary("i32x4.trunc_sat_f32x4_u")),
    (0xfa, unary("f32x4.convert_i32x4_s")),
    (0xfb, unary("f32x4.convert_i32x4_u")),
    (0xfc, unary("i32x4.trunc_sat_f64x2_s_zero")),
    (0xfd, unary("i32x4.trunc_sat_f64x2_u_zero")),
    (0xfe, unary("f64x2.convert_low_i32x4_s")),
    (0xff, unary("f64x2.convert_low_i32x4_u")),
    (0x100, binary("i8x16.relaxed_swizzle")),
    (0x101, unary("i32x4.relaxed_trunc_f32x4_s")),
    (0x102, unary("i32x4.relaxed_trunc_f32x4_u")),
    (0x103, unary("i32x4.relaxed_trunc_f64x2_s_zero")),
    (0x104, unary("i32x4.relaxed_trunc_f64x2_u_zero")),
    (0x105, ternary("f32x4.relaxed_madd")),
    (0x106, ternary("f32x4.relaxed_nmadd")),
    (0x107, ternary("f64x2.relaxed_madd")),
    (0x108, ternary("f64x2.relaxed_nmadd")),
    (0x109, ternary("i8x16.relaxed_laneselect")),
    (0x10a, ternary("i16x8.relaxed_laneselect")),
    (0x10b, ternary("i32x4.relaxed_laneselect")),
    (0x10c, ternary("i64x2.relaxed_laneselect")),
    (0x10d, binary("f32x4.relaxed_min")),
    (0x10e, binary("f32x4.relaxed_max")),
    (0x10f, binary("f64x2.relaxed_min")),
    (0x110, binary("f64x2.relaxed_max")),
    (0x111, binary("i16x8.relaxed_q15mulr_s")),
    (0x112, binary("i16x8.relaxed_dot_i8x16_i7x16_s")),
    (0x113, ternary("i32x4.relaxed_dot_i8x16_i7x16_add_s")),
];

/// The opcodes after the prefix 0xfe.
static ATOMIC: [(u16, Row); 67] = [
    (
        0x00,
        row(
            "memory.atomic.notify",
            &[I32, I32],
            Some(I32),
            Access,
            Unmodelled,
        ),
    ),
    (
        0x01,
        row(
            "memory.atomic.wait32",
            &[I32, I32, I64],
            Some(I32),
            Access,
            Unmodelled,
        ),
    ),
    (
        0x02,
        row(
            "memory.atomic.wait64",
            &[I32, I64, I64],
            Some(I32),
            Access,
            Unmodelled,
        ),
    ),
    (0x03, row("atomic.fence", &[], None, Zero, Fence)),
    (0x10, atomic("i32.atomic.load", I32, AtomicOp::Load, 4)),
    (0x11, atomic("i64.atomic.load", I64, AtomicOp::Load, 8)),
    (0x12, atomic("i32.atomic.load8_u", I32, AtomicOp::Load, 1)),
    (0x13, atomic("i32.atomic.load16_u", I32, AtomicOp::Load, 2)),
    (0x14, atomic("i64.atomic.load8_u", I64, AtomicOp::Load, 1)),
    (0x15, atomic("i64.atomic.load16_u", I64, AtomicOp::Load, 2)),
    (0x16, atomic("i64.atomic.load32_u", I64, AtomicOp::Load, 4)),
    (0x17, atomic("i32.atomic.store", I32, AtomicOp::Store, 4)),
    (0x18, atomic("i64.atomic.store", I64, AtomicOp::Store, 8)),
    (0x19, atomic("i32.atomic.store8", I32, AtomicOp::Store, 1)),
    (0x1a, atomic("i32.atomic.store16", I32, AtomicOp::Store, 2)),
    (0x1b, atomic("i64.atomic.store8", I64, AtomicOp::Store, 1)),
    (0x1c, atomic("i64.atomic.store16", I64, AtomicOp::Store, 2)),
    (0x1d, atomic("i64.atomic.store32", I64, AtomicOp::Store, 4)),
    (0x1e, atomic("i32.atomic.rmw.add", I32, AtomicOp::Add, 4)),
    (0x1f, atomic("i64.atomic.rmw.add", I64, AtomicOp::Add, 8)),
    (0x20, atomic("i32.atomic.rmw8.add_u", I32, AtomicOp::Add, 1)),
    (
        0x21,
        atomic("i32.atomic.rmw16.add_u", I32, AtomicOp::Add, 2),
    ),
    (0x22, atomic("i64.atomic.rmw8.add_u", I64, AtomicOp::Add, 1)),
    (
        0x23,
        atomic("i64.atomic.rmw16.add_u", I64, AtomicOp::Add, 2),
    ),
    (
        0x24,
        atomic("i64.atomic.rmw32.add_u", I64, AtomicOp::Add, 4),
    ),
    (0x25, atomic("i32.atomic.rmw.sub", I32, AtomicOp::Sub, 4)),
    (0x26, atomic("i64.atomic.rmw.sub", I64, AtomicOp::Sub, 8)),
    (0x27, atomic("i32.atomic.rmw8.sub_u", I32, AtomicOp::Sub, 1)),
    (
        0x28,
        atomic("i32.atomic.rmw16.sub_u", I32, AtomicOp::Sub, 2),
    ),
    (0x29, atomic("i64.atomic.rmw8.sub_u", I64, AtomicOp::Sub, 1)),
    (
        0x2a,
        atomic("i64.atomic.rmw16.sub_u", I64, AtomicOp::Sub, 2),
    ),
    (
        0x2b,
        atomic("i64.atomic.rmw32.sub_u", I64, AtomicOp::Sub, 4),
    ),
    (0x2c, atomic("i32.atomic.rmw.and", I32, AtomicOp::And, 4)),
    (0x2d, atomic("i64.atomic.rmw.and", I64, AtomicOp::And, 8)),
    (0x2e, atomic("i32.atomic.rmw8.and_u", I32, AtomicOp::And, 1)),
    (
        0x2f,
        atomic("i32.atomic.rmw16.and_u", I32, AtomicOp::And, 2),
    ),
    (0x30, atomic("i64.atomic.rmw8.and_u", I64, AtomicOp::And, 1)),
    (
        0x31,
        atomic("i64.atomic.rmw16.and_u", I64, AtomicOp::And, 2),
    ),
    (
        0x32,
        atomic("i64.atomic.rmw32.and_u", I64, AtomicOp::And, 4),
    ),
    (0x33, atomic("i32.atomic.rmw.or", I32, AtomicOp::Or, 4)),
    (0x34, atomic("i64.atomic.rmw.or", I64, AtomicOp::Or, 8)),
    (0x35, atomic("i32.atomic.rmw8.or_u", I32, AtomicOp::Or, 1)),
    (0x36, atomic("i32.atomic.rmw16.or_u", I32, AtomicOp::Or, 2)),
    (0x37, atomic("i64.atomic.rmw8.or_u", I64, AtomicOp::Or, 1)),
    (0x38, atomic("i64.atomic.rmw16.or_u", I64, AtomicOp::Or, 2)),
    (0x39, atomic("i64.atomic.rmw32.or_u", I64, AtomicOp::Or, 4)),
    (0x3a, atomic("i32.atomic.rmw.xor", I32, AtomicOp::Xor, 4)),
    (0x3b, atomic("i64.atomic.rmw.xor", I64, AtomicOp::Xor, 8)),
    (0x3c, atomic("i32.atomic.rmw8.xor_u", I32, AtomicOp::Xor, 1)),
    (
        0x3d,
        atomic("i32.atomic.rmw16.xor_u", I32, AtomicOp::Xor, 2),
    ),
    (0x3e, atomic("i64.atomic.rmw8.xor_u", I64, AtomicOp::Xor, 1)),
    (
        0x3f,
        atomic("i64.atomic.rmw16.xor_u", I64, AtomicOp::Xor, 2),
    ),
    (
        0x40,
        atomic("i64.atomic.rmw32.xor_u", I64, AtomicOp::Xor, 4),
    ),
    (
        0x41,
        atomic("i32.atomic.rmw.xchg", I32, AtomicOp::Exchange, 4),
    ),
    (
        0x42,
        atomic("i64.atomic.rmw.xchg", I64, AtomicOp::Exchange, 8),
    ),
    (
        0x43,
        atomic("i32.atomic.rmw8.xchg_u", I32, AtomicOp::Exchange, 1),
    ),
    (
        0x44,
        atomic("i32.atomic.rmw16.xchg_u", I32, AtomicOp::Exchange, 2),
    ),
    (
        0x45,
        atomic("i64.atomic.rmw8.xchg_u", I64, AtomicOp::Exchange, 1),
    ),
    (
        0x46,
        atomic("i64.atomic.rmw16.xchg_u", I64, AtomicOp::Exchange, 2),
    ),
    (
        0x47,
        atomic("i64.atomic.rmw32.xchg_u", I64, AtomicOp::Exchange, 4),
    ),
    (
        0x48,
        atomic("i32.atomic.rmw.cmpxchg", I32, AtomicOp::CompareExchange, 4),
    ),
    (
        0x49,
        atomic("i64.atomic.rmw.cmpxchg", I64, AtomicOp::CompareExchange, 8),
    ),
    (
        0x4a,
        atomic(
            "i32.atomic.rmw8.cmpxchg_u",
            I32,
            AtomicOp::CompareExchange,
            1,
        ),
    ),
    (
        0x4b,
        atomic(
            "i32.atomic.rmw16.cmpxchg_u",
            I32,
            AtomicOp::CompareExchange,
            2,
        ),
    ),
    (
        0x4c,
        atomic(
            "i64.atomic.rmw8.cmpxchg_u",
            I64,
            AtomicOp::CompareExchange,
            1,
        ),
    ),
    (
        0x4d,
        atomic(
            "i64.atomic.rmw16.cmpxchg_u",
            I64,
            AtomicOp::CompareExchange,
            2,
        ),
    ),
    (
        0x4e,
        atomic(
            "i64.atomic.rmw32.cmpxchg_u",
            I64,
            AtomicOp::CompareExchange,
            4,
        ),
    ),
];
