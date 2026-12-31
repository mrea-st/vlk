//! Lifting of the vector-scalar and vector instructions. A vector-scalar
//! register is two doubleword slots; the first holds a scalar, and its
//! words and elements are numbered from its most significant bit, as the
//! architecture numbers them. Each operation on lanes acts on the two
//! doublewords apart.

use super::super::lanes::{selected, window};
use super::decode::{
    ElementShift, FloatArith, FloatTest, FloatUnary, Instruction, LaneOp, Logic, Op,
    ScalarOperands, VectorMemory,
};
use super::{HELD, Lifter, low, precision, sign_extend, to_double, to_single};
use vlk_arch::arch::RegisterIndex;
use vlk_arch::arch::powerpc::{condition, doublewords};
use vlk_ir::ir::{
    BinOp, Cond, Expr, FloatStatus, MachineInstruction, Operation, RegRef, Rounding, Stmt,
};
use vlk_types::types::Precision;

const SIGN: u64 = 1 << 63;

pub(super) fn first(register: u8) -> Expr {
    Expr::reg(doublewords(register).0, 64)
}

pub(super) fn second(register: u8) -> Expr {
    Expr::reg(doublewords(register).1, 64)
}

fn invert(value: Expr) -> Expr {
    Expr::bin(BinOp::Xor, value, Expr::number(u64::MAX))
}

/// `value` with its words swapped.
fn swap_words(value: Expr) -> Expr {
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shl, value.clone(), Expr::number(32)),
        Expr::bin(BinOp::Shr, value, Expr::number(32)),
    )
}

/// The constant whose every element of `bits` is one.
fn ones_per_element(bits: u8) -> u64 {
    u64::MAX / (u64::MAX >> (64 - bits))
}

fn logical(op: Logic, a: Expr, b: Expr) -> Expr {
    match op {
        Logic::And => Expr::bin(BinOp::And, a, b),
        Logic::AndComplement => Expr::bin(BinOp::And, a, invert(b)),
        Logic::Or => Expr::bin(BinOp::Or, a, b),
        Logic::OrComplement => Expr::bin(BinOp::Or, a, invert(b)),
        Logic::Xor => Expr::bin(BinOp::Xor, a, b),
        Logic::Nand => invert(Expr::bin(BinOp::And, a, b)),
        Logic::Nor => invert(Expr::bin(BinOp::Or, a, b)),
        Logic::Equivalent => invert(Expr::bin(BinOp::Xor, a, b)),
    }
}

fn lanes(op: LaneOp, bits: u8, a: Expr, b: Expr) -> Expr {
    match (op, bits) {
        (LaneOp::Add, 64) => Expr::bin(BinOp::Add, a, b),
        (LaneOp::Sub, 64) => Expr::bin(BinOp::Sub, a, b),
        _ => Expr::apply(Operation::Lanes(op, bits), vec![a, b]),
    }
}

/// Each element of `bits` of `value` shifted by the element of `count`, whose bits above
/// those that count up to the element's width are ignored.
fn shifted(shift: ElementShift, bits: u8, value: Expr, count: Expr) -> Expr {
    let ones = ones_per_element(bits);
    let count = Expr::bin(
        BinOp::And,
        count,
        Expr::number((u64::from(bits) - 1) * ones),
    );
    let whole = match shift {
        ElementShift::Left => Some(BinOp::Shl),
        ElementShift::Right => Some(BinOp::Shr),
        ElementShift::RightAlgebraic => Some(BinOp::Sar),
        ElementShift::Rotate => None,
    };
    if let Some(op) = whole.filter(|_| bits == 64) {
        return Expr::op(op, 64, value, count);
    }
    // A count below zero shifts to the right.
    let below = |by: u64| lanes(LaneOp::Sub, bits, count.clone(), Expr::number(by * ones));
    let right = || lanes(LaneOp::Sub, bits, Expr::number(0), count.clone());
    let unsigned = LaneOp::ShiftVariableUnsigned;
    match shift {
        ElementShift::Left => lanes(unsigned, bits, value, count),
        ElementShift::Right => lanes(unsigned, bits, value, right()),
        ElementShift::RightAlgebraic => lanes(LaneOp::ShiftVariableSigned, bits, value, right()),
        ElementShift::Rotate => Expr::bin(
            BinOp::Or,
            lanes(unsigned, bits, value.clone(), count.clone()),
            lanes(unsigned, bits, value, below(bits.into())),
        ),
    }
}

/// Each element of `bits` of `value` rotated left by the lowest bits of that of `control`,
/// under a mask from the bit the third byte of `control` numbers through that of the second,
/// numbered from the most significant and wrapping around; under zeros, or `under`.
fn rotated_under_mask(bits: u8, value: Expr, control: &Expr, under: Option<Expr>) -> Expr {
    let ones = |by: u64| Expr::number(by * ones_per_element(bits));
    let byte = |index: u64| Expr::bin(BinOp::Shr, control.clone(), Expr::number(8 * index));
    let subtract = |a, b| lanes(LaneOp::Sub, bits, a, b);
    let (start, end) = (|| byte(2), byte(1));
    // As many ones as the mask has, at the top, then moved to its start.
    let unset = subtract(subtract(start(), end), ones(1));
    let top = shifted(ElementShift::Left, bits, Expr::number(u64::MAX), unset);
    let back = subtract(Expr::number(0), start());
    let mask = shifted(ElementShift::Rotate, bits, top, back);
    let rotated = shifted(ElementShift::Rotate, bits, value, control.clone());
    match under {
        None => Expr::bin(BinOp::And, rotated, mask),
        Some(under) => selected(mask, rotated, under),
    }
}

/// Both doublewords of a register shifted as one value, by the count of bits that `counted`
/// leaves of `count`.
pub(super) fn shifted_whole(
    right: bool,
    counted: u64,
    (first, second): (Expr, Expr),
    count: Expr,
) -> (Expr, Expr) {
    let masked = |mask| Expr::bin(BinOp::And, count.clone(), Expr::number(mask));
    let by = || masked(counted & 63);
    let (away, back) = if right {
        (BinOp::Shr, BinOp::Shl)
    } else {
        (BinOp::Shl, BinOp::Shr)
    };
    let (from, into) = if right {
        (first, second)
    } else {
        (second, first)
    };
    // Shifted back in two steps, as a count of zero moves nothing.
    let moved = Expr::bin(
        back,
        Expr::bin(back, from.clone(), Expr::number(1)),
        Expr::bin(BinOp::Xor, by(), Expr::number(63)),
    );
    let mut from = Expr::bin(away, from, by());
    let mut into = Expr::bin(BinOp::Or, Expr::bin(away, into, by()), moved);
    if counted & 64 != 0 {
        let past = |then, els| Expr::select(Cond::Ne, 64, masked(64), Expr::number(0), then, els);
        into = past(from.clone(), into);
        from = past(Expr::number(0), from);
    }
    if right { (from, into) } else { (into, from) }
}

impl Lifter<'_> {
    /// The first doubleword of a vector-scalar register as a scalar float.
    fn scalar(&self, register: u8, single: bool) -> Expr {
        match (single, register < 32) {
            (false, _) => first(register),
            (true, true) => self.single(register),
            (true, false) => to_single(first(register)),
        }
    }

    fn write_scalar(&mut self, register: u8, value: Expr, single: bool) {
        if !single {
            self.assign(doublewords(register).0, value);
        } else if register < 32 {
            self.write_single(register, value);
        } else {
            self.assign(doublewords(register).0, to_double(value));
        }
    }

    /// Writes both doublewords of a register, each computed from the
    /// registers as they were before.
    pub(super) fn write_vector(&mut self, register: u8, high: Expr, low: Expr) {
        let (first_slot, second_slot) = doublewords(register);
        let reads = |value: &Expr, slot: RegisterIndex| {
            let mut read = rustc_hash::FxHashSet::default();
            vlk_ir::ir::visit::collect_reads(value, &mut read);
            read.contains(&slot)
        };
        if !reads(&low, first_slot) {
            self.assign(first_slot, high);
            self.assign(second_slot, low);
        } else if !reads(&high, second_slot) {
            self.assign(second_slot, low);
            self.assign(first_slot, high);
        } else {
            let high = self.hold(high);
            self.assign(second_slot, low);
            self.assign(first_slot, high);
        }
    }

    pub(super) fn big(&self) -> bool {
        self.image.byte_order() == Some(object::Endianness::Big)
    }

    pub(super) fn store(&mut self, addr: Expr, value: Expr, width: u8) {
        self.out.stmts.push(Stmt::store(addr, value, width));
    }

    fn vector_memory(&mut self, instruction: &Instruction) {
        let xt = instruction.xt();
        let (first_slot, second_slot) = doublewords(xt);
        let addr = match instruction.op {
            Op::VectorLoad(VectorMemory::Quadword) | Op::VectorStore(VectorMemory::Quadword) => {
                self.address(instruction.ra(), instruction.displacement())
            }
            Op::VectorLoad(VectorMemory::Aligned) | Op::VectorStore(VectorMemory::Aligned) => {
                Expr::bin(
                    BinOp::And,
                    self.indexed_address(instruction.ra(), instruction.rb()),
                    Expr::number(!15),
                )
            }
            _ => self.indexed_address(instruction.ra(), instruction.rb()),
        };
        let next = self.fit(Expr::bin(BinOp::Add, addr.clone(), Expr::number(8)));
        let load = |addr: &Expr, width, signed| Expr::Load {
            addr: Box::new(addr.clone()),
            width,
            signed,
        };
        // In little-endian memory a doubleword's first word is its low one.
        let words = !self.big();
        // The first doubleword of a register is its most significant.
        let (first_at, second_at) = if self.big() {
            (&addr, &next)
        } else {
            (&next, &addr)
        };
        match instruction.op {
            Op::VectorLoad(memory) => match memory {
                VectorMemory::Aligned | VectorMemory::Quadword => {
                    self.assign(first_slot, load(first_at, 8, false));
                    self.assign(second_slot, load(second_at, 8, false));
                }
                VectorMemory::Double => self.assign(first_slot, load(&addr, 8, false)),
                VectorMemory::Word { signed } => self.assign(first_slot, load(&addr, 4, signed)),
                VectorMemory::Single => self.write_scalar(xt, load(&addr, 4, false), true),
                VectorMemory::Doublewords | VectorMemory::Words => {
                    self.assign(first_slot, load(&addr, 8, false));
                    self.assign(second_slot, load(&next, 8, false));
                    if memory == VectorMemory::Words && words {
                        for slot in [first_slot, second_slot] {
                            self.assign(slot, swap_words(Expr::reg(slot, 64)));
                        }
                    }
                }
                VectorMemory::SplatDouble => {
                    self.assign(first_slot, load(&addr, 8, false));
                    self.assign(second_slot, Expr::reg(first_slot, 64));
                }
            },
            Op::VectorStore(memory) => match memory {
                VectorMemory::Aligned | VectorMemory::Quadword => {
                    self.store(first_at.clone(), first(xt), 8);
                    self.store(second_at.clone(), second(xt), 8);
                }
                VectorMemory::Double => self.store(addr, first(xt), 8),
                VectorMemory::Word { .. } => self.store(addr, low(first(xt)), 4),
                VectorMemory::Single => {
                    let value = self.scalar(xt, true);
                    self.store(addr, value, 4);
                }
                VectorMemory::Doublewords | VectorMemory::Words | VectorMemory::SplatDouble => {
                    let swap = |value| {
                        if memory == VectorMemory::Words && words {
                            swap_words(value)
                        } else {
                            value
                        }
                    };
                    self.store(addr, swap(first(xt)), 8);
                    self.store(next, swap(second(xt)), 8);
                }
            },
            _ => unreachable!("{:?} of vector memory", instruction.op),
        }
    }

    /// The product of the first two added to the third, rounded once. Where the instruction
    /// negates, a NaN keeps its sign.
    pub(super) fn fused(&self, op: FloatArith, precision: Precision, operands: [Expr; 3]) -> Expr {
        use FloatArith::{MultiplySubtract, NegativeMultiplyAdd, NegativeMultiplySubtract};
        let negate = |value| Expr::apply(Operation::FloatNegateNumber(precision), vec![value]);
        let [a, b, mut addend] = operands;
        if matches!(op, MultiplySubtract | NegativeMultiplySubtract) {
            addend = negate(addend);
        }
        let operation = self.out.rounded(Operation::FloatMulAdd(precision));
        let sum = Expr::apply(operation, vec![a, b, addend]);
        if matches!(op, NegativeMultiplyAdd | NegativeMultiplySubtract) {
            negate(sum)
        } else {
            sum
        }
    }

    pub(super) fn float_op(&mut self, instruction: &Instruction, pc: u64) {
        let ScalarOperands {
            target,
            a,
            b,
            multiplier,
            addend,
        } = instruction.scalar_operands();
        let p = Precision::Double;
        match instruction.op {
            Op::Float { op, single } => {
                let p = precision(single);
                let operand = |register| self.scalar(register, single);
                let apply = |op, args| Expr::apply(self.out.rounded(op), args);
                let value = match op {
                    FloatArith::Add => apply(Operation::FloatAdd(p), vec![operand(a), operand(b)]),
                    FloatArith::Subtract => {
                        apply(Operation::FloatSub(p), vec![operand(a), operand(b)])
                    }
                    FloatArith::Multiply => apply(
                        Operation::FloatMul(p),
                        vec![operand(a), operand(multiplier)],
                    ),
                    FloatArith::Divide => {
                        apply(Operation::FloatDiv(p), vec![operand(a), operand(b)])
                    }
                    FloatArith::SquareRoot => apply(Operation::FloatSqrt(p), vec![operand(b)]),
                    FloatArith::MultiplyAdd
                    | FloatArith::MultiplySubtract
                    | FloatArith::NegativeMultiplyAdd
                    | FloatArith::NegativeMultiplySubtract => {
                        let operands = [a, multiplier, addend].map(operand);
                        self.fused(op, p, operands)
                    }
                    FloatArith::Select => {
                        let positive = apply(
                            Operation::FloatLessEqual(Precision::Double),
                            vec![Expr::number(0), first(a)],
                        );
                        Expr::select(
                            Cond::Ne,
                            64,
                            positive,
                            Expr::number(0),
                            first(multiplier),
                            first(b),
                        )
                    }
                    FloatArith::Reciprocal | FloatArith::ReciprocalSquareRoot => {
                        self.unsupported(instruction, pc, vec![doublewords(target).0]);
                        return;
                    }
                };
                self.write_scalar(target, value, single);
            }
            Op::FloatUnary(FloatUnary::RoundToSingle) => {
                let value = match self.scalar(b, true) {
                    Expr::Apply { op, args } => Expr::apply(self.out.rounded(op), args.into_vec()),
                    kept => kept,
                };
                self.write_scalar(target, value, true);
            }
            Op::FloatUnary(op) => {
                let value = first(b);
                let value = match op {
                    FloatUnary::Move | FloatUnary::RoundToSingle => value,
                    FloatUnary::Negate => Expr::apply(Operation::FloatNegate(p), vec![value]),
                    FloatUnary::Absolute => Expr::apply(Operation::FloatAbs(p), vec![value]),
                    FloatUnary::NegativeAbsolute => Expr::apply(
                        Operation::FloatNegate(p),
                        vec![Expr::apply(Operation::FloatAbs(p), vec![value])],
                    ),
                    FloatUnary::Round(rounding) => {
                        Expr::apply(Operation::FloatRound(p, rounding), vec![value])
                    }
                };
                self.write_scalar(target, value, false);
            }
            Op::VectorScalarWord { to_word: true } => {
                // The second word takes the single too.
                let single = self.hold(to_single(first(b)));
                let both = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::Shl, single.clone(), Expr::number(32)),
                    single,
                );
                self.write_scalar(target, both, false);
            }
            Op::VectorScalarWord { to_word: false } => {
                let single = Expr::bin(BinOp::Shr, first(b), Expr::number(32));
                self.write_scalar(target, to_double(single), false);
            }
            Op::CopySign => {
                let value = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, first(a), Expr::number(SIGN)),
                    Expr::bin(BinOp::And, first(b), Expr::number(!SIGN)),
                );
                self.write_scalar(target, value, false);
            }
            Op::QuadAdd => {
                let (xt, xa, xb) = (instruction.xt(), instruction.xa(), instruction.xb());
                // The operation rounds to nearest alone.
                if self.out.current_rounding() != Rounding::NearestEven {
                    let (high, low) = doublewords(xt);
                    self.unsupported(instruction, pc, vec![high, low]);
                    return;
                }
                let half = |high| {
                    let operands = vec![second(xa), first(xa), second(xb), first(xb)];
                    Expr::apply(Operation::QuadAdd { high }, operands)
                };
                self.write_vector(xt, half(true), half(false));
            }
            Op::FloatToInteger {
                double,
                toward_zero,
                unsigned,
            } => {
                let value = Expr::apply(
                    Operation::FloatToInt {
                        signed: !unsigned,
                        bits: if double { 64 } else { 32 },
                        from: p,
                        invalid: vlk_ir::ir::Unrepresentable::saturating(vlk_ir::ir::Limit::Least),
                        rounding: if toward_zero {
                            Rounding::TowardZero
                        } else {
                            self.out.current_rounding()
                        },
                    },
                    vec![first(b)],
                );
                self.write_scalar(target, value, false);
            }
            Op::IntegerToFloat { unsigned, single } => {
                let value = Expr::apply(
                    self.out.rounded(Operation::IntToFloat {
                        signed: !unsigned,
                        bits: 64,
                        to: precision(single),
                    }),
                    vec![first(b)],
                );
                self.write_scalar(target, value, single);
            }
            Op::FloatCompare { .. } => {
                let field = instruction.field_written() * 4;
                let test = |operation, x, y| Expr::apply(operation, vec![first(x), first(y)]);
                self.set_bit(field, test(Operation::FloatLess(p), a, b));
                self.set_bit(field + 1, test(Operation::FloatLess(p), b, a));
                self.set_bit(field + 2, test(Operation::FloatEqual(p), a, b));
                self.set_bit(field + 3, test(Operation::FloatUnordered(p), a, b));
            }
            Op::MoveFromFloatStatus => {
                let output = RegRef {
                    index: HELD[0],
                    width: 64,
                };
                self.status(FloatStatus::Read, Vec::new(), vec![output]);
                self.write_float(instruction.rt(), Expr::reg(output.index, 64));
            }
            Op::MoveToFloatStatus => {
                let fields = instruction.float_status_mask();
                let value = first(instruction.rb());
                self.status(FloatStatus::Fields(fields), vec![value], Vec::new());
            }
            Op::MoveToFloatStatusImmediate => {
                let below = 7 - instruction.field_written();
                let value = u64::from(instruction.word >> 12 & 15) << (4 * below);
                let status = FloatStatus::Fields(1 << below);
                self.status(status, vec![Expr::number(value)], Vec::new());
            }
            Op::MoveToFloatStatusBit { set } => {
                let bit = instruction.rt();
                self.status(FloatStatus::Bit { bit, set }, Vec::new(), Vec::new());
            }
            _ => unreachable!("{:?} of float registers", instruction.op),
        }
        if instruction.record() {
            // A recording float instruction copies exception bits of the
            // status register into cr1, which is not followed.
            self.unsupported(instruction, pc, (4..8).map(condition).collect());
        }
    }

    fn status(&mut self, status: FloatStatus, inputs: Vec<Expr>, outputs: Vec<RegRef>) {
        let instruction = MachineInstruction::PowerPcFloatStatus(status);
        let stmt = Stmt::machine(instruction, inputs, outputs);
        self.out.stmts.push(stmt);
    }

    fn vector_whole(&mut self, instruction: &Instruction) {
        let (xt, xa, xb) = (instruction.xt(), instruction.xa(), instruction.xb());
        let (high, low) = match instruction.op {
            Op::VectorLogical(op) => (
                logical(op, first(xa), first(xb)),
                logical(op, second(xa), second(xb)),
            ),
            Op::VectorFloat(
                op @ (FloatArith::MultiplyAdd
                | FloatArith::MultiplySubtract
                | FloatArith::NegativeMultiplyAdd
                | FloatArith::NegativeMultiplySubtract),
            ) => {
                let ScalarOperands {
                    a,
                    multiplier,
                    addend,
                    ..
                } = instruction.scalar_operands();
                let fused = |half: fn(u8) -> Expr| {
                    self.fused(op, Precision::Double, [a, multiplier, addend].map(half))
                };
                (fused(first), fused(second))
            }
            Op::VectorFloat(op) if let Some(operation) = on_floats(op, Precision::Double) => {
                let operation = self.out.rounded(operation);
                (
                    Expr::apply(operation, vec![first(xa), first(xb)]),
                    Expr::apply(operation, vec![second(xa), second(xb)]),
                )
            }
            Op::VectorFloatCompare { test, record } => {
                let p = Precision::Double;
                let mask = |a: Expr, b: Expr| {
                    let holds = match test {
                        FloatTest::Equal => Expr::apply(Operation::FloatEqual(p), vec![a, b]),
                        FloatTest::Greater => Expr::apply(Operation::FloatLess(p), vec![b, a]),
                        FloatTest::GreaterEqual => {
                            Expr::apply(Operation::FloatLessEqual(p), vec![b, a])
                        }
                    };
                    Expr::bin(BinOp::Sub, Expr::number(0), holds)
                };
                self.write_vector(xt, mask(first(xa), first(xb)), mask(second(xa), second(xb)));
                if record {
                    let bit = |op, value: Expr| {
                        Expr::bin(BinOp::And, Expr::bin(op, first(xt), value), Expr::number(1))
                    };
                    self.set_bit(24, bit(BinOp::And, second(xt)));
                    self.set_bit(25, Expr::number(0));
                    self.set_bit(
                        26,
                        Expr::bin(BinOp::Xor, bit(BinOp::Or, second(xt)), Expr::number(1)),
                    );
                    self.set_bit(27, Expr::number(0));
                }
                return;
            }
            Op::VectorFromInteger { unsigned, words } => {
                let convert = |value: Expr| {
                    let value = if words {
                        Expr::bin(BinOp::Shr, value, Expr::number(32))
                    } else {
                        value
                    };
                    Expr::apply(
                        self.out.rounded(Operation::IntToFloat {
                            signed: !unsigned,
                            bits: if words { 32 } else { 64 },
                            to: Precision::Double,
                        }),
                        vec![value],
                    )
                };
                (convert(first(xb)), convert(second(xb)))
            }
            Op::VectorShiftWords | Op::VectorShiftBytes => {
                let parts = [second(xb), first(xb), second(xa), first(xa)];
                let part = if instruction.op == Op::VectorShiftWords {
                    32
                } else {
                    8
                };
                let start = 128 - part * u64::from(instruction.element());
                (window(&parts, start + 64), window(&parts, start))
            }
            Op::VectorShiftWhole { right, bytes } => {
                let counted = if bytes { 0x78 } else { 7 };
                shifted_whole(right, counted, (first(xa), second(xa)), second(xb))
            }
            Op::VectorShift { shift, bits } => (
                shifted(shift, bits, first(xa), first(xb)),
                shifted(shift, bits, second(xa), second(xb)),
            ),
            Op::VectorShiftVariable { right } => {
                let bytes = |value: Expr, beside, count: Expr| {
                    let count = Expr::bin(BinOp::And, count, Expr::number(7 * ones_per_element(8)));
                    let less = lanes(
                        LaneOp::Sub,
                        8,
                        count.clone(),
                        Expr::number(8 * ones_per_element(8)),
                    );
                    let (own, other) = if right {
                        let negative = |count| lanes(LaneOp::Sub, 8, Expr::number(0), count);
                        (negative(count), negative(less))
                    } else {
                        (count, less)
                    };
                    let shift = |value, by| lanes(LaneOp::ShiftVariableUnsigned, 8, value, by);
                    Expr::bin(BinOp::Or, shift(value, own), shift(beside, other))
                };
                // The bytes after those of the register, or before them, are zeros.
                let beside = if right {
                    [second(xa), first(xa), Expr::number(0)]
                } else {
                    [Expr::number(0), second(xa), first(xa)]
                };
                let start = if right { 8 } else { 56 };
                (
                    bytes(first(xa), window(&beside, start + 64), first(xb)),
                    bytes(second(xa), window(&beside, start), second(xb)),
                )
            }
            Op::VectorRotateMask { insert, bits } => {
                let rotated = |half: fn(u8) -> Expr| {
                    rotated_under_mask(bits, half(xa), &half(xb), insert.then(|| half(xt)))
                };
                (rotated(first), rotated(second))
            }
            Op::VectorPermuteDoublewords => {
                let choice = instruction.element();
                let pick = |register, second_one| {
                    if second_one {
                        second(register)
                    } else {
                        first(register)
                    }
                };
                (pick(xa, choice & 2 != 0), pick(xb, choice & 1 != 0))
            }
            Op::VectorMergeWords { low } => {
                let (a, b) = if low {
                    (second(xa), second(xb))
                } else {
                    (first(xa), first(xb))
                };
                (
                    Expr::apply(Operation::InterleaveHigh(32), vec![b.clone(), a.clone()]),
                    Expr::apply(Operation::InterleaveLow(32), vec![b, a]),
                )
            }
            Op::VectorSplat { bits } => {
                let at = u32::from(instruction.element()) * u32::from(bits);
                let source = if at < 64 { first(xb) } else { second(xb) };
                let element = Expr::bin(
                    BinOp::Shr,
                    Expr::bin(BinOp::Shl, source, Expr::number(u64::from(at % 64))),
                    Expr::number(u64::from(64 - bits)),
                );
                let value = self.hold(Expr::bin(
                    BinOp::Mul,
                    element,
                    Expr::number(ones_per_element(bits)),
                ));
                (value.clone(), value)
            }
            Op::VectorSplatImmediate { bits } => {
                let immediate = i64::from(i8::from_ne_bytes([instruction.ra() << 3]) >> 3) as u64;
                let value = (immediate & (u64::MAX >> (64 - bits))) * ones_per_element(bits);
                (Expr::number(value), Expr::number(value))
            }
            Op::VectorLanes { op, bits } => (
                lanes(op, bits, first(xa), first(xb)),
                lanes(op, bits, second(xa), second(xb)),
            ),
            Op::VectorPermute => {
                let choices = 32 + instruction.rc();
                // The bytes are numbered from the most significant of the
                // first source.
                let pick = |half: Expr| {
                    Expr::apply(
                        Operation::Permute { bits: 8, tables: 4 },
                        vec![invert(half), second(xb), first(xb), second(xa), first(xa)],
                    )
                };
                (pick(first(choices)), pick(second(choices)))
            }
            Op::VectorPack { from } => (
                Expr::apply(Operation::Narrow(from), vec![second(xa), first(xa)]),
                Expr::apply(Operation::Narrow(from), vec![second(xb), first(xb)]),
            ),
            _ => unreachable!("{:?} on whole registers", instruction.op),
        };
        self.write_vector(xt, high, low);
    }

    /// The vector-scalar and vector instructions, the moves between them
    /// and the general registers, and the population counts.
    pub(super) fn vector_op(&mut self, instruction: &Instruction) {
        let (rs, ra) = (instruction.rt(), instruction.ra());
        match instruction.op {
            Op::VectorLoad(_) | Op::VectorStore(_) => self.vector_memory(instruction),
            Op::FloatLoadWord { signed } => {
                let addr = self.indexed_address(ra, instruction.rb());
                let value = Expr::Load {
                    addr: Box::new(addr),
                    width: 4,
                    signed,
                };
                self.assign(doublewords(rs).0, value);
            }
            Op::MoveFromVector { word } => {
                let value = first(instruction.xt());
                self.write(ra, if word { low(value) } else { value });
            }
            Op::MoveToVector { bytes, signed } => {
                let value = match (bytes, signed) {
                    (8, _) => self.operand(ra),
                    (_, true) => sign_extend(Self::word(ra), 4),
                    _ => Self::word(ra),
                };
                self.assign(doublewords(instruction.xt()).0, value);
            }
            Op::PopCount { bytes } => {
                let count = |bits, value| Expr::apply(Operation::PopCount(bits), vec![value]);
                let value = match bytes {
                    1 => Expr::apply(
                        Operation::Lanes(LaneOp::PopCount, 8),
                        vec![self.operand(rs), Expr::number(0)],
                    ),
                    4 if self.wide => {
                        let high = self.hold(count(
                            32,
                            Expr::bin(BinOp::Shr, self.operand(rs), Expr::number(32)),
                        ));
                        Expr::bin(
                            BinOp::Or,
                            Expr::bin(BinOp::Shl, high, Expr::number(32)),
                            count(32, self.operand(rs)),
                        )
                    }
                    4 => count(32, Self::word(rs)),
                    _ => count(64, self.operand(rs)),
                };
                self.write(ra, value);
            }
            _ => self.vector_whole(instruction),
        }
    }
}

/// The operation on two floats, where it is no fused one.
pub(super) fn on_floats(op: FloatArith, p: Precision) -> Option<Operation> {
    Some(match op {
        FloatArith::Add => Operation::FloatAdd(p),
        FloatArith::Subtract => Operation::FloatSub(p),
        FloatArith::Multiply => Operation::FloatMul(p),
        FloatArith::Divide => Operation::FloatDiv(p),
        _ => return None,
    })
}
