//! Lifting of the vector-scalar and vector instructions. A vector-scalar
//! register is two doubleword slots; the first holds a scalar, and its
//! words and elements are numbered from its most significant bit, as the
//! architecture numbers them. Each operation on lanes acts on the two
//! doublewords apart.

use super::decode::{
    FloatArith, FloatTest, FloatUnary, Instruction, LaneOp, Logic, Op, ScalarOperands, VectorMemory,
};
use super::{Lifter, apply, low, precision, sign_extend, to_double, to_single};
use vlk_arch::arch::powerpc::{F0, condition, doublewords};
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, Stmt};
use vlk_types::types::Precision;

const SIGN: u64 = 1 << 63;

fn first(register: u8) -> Expr {
    Expr::reg(doublewords(register).0, 64)
}

fn second(register: u8) -> Expr {
    Expr::reg(doublewords(register).1, 64)
}

fn invert(value: Expr) -> Expr {
    Expr::bin(BinOp::Xor, value, Expr::constant(u64::MAX))
}

/// `value` with its words swapped.
fn swap_words(value: Expr) -> Expr {
    Expr::bin(
        BinOp::Or,
        Expr::bin(BinOp::Shl, value.clone(), Expr::constant(32)),
        Expr::bin(BinOp::Shr, value, Expr::constant(32)),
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
        _ => apply(Operation::Lanes(op, bits), vec![a, b]),
    }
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
    fn write_vector(&mut self, register: u8, high: Expr, low: Expr) {
        let (first_slot, second_slot) = doublewords(register);
        let reads = |value: &Expr, slot: u16| {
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

    fn big(&self) -> bool {
        self.image.byte_order() == Some(object::Endianness::Big)
    }

    fn store(&mut self, addr: Expr, value: Expr, width: u8) {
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
                    Expr::constant(!15),
                )
            }
            _ => self.indexed_address(instruction.ra(), instruction.rb()),
        };
        let next = self.fit(Expr::bin(BinOp::Add, addr.clone(), Expr::constant(8)));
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
                        let negate = |value| apply(Operation::FloatNegate(p), vec![value]);
                        let addend = match op {
                            FloatArith::MultiplySubtract | FloatArith::NegativeMultiplySubtract => {
                                negate(operand(addend))
                            }
                            _ => operand(addend),
                        };
                        let fused = apply(
                            Operation::FloatMulAdd(p),
                            vec![operand(a), operand(multiplier), addend],
                        );
                        match op {
                            FloatArith::NegativeMultiplyAdd
                            | FloatArith::NegativeMultiplySubtract => negate(fused),
                            _ => fused,
                        }
                    }
                    FloatArith::Select => {
                        let positive = apply(
                            Operation::FloatLessEqual(Precision::Double),
                            vec![Expr::constant(0), first(a)],
                        );
                        Expr::Select {
                            cond: Cond::Ne,
                            lhs: Box::new(positive),
                            rhs: Box::new(Expr::constant(0)),
                            then: Box::new(first(multiplier)),
                            els: Box::new(first(b)),
                        }
                    }
                    FloatArith::Reciprocal | FloatArith::ReciprocalSquareRoot => {
                        self.unsupported(instruction, pc, vec![doublewords(target).0]);
                        return;
                    }
                };
                self.write_scalar(target, value, single);
            }
            Op::FloatUnary(FloatUnary::RoundToSingle) => {
                let value = self.scalar(b, true);
                self.write_scalar(target, value, true);
            }
            Op::FloatUnary(op) => {
                let value = first(b);
                let value = match op {
                    FloatUnary::Move | FloatUnary::RoundToSingle => value,
                    FloatUnary::Negate => apply(Operation::FloatNegate(p), vec![value]),
                    FloatUnary::Absolute => apply(Operation::FloatAbs(p), vec![value]),
                    FloatUnary::NegativeAbsolute => apply(
                        Operation::FloatNegate(p),
                        vec![apply(Operation::FloatAbs(p), vec![value])],
                    ),
                    FloatUnary::Round(rounding) => {
                        apply(Operation::FloatRound(p, rounding), vec![value])
                    }
                };
                self.write_scalar(target, value, false);
            }
            Op::VectorScalarWord { to_word: true } => {
                // The second word takes the single too.
                let single = self.hold(to_single(first(b)));
                let both = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::Shl, single.clone(), Expr::constant(32)),
                    single,
                );
                self.write_scalar(target, both, false);
            }
            Op::VectorScalarWord { to_word: false } => {
                let single = Expr::bin(BinOp::Shr, first(b), Expr::constant(32));
                self.write_scalar(target, to_double(single), false);
            }
            Op::VectorScalarCopySign => {
                let value = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, first(a), Expr::constant(SIGN)),
                    Expr::bin(BinOp::And, first(b), Expr::constant(!SIGN)),
                );
                self.write_scalar(target, value, false);
            }
            Op::FloatToInteger {
                double,
                toward_zero,
                unsigned,
            } => {
                let value = apply(
                    Operation::FloatToInt {
                        signed: !unsigned,
                        bits: if double { 64 } else { 32 },
                        from: p,
                        invalid: vlk_ir::ir::Unrepresentable::saturating(vlk_ir::ir::Limit::Least),
                        rounding: if toward_zero {
                            vlk_ir::ir::Rounding::TowardZero
                        } else {
                            vlk_ir::ir::Rounding::NearestEven
                        },
                    },
                    vec![first(b)],
                );
                self.write_scalar(target, value, false);
            }
            Op::IntegerToFloat { unsigned, single } => {
                let value = apply(
                    Operation::IntToFloat {
                        signed: !unsigned,
                        bits: 64,
                        to: precision(single),
                    },
                    vec![first(b)],
                );
                self.write_scalar(target, value, single);
            }
            Op::FloatCompare { .. } => {
                let field = instruction.field_written() * 4;
                let test = |operation, x, y| apply(operation, vec![first(x), first(y)]);
                self.set_bit(field, test(Operation::FloatLess(p), a, b));
                self.set_bit(field + 1, test(Operation::FloatLess(p), b, a));
                self.set_bit(field + 2, test(Operation::FloatEqual(p), a, b));
                self.set_bit(field + 3, test(Operation::FloatUnordered(p), a, b));
            }
            _ => {
                let writes = match instruction.op {
                    Op::MoveFromFloatStatus => vec![F0 + u16::from(instruction.rt())],
                    _ => Vec::new(),
                };
                self.unsupported(instruction, pc, writes);
                return;
            }
        }
        if instruction.record() {
            // A recording float instruction copies exception bits of the
            // status register into cr1, which is not followed.
            self.unsupported(instruction, pc, (4..8).map(condition).collect());
        }
    }

    fn vector_whole(&mut self, instruction: &Instruction) {
        let (xt, xa, xb) = (instruction.xt(), instruction.xa(), instruction.xb());
        let (high, low) = match instruction.op {
            Op::VectorLogical(op) => (
                logical(op, first(xa), first(xb)),
                logical(op, second(xa), second(xb)),
            ),
            Op::VectorFloat(op) => {
                let operation = match op {
                    FloatArith::Add => Operation::FloatAdd(Precision::Double),
                    FloatArith::Subtract => Operation::FloatSub(Precision::Double),
                    FloatArith::Multiply => Operation::FloatMul(Precision::Double),
                    _ => Operation::FloatDiv(Precision::Double),
                };
                (
                    apply(operation, vec![first(xa), first(xb)]),
                    apply(operation, vec![second(xa), second(xb)]),
                )
            }
            Op::VectorFloatCompare { test, record } => {
                let p = Precision::Double;
                let mask = |a: Expr, b: Expr| {
                    let holds = match test {
                        FloatTest::Equal => apply(Operation::FloatEqual(p), vec![a, b]),
                        FloatTest::Greater => apply(Operation::FloatLess(p), vec![b, a]),
                        FloatTest::GreaterEqual => apply(Operation::FloatLessEqual(p), vec![b, a]),
                    };
                    Expr::bin(BinOp::Sub, Expr::constant(0), holds)
                };
                self.write_vector(xt, mask(first(xa), first(xb)), mask(second(xa), second(xb)));
                if record {
                    let bit = |op, value: Expr| {
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(op, first(xt), value),
                            Expr::constant(1),
                        )
                    };
                    self.set_bit(24, bit(BinOp::And, second(xt)));
                    self.set_bit(25, Expr::constant(0));
                    self.set_bit(
                        26,
                        Expr::bin(BinOp::Xor, bit(BinOp::Or, second(xt)), Expr::constant(1)),
                    );
                    self.set_bit(27, Expr::constant(0));
                }
                return;
            }
            Op::VectorFromInteger { unsigned, words } => {
                let convert = |value: Expr| {
                    let value = if words {
                        Expr::bin(BinOp::Shr, value, Expr::constant(32))
                    } else {
                        value
                    };
                    apply(
                        Operation::IntToFloat {
                            signed: !unsigned,
                            bits: if words { 32 } else { 64 },
                            to: Precision::Double,
                        },
                        vec![value],
                    )
                };
                (convert(first(xb)), convert(second(xb)))
            }
            Op::VectorShiftWords => {
                let words = [first(xa), second(xa), first(xb), second(xb)];
                let start = usize::from(instruction.element());
                let from = |start: usize| {
                    if start.is_multiple_of(2) {
                        return words[start / 2].clone();
                    }
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::Shl, words[start / 2].clone(), Expr::constant(32)),
                        Expr::bin(BinOp::Shr, words[start / 2 + 1].clone(), Expr::constant(32)),
                    )
                };
                (from(start), from(start + 2))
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
                    apply(Operation::InterleaveHigh(32), vec![b.clone(), a.clone()]),
                    apply(Operation::InterleaveLow(32), vec![b, a]),
                )
            }
            Op::VectorSplat { bits } => {
                let at = u32::from(instruction.element()) * u32::from(bits);
                let source = if at < 64 { first(xb) } else { second(xb) };
                let element = Expr::bin(
                    BinOp::Shr,
                    Expr::bin(BinOp::Shl, source, Expr::constant(u64::from(at % 64))),
                    Expr::constant(u64::from(64 - bits)),
                );
                let value = self.hold(Expr::bin(
                    BinOp::Mul,
                    element,
                    Expr::constant(ones_per_element(bits)),
                ));
                (value.clone(), value)
            }
            Op::VectorSplatImmediate { bits } => {
                let immediate = i64::from(i8::from_ne_bytes([instruction.ra() << 3]) >> 3) as u64;
                let value = (immediate & (u64::MAX >> (64 - bits))) * ones_per_element(bits);
                (Expr::constant(value), Expr::constant(value))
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
                    apply(
                        Operation::Permute { bits: 8, tables: 4 },
                        vec![invert(half), second(xb), first(xb), second(xa), first(xa)],
                    )
                };
                (pick(first(choices)), pick(second(choices)))
            }
            Op::VectorPack { from } => (
                apply(Operation::Narrow(from), vec![second(xa), first(xa)]),
                apply(Operation::Narrow(from), vec![second(xb), first(xb)]),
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
                let count = |bits, value| apply(Operation::PopCount(bits), vec![value]);
                let value = match bytes {
                    1 => apply(
                        Operation::Lanes(LaneOp::PopCount, 8),
                        vec![self.operand(rs), Expr::constant(0)],
                    ),
                    4 if self.wide => {
                        let high = self.hold(count(
                            32,
                            Expr::bin(BinOp::Shr, self.operand(rs), Expr::constant(32)),
                        ));
                        Expr::bin(
                            BinOp::Or,
                            Expr::bin(BinOp::Shl, high, Expr::constant(32)),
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
