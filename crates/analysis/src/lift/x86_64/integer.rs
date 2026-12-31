use super::{
    BinOp, Cond, ConditionCode, Expr, Flags, Instruction, Lifter, Mnemonic, OpKind, Operation, RAX,
    RDX, RSP, Register, Stmt, gpr, load_at, memory_address, operand, operand_width,
    write_destination, write_operand,
};
use crate::lift::flags::{ADJUST, ALL, CARRY, OVERFLOW, PARITY, SIGN, ZERO};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::temporaries::X86_HELD;

/// A division of the dividend in rdx:rax (or ah:al for bytes) by `divisor`
/// of `width` bits: the quotient into rax (al) and the remainder into rdx
/// (ah).
pub(super) fn wide_divide(lifter: &mut Lifter, signed: bool, width: u8, divisor: Expr) {
    let divide = |remainder, high: Expr, low: Expr| {
        Expr::apply(
            Operation::WideDivide {
                signed,
                remainder,
                bits: width,
            },
            vec![high, low, divisor.clone()],
        )
    };
    if width == 8 {
        let ax = Lifter::read_reg(RAX, 16);
        let high = Expr::bin(BinOp::Shr, ax.clone(), Expr::number(8));
        let low = Expr::bin(BinOp::And, ax, Expr::number(0xff));
        let quotient = divide(false, high.clone(), low.clone());
        let remainder = divide(true, high, low);
        // ax takes the remainder above the quotient.
        let joined = Expr::bin(
            BinOp::Or,
            Expr::bin(BinOp::Shl, remainder, Expr::number(8)),
            quotient,
        );
        lifter.assign(RAX, 16, joined);
        return;
    }
    let (high, low) = (Lifter::read_reg(RDX, width), Lifter::read_reg(RAX, width));
    let quotient = divide(false, high.clone(), low.clone());
    // Both read the dividend, so the quotient waits while rdx changes.
    let quotient = hold(lifter, quotient);
    lifter.assign(RDX, width, divide(true, high, low));
    lifter.assign(RAX, width, quotient);
}

pub(super) fn hold(lifter: &mut Lifter, value: Expr) -> Expr {
    lifter.out.hold(value)
}

/// Keeps `value` in the held register `place`, for an instruction that needs several.
pub(super) fn hold_at(lifter: &mut Lifter, place: RegisterIndex, value: Expr) -> Expr {
    let index = X86_HELD + place;
    lifter.assign(index, 64, value);
    Expr::reg(index, 64)
}

/// `xchg`, `xadd` and `cmpxchg`, whose destination is the first operand
/// (the memory one, if any) and whose source register receives the old value.
pub(super) fn lift_exchange(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let (current, source, width) = (
        operand(instruction, 0)?,
        operand(instruction, 1)?,
        operand_width(instruction, 0)?,
    );
    let same_register = instruction.op0_kind() == OpKind::Register
        && instruction.op1_kind() == OpKind::Register
        && instruction.op0_register() == instruction.op1_register();
    match instruction.mnemonic() {
        // Even this write of 32 bits clears the upper half.
        Mnemonic::Xchg if same_register => {
            if width == 32 {
                write_operand(lifter, instruction, 0, source)?;
            }
        }
        Mnemonic::Xchg => {
            let old = hold(lifter, current);
            write_operand(lifter, instruction, 0, source)?;
            write_operand(lifter, instruction, 1, old)?;
        }
        Mnemonic::Xadd if same_register => {
            lifter.set_flags(Flags::sum(width, current.clone(), source.clone()));
            let sum = Expr::bin(BinOp::Add, current, source);
            write_destination(lifter, instruction, sum)?;
        }
        Mnemonic::Xadd => {
            let old = hold(lifter, current);
            lifter.set_flags(Flags::sum(width, old.clone(), source.clone()));
            let sum = Expr::bin(BinOp::Add, old.clone(), source);
            write_destination(lifter, instruction, sum)?;
            write_operand(lifter, instruction, 1, old)?;
        }
        // The destination receives the source if it held the accumulator,
        // and the accumulator receives the destination if it did not.
        _ => {
            let expected = Lifter::read_reg(RAX, width);
            let old = hold(lifter, current);
            let select = |then: Expr, els: Expr| {
                Expr::select(Cond::Eq, width, old.clone(), expected.clone(), then, els)
            };
            // The flags compare the accumulator with the old value.
            lifter.set_flags(Flags::difference(width, expected.clone(), old.clone()));
            write_destination(lifter, instruction, select(source, old.clone()))?;
            // The accumulator equals itself, and then only receives the source.
            if !matches!(
                instruction.op0_register(),
                Register::AL | Register::AX | Register::EAX | Register::RAX
            ) {
                write_accumulator(lifter, old, expected, width);
            }
        }
    }
    Some(())
}

/// The accumulator after `cmpxchg` compared its `expected` value with the
/// destination's `old` value of `width` bits. The processor loads `old`
/// only when they differ. A merged 8- or 16-bit write and a 64-bit write
/// leave the same value either way, but a 32-bit load clears the upper half,
/// which a successful compare keeps.
pub(super) fn write_accumulator(lifter: &mut Lifter, old: Expr, expected: Expr, width: u8) {
    if width != 32 {
        lifter.assign(RAX, width, old);
        return;
    }
    let accumulator = Expr::select(
        Cond::Eq,
        width,
        old.clone(),
        expected,
        Expr::reg(RAX, 64),
        old,
    );
    lifter.assign(RAX, 64, accumulator);
}

/// The address of the word of `width` bytes holding the bit a register numbers in the
/// bit string at `address`: the number is signed and may lie past the first word.
pub(super) fn bit_string_word(address: Expr, bit: Expr, width: u8) -> Expr {
    let signed = Expr::SignExtend {
        value: Box::new(bit),
        width,
    };
    let word = Expr::op(
        BinOp::Sar,
        64,
        signed,
        Expr::number(u64::from((width * 8).trailing_zeros())),
    );
    let offset = Expr::bin(BinOp::Mul, word, Expr::number(u64::from(width)));
    Expr::bin(BinOp::Add, address, offset)
}

pub(super) fn lift_bits(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let (value, width) = (operand(instruction, 0)?, operand_width(instruction, 0)?);
    let bits = u64::from(width);
    match instruction.mnemonic() {
        // The result of swapping a 16-bit register is undefined.
        Mnemonic::Bswap if width == 16 => return None,
        Mnemonic::Bswap => {
            let swapped = super::reverse_bytes(value, width, width / 8);
            write_destination(lifter, instruction, swapped)?;
        }
        // A rotate through the carry: the operand and the carry rotate together as one
        // value a bit wider.
        Mnemonic::Rcl | Mnemonic::Rcr => {
            let amount = shift_count(operand(instruction, 1)?, width);
            if amount == Expr::number(0) {
                return shifted_by_zero(lifter, instruction, value);
            }
            let Some(carry) = lifter.carry() else {
                return unknown_flags(lifter, instruction, CARRY);
            };
            let carry = hold(lifter, carry);
            let left = instruction.mnemonic() == Mnemonic::Rcl;
            let next = if left {
                bit_at(&value, Expr::number(bits - 2))
            } else {
                carry.clone()
            };
            let overflow = (amount == Expr::number(1))
                .then(|| Expr::bin(BinOp::Xor, top_bit(&value, width), next));
            let count = match amount {
                Expr::Const(count, _) if width < 32 => Expr::number(count % (bits + 1)),
                count if width < 32 => Expr::bin(BinOp::ModU, count, Expr::number(bits + 1)),
                count => count,
            };
            let shifted = |op, value: Expr, by: Expr| Expr::bin(op, value, by);
            let sub = |a: u64, count: &Expr| Expr::bin(BinOp::Sub, Expr::number(a), count.clone());
            let one = || Expr::number(1);
            let (towards, from) = if left {
                (BinOp::Shl, BinOp::Shr)
            } else {
                (BinOp::Shr, BinOp::Shl)
            };
            // For a count from one to the width: the operand shifted by the
            // count, the carry beside it and the bits that wrap past it.
            let carry_at = if towards == BinOp::Shl {
                Expr::bin(BinOp::Sub, count.clone(), one())
            } else {
                sub(bits, &count)
            };
            let wrapped = shifted(from, shifted(from, value.clone(), sub(bits, &count)), one());
            let rotated = Expr::bin(
                BinOp::Or,
                Expr::bin(
                    BinOp::Or,
                    shifted(towards, value.clone(), count.clone()),
                    shifted(BinOp::Shl, carry.clone(), carry_at),
                ),
                wrapped,
            );
            let rotated = truncated(rotated, width);
            let out_at = if towards == BinOp::Shl {
                sub(bits, &count)
            } else {
                Expr::bin(BinOp::Sub, count.clone(), one())
            };
            let out = bit_at(&value, out_at);
            let (rotated, out) = match count {
                Expr::Const(0, _) => (value, carry),
                Expr::Const(..) => (rotated, out),
                count => (
                    unless_zero(&count, rotated, value),
                    unless_zero(&count, out, carry),
                ),
            };
            rotated_flags(lifter, Some(out), overflow);
            write_destination(lifter, instruction, rotated)?;
        }
        Mnemonic::Rol | Mnemonic::Ror => {
            let amount = shift_count(operand(instruction, 1)?, width);
            if amount == Expr::number(0) {
                return shifted_by_zero(lifter, instruction, value);
            }
            let right = instruction.mnemonic() == Mnemonic::Ror;
            // The carry is the last bit that went round: the top one of the result to
            // the right, the lowest to the left.
            let from = if right {
                minus(amount.clone(), Expr::number(1))
            } else {
                minus(Expr::number(bits), amount.clone())
            };
            let out = bit_at(&value, Expr::bin(BinOp::And, from, Expr::number(bits - 1)));
            let next = if right { 0 } else { bits - 2 };
            let overflow = (amount == Expr::number(1)).then(|| {
                let next = bit_at(&value, Expr::number(next));
                Expr::bin(BinOp::Xor, top_bit(&value, width), next)
            });
            let carry = match &amount {
                Expr::Const(..) => Some(out),
                _ if lifter
                    .earlier()
                    .is_some_and(|flags| flags.undefined() & CARRY != 0) =>
                {
                    Some(out)
                }
                // Passing the earlier carry on is no use of it.
                count => lifter
                    .earlier()
                    .and_then(|flags| {
                        let carry = flags.test(Cond::Cc, Isa::X86_64);
                        carry.select(Expr::number(1), Expr::number(0))
                    })
                    .map(|carry| unless_zero(count, out, carry)),
            };
            rotated_flags(lifter, carry, overflow);
            write_destination(
                lifter,
                instruction,
                super::rotate(value, amount, width, right),
            )?;
        }
        // The carry holds the bit; zero is left as it was. bts, btr and btc
        // then set, clear or flip it.
        Mnemonic::Bt | Mnemonic::Bts | Mnemonic::Btr | Mnemonic::Btc => {
            let bit = operand(instruction, 1)?;
            let word = match (instruction.op0_kind(), instruction.op1_kind()) {
                (OpKind::Memory, OpKind::Register) => memory_address(instruction)
                    .map(|address| bit_string_word(address, bit.clone(), width / 8)),
                _ => None,
            };
            let value = word
                .clone()
                .map_or(value, |address| load_at(address, width / 8));
            let bit = Expr::bin(BinOp::And, bit, Expr::number(bits - 1));
            let tested = bit_at(&value, bit.clone());
            lifter.set_flags(Flags::bit_tested(tested, lifter.earlier()));
            let single = Expr::bin(BinOp::Shl, Expr::number(1), bit);
            let changed = match instruction.mnemonic() {
                Mnemonic::Bts => Expr::bin(BinOp::Or, value, single),
                Mnemonic::Btr => Expr::bin(
                    BinOp::And,
                    value,
                    Expr::bin(BinOp::Xor, single, Expr::number(u64::MAX)),
                ),
                Mnemonic::Btc => Expr::bin(BinOp::Xor, value, single),
                _ => return Some(()),
            };
            match word {
                Some(address) => lifter.out.store(address, changed, width / 8),
                None => write_destination(lifter, instruction, changed)?,
            }
        }
        _ => {
            let (source, count) = (operand(instruction, 1)?, operand(instruction, 2)?);
            let count = shift_count(count, width);
            if count == Expr::number(0) {
                return shifted_by_zero(lifter, instruction, value);
            }
            // A count above the width leaves the result undefined.
            if matches!(count, Expr::Const(count, _) if count > bits) {
                return None;
            }
            let (towards, from) = match instruction.mnemonic() {
                Mnemonic::Shld => (BinOp::Shl, BinOp::Shr),
                _ => (BinOp::Shr, BinOp::Shl),
            };
            let shifted = |amount: Expr, back: Expr| {
                Expr::bin(
                    BinOp::Or,
                    Expr::bin(towards, value.clone(), amount),
                    Expr::bin(from, source.clone(), back),
                )
            };
            let back = minus(Expr::number(bits), count.clone());
            let joined = shifted(count.clone(), back.clone());
            let out = if towards == BinOp::Shl {
                back
            } else {
                minus(count.clone(), Expr::number(1))
            };
            let flags = Flags::shift(width, truncated(joined.clone(), width), bit_at(&value, out));
            let (result, flags) = match &count {
                Expr::Const(1, _) => {
                    let changed =
                        Expr::bin(BinOp::Xor, top_bit(&value, width), top_bit(&joined, width));
                    let overflow = Flags::overflow(changed);
                    (joined, Some(flags.keeping(OVERFLOW, Some(&overflow))))
                }
                Expr::Const(..) => (joined, Some(flags.without(OVERFLOW))),
                count => (
                    unless_zero(count, joined, value),
                    // A count above the width leaves these undefined too.
                    (width >= 32)
                        .then(|| flags.unless_zero(count.clone(), lifter.earlier()))
                        .flatten(),
                ),
            };
            lifter.out.set_flags(flags);
            write_destination(lifter, instruction, result)?;
        }
    }
    Some(())
}

/// One-operand `mul` and `imul`: the accumulator times the operand, with
/// the product's low half in the accumulator and its high half in rdx (edx,
/// dx), or the whole product in ax for bytes.
pub(super) fn lift_mul_high(
    lifter: &mut Lifter,
    instruction: &Instruction,
    signed: bool,
) -> Option<()> {
    let (source, width) = (operand(instruction, 0)?, operand_width(instruction, 0)?);
    let multiplicand = Lifter::read_reg(RAX, width);
    if width == 64 {
        // The operand may be rdx, which the high half overwrites first.
        let source = hold(lifter, source);
        let high_op = if signed {
            BinOp::MulHighS
        } else {
            BinOp::MulHigh
        };
        lifter.assign(
            RDX,
            64,
            Expr::bin(high_op, multiplicand.clone(), source.clone()),
        );
        lifter.assign(RAX, 64, Expr::bin(BinOp::Mul, multiplicand, source));
        lifter.set_flags(Flags::product(lost_high(RDX, RAX, 64, signed)));
        return Some(());
    }
    let widen = |value: Expr| {
        if signed {
            Expr::SignExtend {
                value: Box::new(value),
                width: width / 8,
            }
        } else {
            value
        }
    };
    let product = Expr::bin(BinOp::Mul, widen(multiplicand), widen(source));
    if width == 8 {
        lifter.assign(RAX, 16, product);
        // ah against what al's sign (or zero) would put there.
        let ax = Lifter::read_reg(RAX, 16);
        let low = Expr::bin(BinOp::And, ax.clone(), Expr::number(0xff));
        let expected = if signed {
            Expr::SignExtend {
                value: Box::new(low),
                width: 1,
            }
        } else {
            low
        };
        let lost = Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Xor, ax, expected),
            Expr::number(0xffff),
        );
        lifter.set_flags(Flags::product(lost));
        return Some(());
    }
    let product = hold(lifter, product);
    lifter.assign(
        RDX,
        width,
        Expr::bin(BinOp::Shr, product.clone(), Expr::number(u64::from(width))),
    );
    lifter.assign(RAX, width, product);
    lifter.set_flags(Flags::product(lost_high(RDX, RAX, width, signed)));
    Some(())
}

/// Nonzero when the signed product of `a` and `b` does not fit in `width`
/// bits: the full product against its truncation, sign-extended.
pub(super) fn signed_product_lost(a: &Expr, b: &Expr, width: u8) -> Expr {
    if width == 64 {
        let product = Expr::bin(BinOp::Mul, a.clone(), b.clone());
        return Expr::bin(
            BinOp::Xor,
            Expr::bin(BinOp::MulHighS, a.clone(), b.clone()),
            Expr::op(BinOp::Sar, 64, product, Expr::number(63)),
        );
    }
    let extend = |value: Expr, bytes: u8| Expr::SignExtend {
        value: Box::new(value),
        width: bytes,
    };
    let bytes = width / 8;
    let full = Expr::bin(
        BinOp::Mul,
        extend(a.clone(), bytes),
        extend(b.clone(), bytes),
    );
    let truncated = Expr::bin(BinOp::And, full.clone(), Expr::number(mask(width.into())));
    Expr::bin(BinOp::Xor, full, extend(truncated, bytes))
}

/// What a multiply's high half `high` holds beyond what its low half
/// `low` implies, zero or its sign: nonzero when the product did not fit.
fn lost_high(high: RegisterIndex, low: RegisterIndex, width: u8, signed: bool) -> Expr {
    let high = Lifter::read_reg(high, width);
    let expected = if signed {
        Expr::op(
            BinOp::Sar,
            width,
            Lifter::read_reg(low, width),
            Expr::number(u64::from(width) - 1),
        )
    } else {
        Expr::number(0)
    };
    let lost = Expr::bin(BinOp::Xor, high, expected);
    truncated(lost, width)
}

/// The low `width` bits of `value`.
fn truncated(value: Expr, width: u8) -> Expr {
    if width == 64 {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::number(mask(width.into())))
    }
}

pub(super) fn binary(lifter: &mut Lifter, instruction: &Instruction, op: BinOp) -> Option<()> {
    let (lhs, rhs) = (operand(instruction, 0)?, operand(instruction, 1)?);
    // `xor r, r` and `sub r, r` clear the register without depending on its value.
    let value = if matches!(op, BinOp::Xor | BinOp::Sub) && lhs == rhs {
        Expr::number(0)
    } else {
        Expr::bin(op, lhs.clone(), rhs.clone())
    };
    let width = operand_width(instruction, 0)?;
    lifter.set_flags(match op {
        BinOp::Sub => Flags::difference(width, lhs, rhs),
        BinOp::Add => Flags::sum(width, lhs, rhs),
        _ => Flags::logic(width, value.clone()),
    });
    write_destination(lifter, instruction, value)
}

pub(super) fn shift(lifter: &mut Lifter, instruction: &Instruction, op: BinOp) -> Option<()> {
    let (value, amount, width) = (
        operand(instruction, 0)?,
        operand(instruction, 1)?,
        operand_width(instruction, 0)?,
    );
    let amount = shift_count(amount, width);
    let shifted = super::super::operation(op, width, value.clone(), amount.clone());
    if amount == Expr::number(0) {
        return shifted_by_zero(lifter, instruction, shifted);
    }
    let bits = u64::from(width);
    // The carry is the last bit shifted out, which `shl` and `shr` leave undefined for a
    // count of the width or more.
    let carry = if op == BinOp::Sar {
        Some(match &amount {
            Expr::Const(count, _) => bit_at(&value, Expr::number((count - 1).min(bits - 1))),
            count => {
                let extended = Expr::SignExtend {
                    value: Box::new(value.clone()),
                    width: width / 8,
                };
                bit_at(&extended, minus(count.clone(), Expr::number(1)))
            }
        })
    } else {
        let (within, constant) = match &amount {
            Expr::Const(count, _) => (*count < bits, true),
            _ => (true, false),
        };
        within.then(|| {
            if op == BinOp::Shr {
                bit_at(&value, minus(amount.clone(), Expr::number(1)))
            } else if constant || width >= 32 {
                bit_at(&value, minus(Expr::number(bits), amount.clone()))
            } else {
                // The count may be more than the width.
                bit_at(&shifted, Expr::number(bits))
            }
        })
    };
    let flags = match carry {
        Some(carry) => Flags::shift(width, shifted.clone(), carry),
        None => Flags::shift(width, shifted.clone(), Expr::number(0)).without(CARRY),
    };
    let flags = match &amount {
        Expr::Const(1, _) => {
            let overflow = match op {
                BinOp::Shl => {
                    let next = bit_at(&value, Expr::number(bits - 2));
                    Expr::bin(BinOp::Xor, top_bit(&value, width), next)
                }
                BinOp::Shr => top_bit(&value, width),
                _ => Expr::number(0),
            };
            Some(flags.keeping(OVERFLOW, Some(&Flags::overflow(overflow))))
        }
        Expr::Const(..) => Some(flags.without(OVERFLOW)),
        count => flags.unless_zero(count.clone(), lifter.earlier()),
    };
    lifter.out.set_flags(flags);
    write_destination(lifter, instruction, shifted)
}

/// A shift or rotate that counts zero: it writes its destination and changes no flag.
fn shifted_by_zero(lifter: &mut Lifter, instruction: &Instruction, value: Expr) -> Option<()> {
    let earlier = lifter.out.flags.pending.take();
    lifter.out.set_flags(earlier);
    write_destination(lifter, instruction, value)
}

/// A rotate sets the carry and, by one bit, the overflow; the overflow of any other count
/// is undefined.
fn rotated_flags(lifter: &mut Lifter, carry: Option<Expr>, overflow: Option<Expr>) {
    let flags = match (carry, overflow) {
        (Some(carry), Some(overflow)) => Flags::stored(carry, Some(overflow)),
        (carry, _) => Flags::carry_if_known(carry),
    };
    let kept = ZERO | SIGN | PARITY | ADJUST;
    lifter.set_flags(flags.keeping(kept, lifter.earlier()));
}

fn bit_at(value: &Expr, index: Expr) -> Expr {
    let shifted = Expr::bin(BinOp::Shr, value.clone(), index);
    Expr::bin(BinOp::And, shifted, Expr::number(1))
}

fn top_bit(value: &Expr, width: u8) -> Expr {
    bit_at(value, Expr::number(u64::from(width) - 1))
}

fn minus(value: Expr, less: Expr) -> Expr {
    Expr::bin(BinOp::Sub, value, less)
}

/// `then`, or `els` where the count in the low byte `count` is zero.
fn unless_zero(count: &Expr, then: Expr, els: Expr) -> Expr {
    Expr::select(Cond::Eq, 8, count.clone(), Expr::number(0), els, then)
}

/// Leaves the destination as it was for a zero source (as processors do, though Intel
/// leaves it undefined), all 64 bits of it even for a 32-bit operand, and sets the zero
/// flag for it.
pub(super) fn lift_count(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let (source, width) = (operand(instruction, 1)?, operand_width(instruction, 1)?);
    let count = |op| Expr::apply(op, vec![source.clone()]);
    let zero = || Expr::number(0);
    let empty = Expr::holds(Cond::Eq, width, source.clone(), zero());
    let (value, flags) = match instruction.mnemonic() {
        Mnemonic::Tzcnt | Mnemonic::Lzcnt => {
            let value = count(if instruction.mnemonic() == Mnemonic::Tzcnt {
                Operation::CountTrailingZeros(width)
            } else {
                Operation::CountLeadingZeros(width)
            });
            let flags = Flags::shift(width, value.clone(), empty).without(ALL & !(CARRY | ZERO));
            (value, flags)
        }
        // Zero follows the source; carry, sign and overflow are clear, as
        // after comparing the small count with zero, and so are parity and
        // adjust.
        Mnemonic::Popcnt => {
            let value = count(Operation::PopCount(width));
            let clear = Flags::stored(zero(), None);
            (
                value.clone(),
                Flags::difference(width, value, zero()).keeping(PARITY | ADJUST, Some(&clear)),
            )
        }
        _ => {
            let old = operand(instruction, 0)?;
            // A 32-bit destination left as it was keeps its high half too.
            let whole = match (width, gpr(instruction.op0_register())) {
                (32, Some((index, _))) if instruction.op0_kind() == OpKind::Register => Some(index),
                _ => None,
            };
            let old = whole.map_or(old, |index| Lifter::read_reg(index, 64));
            let found = if instruction.mnemonic() == Mnemonic::Bsf {
                count(Operation::CountTrailingZeros(width))
            } else {
                Expr::bin(
                    BinOp::Sub,
                    Expr::number(u64::from(width) - 1),
                    count(Operation::CountLeadingZeros(width)),
                )
            };
            let value = Expr::select(Cond::Eq, width, source.clone(), zero(), old, found);
            lifter.set_flags(Flags::result(width, source.clone()).without(ALL & !ZERO));
            match whole {
                Some(index) => lifter.assign(index, 64, value),
                None => write_destination(lifter, instruction, value)?,
            }
            return Some(());
        }
    };
    lifter.set_flags(flags);
    write_destination(lifter, instruction, value)
}

/// `adc` and `sbb`: a sum with the carry, or a difference less it. The
/// flags include the carry out and the truncated result.
pub(super) fn with_carry(
    lifter: &mut Lifter,
    instruction: &Instruction,
    subtract: bool,
) -> Option<()> {
    let (a, b, width) = (
        operand(instruction, 0)?,
        operand(instruction, 1)?,
        operand_width(instruction, 0)?,
    );
    let Some(carry) = lifter.carry() else {
        return unknown_flags(lifter, instruction, CARRY);
    };
    // The carry may read registers that keep the earlier flags' operands,
    // which keeping the new flags' operands overwrites.
    let carry = hold(lifter, carry);
    let (out, value) = if subtract {
        (
            super::flags::borrow_out(&a, &b, carry.clone(), width),
            Expr::bin(
                BinOp::Sub,
                Expr::bin(BinOp::Sub, a.clone(), b.clone()),
                carry,
            ),
        )
    } else {
        (
            super::flags::carry_out(&a, &b, carry.clone(), width),
            Expr::bin(
                BinOp::Add,
                Expr::bin(BinOp::Add, a.clone(), b.clone()),
                carry,
            ),
        )
    };
    let result = Expr::bin(BinOp::And, value.clone(), Expr::number(mask(width.into())));
    let bit = |value, shift| Expr::bin(BinOp::Shl, value, Expr::number(shift));
    let sign = |value| {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shr, value, Expr::number(u64::from(width - 1))),
            Expr::number(1),
        )
    };
    let zero = Expr::holds(Cond::Eq, width, result.clone(), Expr::number(0));
    let adjust = Expr::bin(
        BinOp::And,
        Expr::bin(
            BinOp::Xor,
            Expr::bin(BinOp::Xor, a.clone(), b.clone()),
            result.clone(),
        ),
        Expr::number(0x10),
    );
    let parity = Flags::logic(width, result.clone())
        .parity(true)
        .select(Expr::number(4), Expr::number(0))
        .expect("logical results define parity");
    let different = Expr::bin(BinOp::Xor, a.clone(), b);
    let overflow = sign(Expr::bin(
        BinOp::And,
        if subtract {
            different
        } else {
            Expr::bin(BinOp::Xor, different, Expr::number(u64::MAX))
        },
        Expr::bin(BinOp::Xor, a, result.clone()),
    ));
    let byte = [bit(sign(result), 7), bit(zero, 6), adjust, parity]
        .into_iter()
        .fold(out, |byte, part| Expr::bin(BinOp::Or, byte, part));
    lifter.set_flags(Flags::stored(byte, Some(overflow)));
    write_destination(lifter, instruction, value)
}

/// `lahf`: sign, zero, adjust, parity and carry into bits 7, 6, 4, 2 and 0
/// of `ah`, with bit 1 set; unsupported when the flags here leave one open.
pub(super) fn lift_lahf(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let pending = lifter.out.flags.pending.as_ref();
    let bits = pending.and_then(|flags| flags.byte(Isa::X86_64, 2, |_| None));
    let Some(byte) = bits else {
        return unknown_flags(lifter, instruction, ALL);
    };
    // The byte may read registers that keep the flags' operands, which
    // writing `rax` may move there.
    let byte = hold(lifter, byte);
    let kept = Expr::bin(BinOp::And, Expr::reg(RAX, 64), Expr::number(!0xff00));
    let placed = Expr::bin(BinOp::Shl, byte, Expr::number(8));
    lifter.assign(RAX, 64, Expr::bin(BinOp::Or, kept, placed));
    Some(())
}

/// Leaves an instruction that reads flags set in another block to a later pass, which
/// may find them.
pub(super) fn unknown_flags(
    lifter: &mut Lifter,
    instruction: &Instruction,
    wanted: u16,
) -> Option<()> {
    lifter.out.want(wanted);
    let read = if wanted == CARRY { "a carry" } else { "flags" };
    lifter.out.stmts.push(Stmt::unsupported(format!(
        "{:?} on {read} not modelled at 0x{:x}",
        instruction.mnemonic(),
        instruction.ip()
    )));
    Some(())
}

/// `adcx` and `adox`, which add with and into the carry or the overflow alone.
pub(super) fn add_through(lifter: &mut Lifter, instruction: &Instruction) -> Option<()> {
    let (a, b, width) = (
        operand(instruction, 0)?,
        operand(instruction, 1)?,
        operand_width(instruction, 0)?,
    );
    let (through, cond) = if instruction.mnemonic() == Mnemonic::Adcx {
        (CARRY, Cond::Cc)
    } else {
        (OVERFLOW, Cond::Vs)
    };
    let carry = lifter.test(cond);
    let Some(carry) = carry.select(Expr::number(1), Expr::number(0)) else {
        return unknown_flags(lifter, instruction, through);
    };
    let carry = hold(lifter, carry);
    let out = super::flags::carry_out(&a, &b, carry.clone(), width);
    let flags = if through == CARRY {
        Flags::carry_if_known(Some(out))
    } else {
        Flags::overflow(out)
    };
    lifter.set_flags(flags.keeping(ALL & !through, lifter.earlier()));
    let sum = Expr::bin(BinOp::Add, Expr::bin(BinOp::Add, a, b), carry);
    write_destination(lifter, instruction, sum)
}

/// The count a shift or rotate uses: its low six bits for a 64-bit operand,
/// its low five bits otherwise.
fn shift_count(amount: Expr, width: u8) -> Expr {
    let bits = if width == 64 { 63 } else { 31 };
    match amount {
        Expr::Const(count, _) => Expr::number(count & bits),
        amount => Expr::bin(BinOp::And, amount, Expr::number(bits)),
    }
}

pub(super) fn condition(code: ConditionCode) -> Option<Cond> {
    use ConditionCode::*;
    Some(match code {
        e => Cond::Eq,
        ne => Cond::Ne,
        l => Cond::Lt,
        le => Cond::Le,
        g => Cond::Gt,
        ge => Cond::Ge,
        b => Cond::Cc,
        be => Cond::Ls,
        a => Cond::Hi,
        ae => Cond::Cs,
        s => Cond::Mi,
        ns => Cond::Pl,
        o => Cond::Vs,
        no => Cond::Vc,
        _ => return Option::None,
    })
}

/// The value with each read of the stack pointer offset by `delta`, for a
/// value read before the stack pointer moves down by `delta`.
pub(super) fn stack_reads_before(value: Expr, delta: u64) -> Expr {
    match value {
        Expr::Reg {
            index: RSP,
            width: 64,
        } => Expr::bin(BinOp::Add, Lifter::read_reg(RSP, 64), Expr::number(delta)),
        Expr::Bin {
            op,
            width,
            lhs,
            rhs,
        } => Expr::op(
            op,
            width,
            stack_reads_before(*lhs, delta),
            stack_reads_before(*rhs, delta),
        ),
        Expr::Load {
            addr,
            width,
            signed,
        } => Expr::Load {
            addr: Box::new(stack_reads_before(*addr, delta)),
            width,
            signed,
        },
        other => other,
    }
}

pub(super) fn stack_adjust(lifter: &mut Lifter, delta: i64) {
    let current = Lifter::read_reg(RSP, 64);
    let value = Expr::bin(BinOp::Add, current, Expr::number(delta as u64));
    lifter.assign(RSP, lifter.word_bits(), value);
}
