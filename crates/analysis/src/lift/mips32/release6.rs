//! The instructions release 6 added: compact transfers, PC-relative
//! addressing, products and quotients to a general register, and the float
//! comparisons, selections and extremes that write float registers.

use super::decode::{Compare, Extreme, FloatChoice, Instruction, Op};
use super::steps::written_float;
use super::{HELD, Half, Lifter, SWAPPED, Step, WORD, low, precision, sign_extend};
use crate::lift::float_bits::{self, by_key, choose, default_nan, layout, nan, unless_nan};
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, Stmt};
use vlk_types::types::Precision;

fn bit0(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(1))
}

/// A NaN whose quiet bit is clear, as the 2008 NaN mode reads it.
fn signaling(p: Precision, value: &Expr) -> Expr {
    let (fraction, _) = layout(p);
    let quiet = Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Shr, value.clone(), Expr::number(fraction - 1)),
        Expr::number(1),
    );
    Expr::bin(
        BinOp::And,
        nan(p, value),
        Expr::holds(Cond::Eq, 64, quiet, Expr::number(0)),
    )
}

/// The smaller or larger of two floats as IEEE 754-2008 has them: a quiet
/// NaN loses to a number, a signaling one gives a NaN, and of the two zeros
/// the negative one is the smaller. By magnitude, the one of smaller or
/// larger absolute value, and of two of the same the smaller or larger.
fn extreme(p: Precision, extreme: Extreme, a: Expr, b: Expr) -> Expr {
    let larger = matches!(extreme, Extreme::Max | Extreme::MaxMagnitude);
    let ordered = float_bits::extreme(p, larger, &a, &b);
    let ordered = match extreme {
        Extreme::Min | Extreme::Max => ordered,
        Extreme::MinMagnitude | Extreme::MaxMagnitude => {
            let magnitude = |value: &Expr| Expr::apply(Operation::FloatAbs(p), vec![value.clone()]);
            let keys = [&magnitude(&a), &magnitude(&b)];
            by_key(p, larger, keys, [&a, &b], ordered)
        }
    };
    let either_signaling = Expr::bin(BinOp::Or, signaling(p, &a), signaling(p, &b));
    choose(
        either_signaling,
        default_nan(p),
        unless_nan(p, a, b, ordered),
    )
}

/// Whether the word sum of two values overflows; on MIPS64 also whether
/// either is not a word sign-extended, which the processor counts as an
/// overflow too.
fn overflows(a: Expr, b: Expr, wide: bool) -> Expr {
    let word = |value: &Expr| sign_extend(low(value.clone()));
    let sum = Expr::bin(BinOp::Add, word(&a), word(&b));
    let overflow = Expr::holds(Cond::Ne, 64, sum.clone(), sign_extend(low(sum)));
    if !wide {
        return overflow;
    }
    let not_word = |value: &Expr| Expr::holds(Cond::Ne, 64, value.clone(), word(value));
    Expr::bin(
        BinOp::Or,
        overflow,
        Expr::bin(BinOp::Or, not_word(&a), not_word(&b)),
    )
}

impl Lifter<'_> {
    fn addresses(&self) -> u64 {
        if self.wide { u64::MAX } else { WORD }
    }

    /// The integer instructions release 6 added that do not transfer.
    pub(super) fn release6(&mut self, instruction: &Instruction, pc: u64) {
        let Instruction {
            op,
            rs,
            rt,
            rd,
            imm,
            ..
        } = *instruction;
        match op {
            Op::AddPc { aligned } => {
                let address = pc.wrapping_add(imm as u64) & self.addresses();
                let address = if aligned { address & !0xffff } else { address };
                self.write(rt, Expr::address(address));
            }
            Op::LoadPc { bytes, signed } => {
                let base = if bytes == 8 { pc & !7 } else { pc };
                let address = base.wrapping_add(imm as u64) & self.addresses();
                let value = Expr::Load {
                    addr: Box::new(Expr::address(address)),
                    width: bytes,
                    signed: signed && self.wide,
                };
                self.write(rt, value);
            }
            // As `addiu` and `daddiu` do with the amount shifted.
            Op::AddUpper { shift, double } => {
                let amount = imm << shift;
                let instruction = Instruction {
                    op: if double {
                        Op::DoubleImmediate
                    } else {
                        Op::Immediate(super::decode::Alu::Add)
                    },
                    imm: if double {
                        amount
                    } else {
                        i64::from(amount as i32)
                    },
                    ..*instruction
                };
                self.plain(&instruction, pc, Half::Alone);
            }
            Op::ShiftAdd { double } => {
                let value = Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Shl, self.read(rs), Expr::number(imm as u64)),
                    self.read(rt),
                );
                let value = if double { value } else { self.word(value) };
                self.write(rd, value);
            }
            Op::SelectZero { zero } => {
                let value = Expr::select(
                    if zero { Cond::Eq } else { Cond::Ne },
                    self.width(),
                    self.read(rt),
                    Expr::number(0),
                    self.read(rs),
                    Expr::number(0),
                );
                self.write(rd, value);
            }
            Op::Product {
                high,
                signed,
                double: false,
            } => {
                let value = if high {
                    Expr::bin(BinOp::Shr, self.product(rs, rt, signed), Expr::number(32))
                } else {
                    Expr::bin(BinOp::Mul, self.read(rs), self.read(rt))
                };
                self.write(rd, self.word(value));
            }
            Op::Product {
                high,
                signed,
                double: true,
            } => {
                let op = match (high, signed) {
                    (false, _) => BinOp::Mul,
                    (true, true) => BinOp::MulHighS,
                    (true, false) => BinOp::MulHigh,
                };
                self.write(rd, Expr::bin(op, self.read(rs), self.read(rt)));
            }
            Op::Quotient {
                remainder,
                signed,
                double,
            } => {
                let op = match (remainder, signed) {
                    (false, true) => BinOp::DivS,
                    (false, false) => BinOp::DivU,
                    (true, true) => BinOp::ModS,
                    (true, false) => BinOp::ModU,
                };
                let value = if double {
                    super::super::operation(op, 64, self.read(rs), self.read(rt))
                } else {
                    let value =
                        super::super::operation(op, 32, self.read_word(rs), self.read_word(rt));
                    if self.wide {
                        sign_extend(value)
                    } else {
                        low(value)
                    }
                };
                self.divisor = Some(rt);
                self.write(rd, value);
            }
            Op::Align { double } => {
                let bits = if double { 64 } else { 32 };
                let (first, second) = if double {
                    (self.read(rt), self.read(rs))
                } else {
                    (self.read_word(rt), self.read_word(rs))
                };
                let value = if imm == 0 {
                    first
                } else {
                    let shift = imm as u64 * 8;
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::Shl, first, Expr::number(shift)),
                        Expr::bin(BinOp::Shr, second, Expr::number(bits - shift)),
                    )
                };
                let value = if double { value } else { self.word(value) };
                self.write(rd, value);
            }
            Op::BitSwap { double } => {
                let ones = if double { u64::MAX } else { WORD };
                let mut value = if double {
                    self.read(rt)
                } else {
                    self.read_word(rt)
                };
                // Swap neighbouring bits, then pairs, then nibbles.
                for (shift, mask) in [
                    (1, 0x5555_5555_5555_5555u64),
                    (2, 0x3333_3333_3333_3333),
                    (4, 0x0f0f_0f0f_0f0f_0f0f),
                ] {
                    let mask = mask & ones;
                    let swapped = Expr::bin(
                        BinOp::Or,
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Shr, value.clone(), Expr::number(shift)),
                            Expr::number(mask),
                        ),
                        Expr::bin(
                            BinOp::Shl,
                            Expr::bin(BinOp::And, value, Expr::number(mask)),
                            Expr::number(shift),
                        ),
                    );
                    if shift == 4 {
                        value = swapped;
                    } else {
                        self.assign_slot(SWAPPED, swapped);
                        value = Expr::reg(SWAPPED, 64);
                    }
                }
                let value = if double { value } else { self.word(value) };
                self.write(rd, value);
            }
            _ => self.unsupported(instruction, pc, None),
        }
    }

    /// The float instructions release 6 added that do not transfer.
    pub(super) fn release6_float(&mut self, instruction: &Instruction, pc: u64) {
        let Instruction {
            op, rt, rd, imm, ..
        } = *instruction;
        let (ft, fs, fd) = (i64::from(rt), i64::from(rd), imm);
        match op {
            Op::FloatCompareMask { condition, double } => {
                let p = precision(double);
                let test = self.float_condition(condition, p, fs, ft);
                let test = if condition & 16 != 0 {
                    Expr::holds(Cond::Eq, 64, test, Expr::number(0))
                } else {
                    test
                };
                let ones = if double { u64::MAX } else { WORD };
                let value = choose(test, Expr::number(ones), Expr::number(0));
                self.write_float(fd, p, value);
            }
            Op::FloatChoose { choice, double } => {
                let p = precision(double);
                let value = match choice {
                    FloatChoice::Bit => choose(
                        bit0(self.read_float(fd, p)),
                        self.read_float(ft, p),
                        self.read_float(fs, p),
                    ),
                    FloatChoice::Zero => choose(
                        bit0(self.read_float(ft, p)),
                        Expr::number(0),
                        self.read_float(fs, p),
                    ),
                    FloatChoice::NotZero => choose(
                        bit0(self.read_float(ft, p)),
                        self.read_float(fs, p),
                        Expr::number(0),
                    ),
                };
                self.write_float(fd, p, value);
            }
            Op::FloatFused { subtract, double } => {
                let p = precision(double);
                let factor = self.read_float(fs, p);
                let factor = if subtract {
                    Expr::apply(Operation::FloatNegate(p), vec![factor])
                } else {
                    factor
                };
                let value = Expr::apply(
                    self.out.rounded(Operation::FloatMulAdd(p)),
                    vec![factor, self.read_float(ft, p), self.read_float(fd, p)],
                );
                self.write_float(fd, p, value);
            }
            Op::FloatExtreme {
                extreme: which,
                double,
            } => {
                let p = precision(double);
                let value = extreme(p, which, self.read_float(fs, p), self.read_float(ft, p));
                self.write_float(fd, p, value);
            }
            Op::FloatRound { double } => {
                let p = precision(double);
                let rounding = self.out.current_rounding();
                let value = Expr::apply(
                    Operation::FloatRound(p, rounding),
                    vec![self.read_float(fs, p)],
                );
                self.write_float(fd, p, value);
            }
            Op::FloatClass { double } => {
                let p = precision(double);
                let value =
                    float_bits::class(p, &self.read_float(fs, p), [2, 3, 4, 5, 9, 8, 7, 6, 0, 1]);
                self.write_float(fd, p, value);
            }
            _ => self.unsupported(instruction, pc, None),
        }
    }

    fn compare(&self, compare: Compare, rs: u8, rt: u8) -> (Cond, u8, Expr, Expr) {
        let (a, b) = (self.operand(rs), self.operand(rt));
        let cond = match compare {
            Compare::Equal => Cond::Eq,
            Compare::NotEqual => Cond::Ne,
            Compare::Less => Cond::Lt,
            Compare::GreaterEqual => Cond::Ge,
            Compare::LessEqual => Cond::Le,
            Compare::Greater => Cond::Gt,
            Compare::Below => Cond::Cc,
            Compare::AboveEqual => Cond::Cs,
            Compare::Overflow | Compare::NoOverflow => {
                let cond = if compare == Compare::Overflow {
                    Cond::Ne
                } else {
                    Cond::Eq
                };
                return (cond, 64, overflows(a, b, self.wide), Expr::number(0));
            }
        };
        (cond, self.width(), a, b)
    }

    /// A compact branch. Returns whether it ends the block.
    pub(super) fn compact_branch(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let Op::CompactBranch { compare, link } = instruction.op else {
            unreachable!("a compact branch")
        };
        let next = pc.wrapping_add(4);
        let Some(goal) = self.goal(instruction, pc) else {
            return true;
        };
        let test = self.compare(compare, instruction.rs, instruction.rt);
        if link {
            self.write(31, Expr::address(next));
            let from = self.out.stmts.len();
            return self.call_when(pc, next, test, from, goal);
        }
        self.go_when(pc, next, test, goal);
        true
    }

    /// `bc` and `balc`. Returns whether it ends the block.
    pub(super) fn compact_jump(&mut self, instruction: &Instruction, pc: u64, link: bool) -> bool {
        let next = pc.wrapping_add(4);
        if link {
            self.write(31, Expr::address(next));
        }
        self.direct_jump(instruction, pc, link, next)
    }

    /// `jic` and `jialc`, which `jrc` and `jalrc` are with no offset.
    /// Returns whether it ends the block.
    pub(super) fn jump_indexed(&mut self, instruction: &Instruction, pc: u64, link: bool) -> bool {
        let Instruction { rt, imm, .. } = *instruction;
        let base = self.read(rt);
        let through = if imm == 0 {
            base
        } else if self.wide {
            super::offset_by(base, imm)
        } else {
            low(super::offset_by(base, imm))
        };
        if link {
            // The link may overwrite the register the target is read from.
            let through = if rt == 31 {
                self.assign_slot(HELD[0], through);
                Expr::reg(HELD[0], if self.wide { 64 } else { 32 })
            } else {
                through
            };
            self.write(31, Expr::address(pc.wrapping_add(4)));
            self.call(None, Some(through));
            return false;
        }
        if imm == 0 && rt == 31 {
            self.out.stmts.push(Stmt::ret(self.returned()));
        } else {
            self.out.stmts.push(Stmt::jump(through));
        }
        true
    }

    /// `bc1eqz` and `bc1nez`, which test bit 0 of a float register; a
    /// delay slot that writes the register does so after the branch has
    /// read it.
    pub(super) fn float_bit_branch(&mut self, step: &Step, pc: u64) {
        let Op::FloatBitBranch { set } = step.instruction.op else {
            unreachable!("a float bit branch")
        };
        let Some(goal) = self.goal(&step.instruction, pc) else {
            return;
        };
        let ft = i64::from(step.instruction.rt);
        let tested = bit0(self.read_float(ft, Precision::Double));
        let lhs = if step.slot.as_ref().and_then(written_float) == Some(ft) {
            self.assign_slot(HELD[0], tested);
            Expr::reg(HELD[0], 64)
        } else {
            tested
        };
        self.delay_slot(step, pc);
        let cond = if set { Cond::Ne } else { Cond::Eq };
        self.go_when(
            pc,
            pc.wrapping_add(8),
            (cond, 64, lhs, Expr::number(0)),
            goal,
        );
    }
}
