//! The instructions release 6 added: compact transfers, PC-relative
//! addressing, products and quotients to a general register, and the float
//! comparisons, selections and extremes that write float registers.

use super::decode::{Compare, Extreme, FloatChoice, Instruction, Op};
use super::steps::written_float;
use super::{HELD, Lifter, SWAPPED, Step, WORD, apply, low, precision, sign_extend, text};
use vlk_ir::ir::{BinOp, Cond, Expr, Operation, Stmt, StmtKind};
use vlk_types::types::Precision;

fn choose(test: Expr, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond: Cond::Ne,
        lhs: Box::new(test),
        rhs: Box::new(Expr::constant(0)),
        then: Box::new(then),
        els: Box::new(els),
    }
}

fn bit0(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::constant(1))
}

/// The fraction bits of a precision, and the ones of its exponent.
fn layout(p: Precision) -> (u64, u64) {
    match p {
        Precision::Single => (23, 0xff),
        Precision::Double => (52, 0x7ff),
    }
}

fn nan(p: Precision, value: &Expr) -> Expr {
    Expr::apply(
        Operation::FloatUnordered(p),
        vec![value.clone(), value.clone()],
    )
}

/// A NaN whose quiet bit is clear, as the 2008 NaN mode reads it.
fn signaling(p: Precision, value: &Expr) -> Expr {
    let (fraction, _) = layout(p);
    let quiet = Expr::bin(
        BinOp::And,
        Expr::bin(BinOp::Shr, value.clone(), Expr::constant(fraction - 1)),
        Expr::constant(1),
    );
    Expr::bin(
        BinOp::And,
        nan(p, value),
        Expr::truth(Cond::Eq, quiet, Expr::constant(0)),
    )
}

fn default_nan(p: Precision) -> Expr {
    Expr::constant(match p {
        Precision::Single => 0x7fc0_0000,
        Precision::Double => 0x7ff8_0000_0000_0000,
    })
}

/// The smaller or larger of two floats as IEEE 754-2008 has them: a quiet
/// NaN loses to a number, a signaling one gives a NaN, and of the two zeros
/// the negative one is the smaller. By magnitude, the one of smaller or
/// larger absolute value, and of two of the same the smaller or larger.
fn extreme(p: Precision, extreme: Extreme, a: Expr, b: Expr) -> Expr {
    let less =
        |x: &Expr, y: &Expr| Expr::apply(Operation::FloatLess(p), vec![x.clone(), y.clone()]);
    let larger = matches!(extreme, Extreme::Max | Extreme::MaxMagnitude);
    // Equal operands differ at most in the sign of a zero.
    let equal = Expr::bin(
        if larger { BinOp::And } else { BinOp::Or },
        a.clone(),
        b.clone(),
    );
    let (first, second) = if larger { (&b, &a) } else { (&a, &b) };
    let ordered = choose(
        less(&a, &b),
        first.clone(),
        choose(less(&b, &a), second.clone(), equal),
    );
    let ordered = match extreme {
        Extreme::Min | Extreme::Max => ordered,
        Extreme::MinMagnitude | Extreme::MaxMagnitude => {
            let magnitude = |value: &Expr| Expr::apply(Operation::FloatAbs(p), vec![value.clone()]);
            let (small, large) = if larger { (&b, &a) } else { (&a, &b) };
            choose(
                less(&magnitude(&a), &magnitude(&b)),
                small.clone(),
                choose(less(&magnitude(&b), &magnitude(&a)), large.clone(), ordered),
            )
        }
    };
    let either_signaling = Expr::bin(BinOp::Or, signaling(p, &a), signaling(p, &b));
    choose(
        either_signaling,
        default_nan(p),
        choose(
            nan(p, &a),
            choose(nan(p, &b), default_nan(p), b.clone()),
            choose(nan(p, &b), a.clone(), ordered),
        ),
    )
}

/// The class of a float as `class.fmt` gives it: bit 0 for a signaling
/// NaN, 1 for a quiet one, then 2 to 5 for a negative infinity, normal,
/// subnormal and zero, and 6 to 9 for the positive ones.
fn class(p: Precision, value: &Expr) -> Expr {
    let (fraction_bits, exponent_ones) = layout(p);
    let field = |shift: u64, mask: u64| {
        Expr::bin(
            BinOp::And,
            Expr::bin(BinOp::Shr, value.clone(), Expr::constant(shift)),
            Expr::constant(mask),
        )
    };
    let sign = field(
        fraction_bits + if p == Precision::Single { 8 } else { 11 },
        1,
    );
    let exponent = field(fraction_bits, exponent_ones);
    let fraction = field(0, (1 << fraction_bits) - 1);
    let quiet = field(fraction_bits - 1, 1);
    let is = |field: &Expr, constant: u64| {
        Expr::truth(Cond::Eq, field.clone(), Expr::constant(constant))
    };
    let signed = |negative: u64| {
        choose(
            sign.clone(),
            Expr::constant(1 << negative),
            Expr::constant(1 << (negative + 4)),
        )
    };
    choose(
        is(&exponent, exponent_ones),
        choose(
            is(&fraction, 0),
            signed(2),
            choose(quiet, Expr::constant(2), Expr::constant(1)),
        ),
        choose(
            is(&exponent, 0),
            choose(is(&fraction, 0), signed(5), signed(4)),
            signed(3),
        ),
    )
}

/// Whether the word sum of two values overflows; on MIPS64 also whether
/// either is not a word sign-extended, which the processor counts as an
/// overflow too.
fn overflows(a: Expr, b: Expr, wide: bool) -> Expr {
    let word = |value: &Expr| sign_extend(low(value.clone()));
    let sum = Expr::bin(BinOp::Add, word(&a), word(&b));
    let overflow = Expr::truth(Cond::Ne, sum.clone(), sign_extend(low(sum)));
    if !wide {
        return overflow;
    }
    let not_word = |value: &Expr| Expr::truth(Cond::Ne, value.clone(), word(value));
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
                self.write(rt, Expr::constant(address));
                self.ends[usize::from(rt)] = (rt != 0).then_some((address & 3) as u8);
            }
            Op::LoadPc { bytes, signed } => {
                let base = if bytes == 8 { pc & !7 } else { pc };
                let address = base.wrapping_add(imm as u64) & self.addresses();
                let value = Expr::Load {
                    addr: Box::new(Expr::constant(address)),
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
                self.plain(&instruction, pc, false);
            }
            Op::ShiftAdd { double } => {
                let value = Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Shl, self.read(rs), Expr::constant(imm as u64)),
                    self.read(rt),
                );
                let value = if double { value } else { self.word(value) };
                self.write(rd, value);
            }
            Op::SelectZero { zero } => {
                let value = Expr::Select {
                    cond: if zero { Cond::Eq } else { Cond::Ne },
                    lhs: Box::new(self.read(rt)),
                    rhs: Box::new(Expr::constant(0)),
                    then: Box::new(self.read(rs)),
                    els: Box::new(Expr::constant(0)),
                };
                self.write(rd, value);
            }
            Op::Product {
                high,
                signed,
                double: false,
            } => {
                let value = if high {
                    Expr::bin(BinOp::Shr, self.product(rs, rt, signed), Expr::constant(32))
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
                    Expr::bin(op, self.read(rs), self.read(rt))
                } else {
                    let value = Expr::bin(op, self.read_word(rs), self.read_word(rt));
                    if self.wide {
                        sign_extend(value)
                    } else {
                        low(value)
                    }
                };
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
                        Expr::bin(BinOp::Shl, first, Expr::constant(shift)),
                        Expr::bin(BinOp::Shr, second, Expr::constant(bits - shift)),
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
                            Expr::bin(BinOp::Shr, value.clone(), Expr::constant(shift)),
                            Expr::constant(mask),
                        ),
                        Expr::bin(
                            BinOp::Shl,
                            Expr::bin(BinOp::And, value, Expr::constant(mask)),
                            Expr::constant(shift),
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
            _ => {}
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
                    Expr::truth(Cond::Eq, test, Expr::constant(0))
                } else {
                    test
                };
                let ones = if double { u64::MAX } else { WORD };
                let value = choose(test, Expr::constant(ones), Expr::constant(0));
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
                        Expr::constant(0),
                        self.read_float(fs, p),
                    ),
                    FloatChoice::NotZero => choose(
                        bit0(self.read_float(ft, p)),
                        self.read_float(fs, p),
                        Expr::constant(0),
                    ),
                };
                self.write_float(fd, p, value);
            }
            Op::FloatFused { subtract, double } => {
                let p = precision(double);
                let factor = self.read_float(fs, p);
                let factor = if subtract {
                    apply(Operation::FloatNegate(p), vec![factor])
                } else {
                    factor
                };
                let value = apply(
                    Operation::FloatMulAdd(p),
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
            Op::FloatRound { .. } if self.control == super::Control::Unknown => {
                self.unsupported(instruction, pc, Some(vec![self.float_slot(fd)]));
            }
            Op::FloatRound { double } => {
                let p = precision(double);
                let rounding = self.rounding(super::decode::Rounding::Current);
                let value = apply(
                    Operation::FloatRound(p, rounding),
                    vec![self.read_float(fs, p)],
                );
                self.write_float(fd, p, value);
            }
            Op::FloatClass { double } => {
                let p = precision(double);
                let value = class(p, &self.read_float(fs, p));
                self.write_float(fd, p, value);
            }
            _ => {}
        }
    }

    fn compare(&self, compare: Compare, rs: u8, rt: u8) -> (Cond, Expr, Expr) {
        let (a, b) = (self.read(rs), self.read(rt));
        match compare {
            Compare::Equal => (Cond::Eq, a, b),
            Compare::NotEqual => (Cond::Ne, a, b),
            Compare::Less => (Cond::Lt, a, b),
            Compare::GreaterEqual => (Cond::Ge, a, b),
            Compare::LessEqual => (Cond::Le, a, b),
            Compare::Greater => (Cond::Gt, a, b),
            Compare::Below => (Cond::Cc, a, b),
            Compare::AboveEqual => (Cond::Cs, a, b),
            Compare::Overflow => (Cond::Ne, overflows(a, b, self.wide), Expr::constant(0)),
            Compare::NoOverflow => (Cond::Eq, overflows(a, b, self.wide), Expr::constant(0)),
        }
    }

    /// A compact branch, at `pc`. One that links is lifted as two steps:
    /// the first sets `ra` and leaves for the next instruction when the
    /// branch is not taken, the second calls. Returns whether it ends the
    /// block.
    pub(super) fn compact_branch(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let Op::CompactBranch {
            compare,
            link,
            guard,
        } = instruction.op
        else {
            unreachable!("a compact branch")
        };
        let next = pc.wrapping_add(4);
        let Some(target) = text::target(instruction, pc) else {
            return true;
        };
        if link && !guard {
            self.call(Some(target), None);
            return false;
        }
        let (cond, lhs, rhs) = self.compare(compare, instruction.rs, instruction.rt);
        if link {
            self.write(31, Expr::constant(next));
        }
        self.out.stmts.push(Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: if link { cond.invert() } else { cond },
                lhs,
                rhs,
                target: if link { next } else { target },
            },
        });
        true
    }

    /// `bc` and `balc`. Returns whether it ends the block.
    pub(super) fn compact_jump(&mut self, instruction: &Instruction, pc: u64, link: bool) -> bool {
        let target = text::target(instruction, pc);
        if link {
            self.write(31, Expr::constant(pc.wrapping_add(4)));
        }
        let outside = self.image.outside_calls.get(&pc).map(|slot| Expr::Load {
            addr: Box::new(Expr::constant(*slot)),
            width: if self.wide { 8 } else { 4 },
            signed: false,
        });
        match (link, outside) {
            (true, through) => {
                self.call(target.filter(|_| through.is_none()), through);
                false
            }
            (false, Some(through)) => {
                self.tail_call(through);
                true
            }
            (false, None) => {
                match target {
                    Some(target) => self.out.stmts.push(Stmt::branch(target)),
                    None => self.unsupported(instruction, pc, None),
                }
                true
            }
        }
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
            self.write(31, Expr::constant(pc.wrapping_add(4)));
            self.call(None, Some(through));
            return false;
        }
        if imm == 0 && rt == 31 {
            self.out.stmts.push(Stmt::ret(self.returned()));
        } else if imm == 0 && rt == 25 {
            self.tail_call(through);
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
        let Some(target) = text::target(&step.instruction, pc) else {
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
        self.out.stmts.push(Stmt {
            at: None,
            kind: StmtKind::Brif {
                cond: if set { Cond::Ne } else { Cond::Eq },
                lhs,
                rhs: Expr::constant(0),
                target,
            },
        });
    }
}
