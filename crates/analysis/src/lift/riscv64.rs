//! RISC-V has no flags. On RV64GC a 32-bit result is kept sign-extended in its register;
//! on RV32GC each register holds 32 bits, zero-extended, except that sp, and s0 while it
//! holds a frame address, are followed at full width for the stack analysis. A single is
//! kept in the low half of a float register with the high half set.

mod bits;
pub mod decode;
pub mod text;

use decode::{Alu, Atomic, Branch, FloatBinary, FloatCompare, Fused, Instruction, Op, Width, Xlen};
use vlk_arch::arch::RegisterIndex;

use super::calls::{self, bare, links_only};
use super::machine::exclusive;
use super::registers::{self, WORD, low, offset_by, sign_extend};
use super::{Decoded, Machine, float_bits};
use vlk_arch::arch::riscv64::{F0, GP, RA, S0, SP, slot};
use vlk_ir::ir::{
    AtomicOp, BinOp, Cond, Expr, MachineInstruction, Operation, Ordering, RegRef, Rounding, Stmt,
    StmtKind,
};
use vlk_types::types::{CallKind, Convention, Precision};

/// The high half of a float register that holds a single.
pub(crate) const BOXED: u64 = 0xffff_ffff_0000_0000;

/// An instruction, and for a `jalr` right after the `auipc` or `lui` that
/// sets its register, the address the two go to.
pub(super) struct Step {
    instruction: Instruction,
    far: Option<u64>,
}

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    program: &'a vlk_program::program::Program,
    image: &'a vlk_loader::loader::Image,
    xlen: Xlen,
}

fn sign_extend_word(value: Expr) -> Expr {
    sign_extend(value, 4)
}

fn destination(xlen: Xlen, pc: u64, offset: i64) -> u64 {
    xlen.wrap(pc.wrapping_add(offset as u64))
}

/// An operation on RV32's 32-bit operands, zero-extended; the register
/// written keeps the low 32 bits of the result.
fn narrow_alu(op: Alu, a: Expr, b: Expr) -> Expr {
    let count = match b {
        Expr::Const(count, _) => Expr::number(count & 31),
        ref b => Expr::bin(BinOp::And, b.clone(), Expr::number(31)),
    };
    let extend = |value: Expr| Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    };
    let high = |product: Expr| Expr::bin(BinOp::Shr, product, Expr::number(32));
    match op {
        Alu::Add => Expr::bin(BinOp::Add, a, b),
        Alu::Sub => Expr::bin(BinOp::Sub, a, b),
        Alu::ShiftLeft => Expr::bin(BinOp::Shl, a, count),
        Alu::Less => Expr::holds(Cond::Lt, 32, a, b),
        Alu::LessUnsigned => Expr::holds(Cond::Cc, 32, a, b),
        Alu::Xor => Expr::bin(BinOp::Xor, a, b),
        Alu::ShiftRight => Expr::bin(BinOp::Shr, a, count),
        Alu::ShiftRightArithmetic => Expr::op(BinOp::Sar, 32, a, count),
        Alu::Or => Expr::bin(BinOp::Or, a, b),
        Alu::And => Expr::bin(BinOp::And, a, b),
        Alu::Multiply => Expr::bin(BinOp::Mul, a, b),
        Alu::MultiplyHigh => high(Expr::bin(BinOp::Mul, extend(a), extend(b))),
        Alu::MultiplyHighSignedUnsigned => high(Expr::bin(BinOp::Mul, extend(a), b)),
        Alu::MultiplyHighUnsigned => high(Expr::bin(BinOp::Mul, a, b)),
        Alu::Divide => Expr::op(BinOp::DivS, 32, a, b),
        Alu::DivideUnsigned => Expr::bin(BinOp::DivU, a, b),
        Alu::Remainder => Expr::op(BinOp::ModS, 32, a, b),
        Alu::RemainderUnsigned => Expr::bin(BinOp::ModU, a, b),
    }
}

/// The smaller or the larger of two floats as the processor picks it.
fn float_extreme(p: Precision, larger: bool, a: Expr, b: Expr) -> Expr {
    let ordered = float_bits::extreme(p, larger, &a, &b);
    float_bits::unless_nan(p, a, b, ordered)
}

fn precision(precision: decode::Precision) -> Precision {
    match precision {
        decode::Precision::Single => Precision::Single,
        decode::Precision::Double => Precision::Double,
    }
}

/// The rounding a mode field asks for: none for the dynamic mode, that of the
/// control register.
fn rounding(mode: u8) -> Option<Rounding> {
    Some(match mode {
        0 => Rounding::NearestEven,
        1 => Rounding::TowardZero,
        2 => Rounding::Down,
        3 => Rounding::Up,
        4 => Rounding::NearestAway,
        _ => return None,
    })
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a vlk_program::program::Program) -> Self {
        let image = program.image();
        Self {
            out: super::Emitter::default(),
            program,
            image,
            xlen: Xlen::of(image.isa),
        }
    }

    fn narrow(&self) -> bool {
        self.xlen == Xlen::Rv32
    }

    /// A register's value; on RV32 32 bits, but the whole of sp and s0.
    fn read(&self, register: u8) -> Expr {
        match slot(register) {
            None => Expr::number(0),
            Some(GP) if let Some(address) = self.image.global_pointer => Expr::address(address),
            Some(index) => registers::read(self.image.isa, index),
        }
    }

    /// A register's value as an operand of an operation that is not an
    /// addition: on RV32 its 32 bits, sp and s0 included.
    fn operand(&self, register: u8) -> Expr {
        registers::operand(self.image.isa, self.read(register))
    }

    fn write(&mut self, register: u8, value: Expr) {
        let Some(index) = slot(register) else {
            return;
        };
        let value = registers::kept(self.image.isa, index, value);
        self.out
            .stmts
            .push(Stmt::assign(RegRef { index, width: 64 }, value));
    }

    fn address(&self, base: u8, offset: i64) -> Expr {
        match slot(base) {
            Some(index)
                if self.narrow()
                    && !vlk_arch::arch::frame_registers(vlk_base::target::Isa::RiscV32)
                        .contains(&index) =>
            {
                low(offset_by(self.read(base), offset))
            }
            _ => Expr::bin(BinOp::Add, self.read(base), Expr::number(offset as u64)),
        }
    }

    /// Where the jump or branch at `pc` goes: in an object, where its relocation says.
    fn target_of(&self, pc: u64, offset: i64) -> u64 {
        let relocated = self.image.relocations.get(&pc);
        relocated.map_or_else(|| self.destination(pc, offset), |target| *target)
    }

    fn destination(&self, pc: u64, offset: i64) -> u64 {
        destination(self.xlen, pc, offset)
    }

    fn read_float(register: u8, precision: Precision) -> Expr {
        let whole = Expr::reg(F0 + RegisterIndex::from(register & 31), 64);
        match precision {
            Precision::Double => whole,
            Precision::Single => low(whole),
        }
    }

    fn write_float(&mut self, register: u8, precision: Precision, value: Expr) {
        let value = match precision {
            Precision::Double => value,
            Precision::Single => Expr::bin(BinOp::Or, value, Expr::number(BOXED)),
        };
        self.out.stmts.push(Stmt::assign(
            RegRef {
                index: F0 + RegisterIndex::from(register & 31),
                width: 64,
            },
            value,
        ));
    }

    fn unsupported(&mut self, instruction: &Instruction, pc: u64, writes: Vec<RegisterIndex>) {
        self.out.stmts.push(Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: format!("{} at 0x{pc:x}", text::text(instruction, pc)),
                writes: Some(writes),
                reads: None,
            },
        });
    }

    fn hold(&mut self, value: Expr) -> Expr {
        self.out.stmts.push(Stmt::assign(
            RegRef {
                index: vlk_ir::ir::EXCHANGE,
                width: 64,
            },
            value,
        ));
        Expr::reg(vlk_ir::ir::EXCHANGE, 64)
    }

    fn alu(&self, op: Alu, word: bool, a: Expr, b: Expr) -> Expr {
        if word {
            let count = || Expr::bin(BinOp::And, b.clone(), Expr::number(31));
            let narrow = |op, a, b| sign_extend_word(super::operation(op, 32, a, b));
            return match op {
                Alu::Add => narrow(BinOp::Add, a, b),
                Alu::Sub => narrow(BinOp::Sub, a, b),
                Alu::Multiply => narrow(BinOp::Mul, a, b),
                Alu::ShiftLeft => narrow(BinOp::Shl, a, count()),
                Alu::ShiftRight => narrow(BinOp::Shr, low(a), count()),
                // Shifting the sign-extended word keeps the shift from
                // depending on the width of the count.
                Alu::ShiftRightArithmetic => {
                    sign_extend_word(Expr::op(BinOp::Sar, 64, sign_extend_word(a), count()))
                }
                Alu::Divide => narrow(BinOp::DivS, low(a), low(b)),
                Alu::DivideUnsigned => narrow(BinOp::DivU, low(a), low(b)),
                Alu::Remainder => narrow(BinOp::ModS, low(a), low(b)),
                Alu::RemainderUnsigned => narrow(BinOp::ModU, low(a), low(b)),
                Alu::Less
                | Alu::LessUnsigned
                | Alu::Xor
                | Alu::Or
                | Alu::And
                | Alu::MultiplyHigh
                | Alu::MultiplyHighSignedUnsigned
                | Alu::MultiplyHighUnsigned => unreachable!("a word form of {op:?}"),
            };
        }
        match op {
            Alu::Add => Expr::bin(BinOp::Add, a, b),
            Alu::Sub => Expr::bin(BinOp::Sub, a, b),
            Alu::ShiftLeft => Expr::bin(BinOp::Shl, a, b),
            Alu::Less => Expr::holds(Cond::Lt, 64, a, b),
            Alu::LessUnsigned => Expr::holds(Cond::Cc, 64, a, b),
            Alu::Xor => Expr::bin(BinOp::Xor, a, b),
            Alu::ShiftRight => Expr::bin(BinOp::Shr, a, b),
            Alu::ShiftRightArithmetic => Expr::op(BinOp::Sar, 64, a, b),
            Alu::Or => Expr::bin(BinOp::Or, a, b),
            Alu::And => Expr::bin(BinOp::And, a, b),
            Alu::Multiply => Expr::bin(BinOp::Mul, a, b),
            Alu::MultiplyHigh => Expr::bin(BinOp::MulHighS, a, b),
            Alu::MultiplyHighUnsigned => Expr::bin(BinOp::MulHigh, a, b),
            // The unsigned high product, less the second operand where the
            // first is negative.
            Alu::MultiplyHighSignedUnsigned => Expr::bin(
                BinOp::Sub,
                Expr::bin(BinOp::MulHigh, a.clone(), b.clone()),
                Expr::bin(BinOp::And, Expr::op(BinOp::Sar, 64, a, Expr::number(63)), b),
            ),
            Alu::Divide => Expr::op(BinOp::DivS, 64, a, b),
            Alu::DivideUnsigned => Expr::bin(BinOp::DivU, a, b),
            Alu::Remainder => Expr::op(BinOp::ModS, 64, a, b),
            Alu::RemainderUnsigned => Expr::bin(BinOp::ModU, a, b),
        }
    }

    fn link(&mut self, register: u8, next: u64) {
        self.write(register, Expr::address(next));
    }

    fn call(&mut self, target: Option<u64>, through: Option<Expr>) {
        self.out
            .stmts
            .extend(calls::bare_through(self.program, target, through));
    }

    fn float(&mut self, instruction: &Instruction, pc: u64) {
        let Instruction {
            op,
            rd,
            rs1,
            rs2,
            rs3,
            imm,
            rounding: mode,
            ..
        } = *instruction;
        let apply = |op: Operation, args| {
            let op = match rounding(mode) {
                Some(rounding) => op.rounded(rounding),
                None => self.out.rounded(op),
            };
            Expr::apply(op, args)
        };
        match op {
            Op::FloatLoad(p) => {
                let p = precision(p);
                let value = Expr::Load {
                    addr: Box::new(self.address(rs1, imm)),
                    width: p.bits() / 8,
                    signed: false,
                };
                self.write_float(rd, p, value);
            }
            Op::FloatStore(p) => {
                let p = precision(p);
                self.out.stmts.push(Stmt::store(
                    self.address(rs1, imm),
                    Self::read_float(rs2, p),
                    p.bits() / 8,
                ));
            }
            Op::Fused { op, precision: p } => {
                let p = precision(p);
                let negate = |value: Expr| apply(Operation::FloatNegate(p), vec![value]);
                let (a, b, c) = (
                    Self::read_float(rs1, p),
                    Self::read_float(rs2, p),
                    Self::read_float(rs3, p),
                );
                let (a, c) = match op {
                    Fused::MultiplyAdd => (a, c),
                    Fused::MultiplySub => (a, negate(c)),
                    Fused::NegatedMultiplySub => (negate(a), c),
                    Fused::NegatedMultiplyAdd => (negate(a), negate(c)),
                };
                let value = apply(Operation::FloatMulAdd(p), vec![a, b, c]);
                self.write_float(rd, p, value);
            }
            Op::FloatBinary { op, precision: p } => {
                let p = precision(p);
                let (a, b) = (Self::read_float(rs1, p), Self::read_float(rs2, p));
                let sign = Expr::number(match p {
                    Precision::Single => 0x8000_0000,
                    Precision::Double => 0x8000_0000_0000_0000,
                });
                let magnitude = Expr::number(match p {
                    Precision::Single => 0x7fff_ffff,
                    Precision::Double => 0x7fff_ffff_ffff_ffff,
                });
                let arithmetic = |operation| apply(operation, vec![a.clone(), b.clone()]);
                let value = match op {
                    FloatBinary::Add => arithmetic(Operation::FloatAdd(p)),
                    FloatBinary::Sub => arithmetic(Operation::FloatSub(p)),
                    FloatBinary::Multiply => arithmetic(Operation::FloatMul(p)),
                    FloatBinary::Divide => arithmetic(Operation::FloatDiv(p)),
                    FloatBinary::Min => float_extreme(p, false, a, b),
                    FloatBinary::Max => float_extreme(p, true, a, b),
                    FloatBinary::Sign if rs1 == rs2 => a,
                    FloatBinary::SignNegated if rs1 == rs2 => {
                        apply(Operation::FloatNegate(p), vec![a])
                    }
                    FloatBinary::SignXor if rs1 == rs2 => apply(Operation::FloatAbs(p), vec![a]),
                    FloatBinary::Sign => Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::And, a, magnitude),
                        Expr::bin(BinOp::And, b, sign),
                    ),
                    FloatBinary::SignNegated => Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::And, a, magnitude),
                        Expr::bin(BinOp::Xor, Expr::bin(BinOp::And, b, sign.clone()), sign),
                    ),
                    FloatBinary::SignXor => {
                        Expr::bin(BinOp::Xor, a, Expr::bin(BinOp::And, b, sign))
                    }
                };
                self.write_float(rd, p, value);
            }
            Op::FloatSqrt(p) => {
                let p = precision(p);
                let value = apply(Operation::FloatSqrt(p), vec![Self::read_float(rs1, p)]);
                self.write_float(rd, p, value);
            }
            Op::FloatCompare { op, precision: p } => {
                let p = precision(p);
                let operation = match op {
                    FloatCompare::Equal => Operation::FloatEqual(p),
                    FloatCompare::Less => Operation::FloatLess(p),
                    FloatCompare::LessEqual => Operation::FloatLessEqual(p),
                };
                let value = apply(
                    operation,
                    vec![Self::read_float(rs1, p), Self::read_float(rs2, p)],
                );
                self.write(rd, value);
            }
            Op::FloatConvert { to } => {
                let to = precision(to);
                let from = match to {
                    Precision::Single => Precision::Double,
                    Precision::Double => Precision::Single,
                };
                let value = apply(
                    Operation::FloatConvert { from, to },
                    vec![Self::read_float(rs1, from)],
                );
                self.write_float(rd, to, value);
            }
            Op::FloatToInt { from, word, signed } => {
                let from = precision(from);
                let value = apply(
                    Operation::FloatToInt {
                        signed,
                        bits: if word { 32 } else { 64 },
                        from,
                        invalid: vlk_ir::ir::Unrepresentable::saturating(
                            vlk_ir::ir::Limit::Greatest,
                        ),
                        rounding: rounding(mode).unwrap_or_else(|| self.out.current_rounding()),
                    },
                    vec![Self::read_float(rs1, from)],
                );
                let value = if word && !self.narrow() {
                    sign_extend_word(value)
                } else {
                    value
                };
                self.write(rd, value);
            }
            Op::IntToFloat { to, word, signed } => {
                let to = precision(to);
                let source = if word && !self.narrow() {
                    low(self.read(rs1))
                } else {
                    self.operand(rs1)
                };
                let value = apply(
                    Operation::IntToFloat {
                        signed,
                        bits: if word { 32 } else { 64 },
                        to,
                    },
                    vec![source],
                );
                self.write_float(rd, to, value);
            }
            Op::FloatBits(p) => {
                let p = precision(p);
                let value = match p {
                    Precision::Single if !self.narrow() => {
                        sign_extend_word(Self::read_float(rs1, p))
                    }
                    _ => Self::read_float(rs1, p),
                };
                self.write(rd, value);
            }
            Op::BitsToFloat(p) => {
                let p = precision(p);
                let value = match p {
                    Precision::Double => self.read(rs1),
                    Precision::Single if self.narrow() => self.operand(rs1),
                    Precision::Single => low(self.read(rs1)),
                };
                self.write_float(rd, p, value);
            }
            Op::FloatClass(p) => {
                let p = precision(p);
                let value =
                    float_bits::class(p, &Self::read_float(rs1, p), [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
                self.write(rd, value);
            }
            _ => self.unsupported(instruction, pc, vec![F0 + RegisterIndex::from(rd)]),
        }
    }

    fn atomic(&mut self, instruction: &Instruction) {
        let Instruction {
            op,
            rd,
            rs1,
            rs2,
            rounding: order,
            ..
        } = *instruction;
        let output = RegRef {
            index: vlk_ir::ir::temporaries::RISCV_OUTPUT,
            width: 64,
        };
        let address = self.read(rs1);
        let narrow = self.narrow();
        let extend = |width: Width, value: Expr| match width {
            Width::Word if !narrow => sign_extend_word(value),
            _ => value,
        };
        let operand = |width: Width, value: Expr| match width {
            Width::Word if !narrow => low(value),
            _ => value,
        };
        match op {
            Op::LoadReserved(width) => {
                self.out.stmts.push(exclusive(
                    address,
                    None,
                    width.bytes(),
                    order != 0,
                    output.index,
                ));
                self.write(rd, extend(width, Expr::reg(output.index, 64)));
            }
            Op::StoreConditional(width) => {
                let value = operand(width, self.operand(rs2));
                self.out.stmts.push(exclusive(
                    address,
                    Some(value),
                    width.bytes(),
                    order != 0,
                    output.index,
                ));
                self.write(rd, Expr::reg(output.index, 64));
            }
            Op::Atomic { op, width } => {
                let op = match op {
                    Atomic::Swap => AtomicOp::Exchange,
                    Atomic::Add => AtomicOp::Add,
                    Atomic::Xor => AtomicOp::Xor,
                    Atomic::And => AtomicOp::And,
                    Atomic::Or => AtomicOp::Or,
                    Atomic::Min => AtomicOp::Min,
                    Atomic::Max => AtomicOp::Max,
                    Atomic::MinUnsigned => AtomicOp::MinUnsigned,
                    Atomic::MaxUnsigned => AtomicOp::MaxUnsigned,
                };
                let ordering = match order & 3 {
                    0 => Ordering::Relaxed,
                    1 => Ordering::Release,
                    2 => Ordering::Acquire,
                    _ => Ordering::AcqRel,
                };
                let value = operand(width, self.operand(rs2));
                self.out.stmts.push(Stmt::machine(
                    MachineInstruction::Atomic {
                        op,
                        width: width.bytes(),
                        ordering,
                    },
                    vec![address, value],
                    vec![RegRef {
                        index: output.index,
                        width: width.bytes() * 8,
                    }],
                ));
                self.write(
                    rd,
                    extend(width, Expr::reg(output.index, width.bytes() * 8)),
                );
            }
            _ => unreachable!("an atomic operation"),
        }
    }

    /// A jump, a call or a return. Returns whether it ends the block.
    fn jump(&mut self, step: &Step, pc: u64) -> bool {
        let Instruction {
            op,
            rd,
            rs1,
            imm,
            length,
            ..
        } = step.instruction;
        let next = pc.wrapping_add(u64::from(length));
        if op == Op::Jal {
            let target = self.target_of(pc, imm);
            if rd == 0 {
                // A jump the linker has yet to fill in encodes its own address, and is a
                // tail call; any other to itself is an endless loop.
                if target == pc && self.image.awaits_target(pc) {
                    self.out.stmts.extend([
                        bare(CallKind::Tail, self.program, None),
                        Stmt::ret(Expr::reg(
                            vlk_arch::arch::RETURN,
                            if self.narrow() { 32 } else { 64 },
                        )),
                    ]);
                    return true;
                }
                self.out.stmts.push(Stmt::branch(target));
                return true;
            }
            self.link(rd, next);
            if !links_only(self.image, target, next) {
                self.call(Some(target), None);
            }
            return false;
        }
        // A jump goes to a known place only where the instructions alone show it; a
        // call through a register is completed when the block is built.
        let outside = self
            .image
            .relocations
            .get(&pc.wrapping_sub(4))
            .copied()
            .filter(|_| self.image.relocatable && step.far.is_some());
        let known = outside.or(step.far);
        if rd == 0 {
            if slot(rs1) == Some(RA) && imm == 0 {
                self.out.stmts.push(Stmt::ret(Expr::reg(
                    vlk_arch::arch::RETURN,
                    if self.narrow() { 32 } else { 64 },
                )));
            } else if let Some(target) = known {
                self.out.stmts.push(Stmt::branch(target));
            } else {
                self.out.stmts.push(Stmt::jump(self.address(rs1, imm)));
            }
            return true;
        }
        if let Some(target) = known {
            self.link(rd, next);
            if !links_only(self.image, target, next) {
                self.call(Some(target), None);
            }
            return false;
        }
        // `jalr ra, 0(ra)` calls the address ra held before the link.
        let through = self.address(rs1, imm);
        let through = if rs1 == rd {
            self.hold(through)
        } else {
            through
        };
        self.link(rd, next);
        self.call(None, Some(through));
        false
    }

    /// A read or a change of a control and status register.
    fn status(&mut self, instruction: &Instruction, op: decode::Csr, immediate: bool) {
        let Instruction { rd, rs1, imm, .. } = *instruction;
        let change = match op {
            decode::Csr::Write => 1,
            decode::Csr::Set => 2,
            decode::Csr::Clear => 3,
        };
        // Setting or clearing no bits only reads the register.
        let reads_only = change != 1 && rs1 == 0;
        let inputs = if reads_only {
            Vec::new()
        } else if immediate {
            vec![Expr::number(u64::from(rs1))]
        } else {
            vec![self.operand(rs1)]
        };
        let output = RegRef {
            index: vlk_ir::ir::temporaries::RISCV_OUTPUT,
            width: 64,
        };
        // A read with no destination still happens when nothing
        // is written, so that the statement has an effect to show.
        let outputs = if rd != 0 || reads_only {
            vec![output]
        } else {
            Vec::new()
        };
        self.out.stmts.push(Stmt::machine(
            MachineInstruction::RiscvCsr {
                register: imm as u16,
                change,
            },
            inputs,
            outputs,
        ));
        self.write(rd, Expr::reg(output.index, 64));
    }

    fn instruction(&mut self, step: &Step, pc: u64) -> bool {
        let instruction = &step.instruction;
        let Instruction {
            op,
            rd,
            rs1,
            rs2,
            imm,
            ..
        } = *instruction;
        match op {
            Op::Lui => {
                self.write(rd, Expr::number(imm as u64));
            }
            Op::Auipc => {
                let value = self.destination(pc, imm);
                self.write(rd, Expr::address(value));
            }
            Op::Jal | Op::Jalr => return self.jump(step, pc),
            Op::Branch(branch) => {
                let cond = match branch {
                    Branch::Equal => Cond::Eq,
                    Branch::NotEqual => Cond::Ne,
                    Branch::Less => Cond::Lt,
                    Branch::GreaterEqual => Cond::Ge,
                    Branch::LessUnsigned => Cond::Cc,
                    Branch::GreaterEqualUnsigned => Cond::Cs,
                };
                self.out.stmts.push(Stmt::branch_if(
                    cond,
                    if self.narrow() { 32 } else { 64 },
                    self.operand(rs1),
                    self.operand(rs2),
                    self.target_of(pc, imm),
                ));
                return true;
            }
            Op::Load { width, signed } => {
                let value = Expr::Load {
                    addr: Box::new(self.address(rs1, imm)),
                    width: width.bytes(),
                    signed: signed
                        && width != Width::Double
                        && !(self.narrow() && width == Width::Word),
                };
                self.write(rd, value);
            }
            Op::Store(width) => {
                let value = match width {
                    Width::Double => self.read(rs2),
                    _ if self.narrow() => self.operand(rs2),
                    _ => low(self.read(rs2)),
                };
                self.out
                    .stmts
                    .push(Stmt::store(self.address(rs1, imm), value, width.bytes()));
            }
            Op::Immediate { op, .. } if self.narrow() => {
                let value = match op {
                    Alu::Add if rs1 == 0 => Expr::number(imm as u64 & WORD),
                    Alu::Add if matches!(slot(rs1), Some(SP | S0)) => {
                        Expr::bin(BinOp::Add, self.read(rs1), Expr::number(imm as u64))
                    }
                    Alu::Add if imm == 0 => self.read(rs1),
                    Alu::Add => offset_by(self.read(rs1), imm),
                    _ => narrow_alu(op, self.operand(rs1), Expr::number(imm as u64 & WORD)),
                };
                self.write(rd, value);
            }
            Op::Register { op, .. } if self.narrow() => {
                let value = match op {
                    Alu::Add | Alu::Sub => narrow_alu(op, self.read(rs1), self.read(rs2)),
                    _ => narrow_alu(op, self.operand(rs1), self.operand(rs2)),
                };
                self.write(rd, value);
            }
            Op::Immediate { op, word } => {
                let value = if word && op == Alu::Add && imm == 0 {
                    sign_extend_word(self.read(rs1))
                } else {
                    self.alu(op, word, self.read(rs1), Expr::number(imm as u64))
                };
                self.write(rd, value);
            }
            Op::Register { op, word } => {
                let value = self.alu(op, word, self.read(rs1), self.read(rs2));
                self.write(rd, value);
            }
            Op::Fence => {
                let (before, after) = (instruction.imm >> 4 & 15, instruction.imm & 15);
                match (before, after) {
                    // A hint.
                    (0, _) | (_, 0) => {}
                    _ if instruction.imm == 0x833 => self.out.fence(Ordering::AcqRel),
                    // Reads before, or writes after, of memory alone.
                    (2, 1..=3) => self.out.fence(Ordering::Acquire),
                    (1..=3, 1) => self.out.fence(Ordering::Release),
                    _ => self.out.fence(Ordering::SeqCst),
                }
            }
            Op::FenceInstructions => {}
            Op::Ecall => {
                self.out.stmts.push(calls::syscall(
                    Convention::SyscallRiscv,
                    self.image.isa,
                    None,
                ));
            }
            Op::Bits { op, extent, second } => self.bits(instruction, op, extent, second),
            Op::Unknown => self.out.stmts.push(super::undecodable(pc)),
            Op::Csr { op, immediate } if !instruction.always_traps() => {
                self.status(instruction, op, immediate);
            }
            Op::Ebreak | Op::Illegal | Op::Csr { .. } => {
                self.out.stmts.push(Stmt::trap());
                return true;
            }
            Op::LoadReserved(_) | Op::StoreConditional(_) | Op::Atomic { .. } => {
                self.atomic(instruction);
            }
            Op::FloatLoad(_)
            | Op::FloatStore(_)
            | Op::Fused { .. }
            | Op::FloatBinary { .. }
            | Op::FloatSqrt(_)
            | Op::FloatCompare { .. }
            | Op::FloatConvert { .. }
            | Op::FloatToInt { .. }
            | Op::IntToFloat { .. }
            | Op::FloatBits(_)
            | Op::BitsToFloat(_)
            | Op::FloatClass(_) => {
                let from = self.out.stmts.len();
                self.float(instruction, pc);
                if let Some(writes) = self.out.take_unrounded(from) {
                    self.unsupported(instruction, pc, writes);
                }
            }
        }
        false
    }
}

pub(super) fn decode_known(
    bytes: &[u8],
    addr: u64,
    xlen: Xlen,
) -> (Vec<Decoded<Step>>, Option<String>) {
    let (decoded, stop) = decode_steps(bytes, addr, xlen);
    let (decoded, _) = super::known(decoded, |step| step.instruction.op == Op::Unknown);
    (decoded, stop)
}

pub(super) fn decode_steps(
    bytes: &[u8],
    addr: u64,
    xlen: Xlen,
) -> (Vec<Decoded<Step>>, Option<String>) {
    let mut decoded = Vec::new();
    let mut offset = 0;
    let mut upper: Option<(u8, u64)> = None;
    while offset < bytes.len() {
        let pc = addr.wrapping_add(offset as u64);
        let Some(instruction) = decode::decode(&bytes[offset..], xlen).or_else(|| {
            let low = u16::from_le_bytes(*bytes[offset..].first_chunk()?);
            decode::undecoded(low)
                .filter(|unknown| offset + usize::from(unknown.length) <= bytes.len())
        }) else {
            return (
                decoded,
                Some(format!("undecodable instruction at 0x{pc:x}")),
            );
        };
        let length = usize::from(instruction.length);
        let Some(next) = pc.checked_add(length as u64) else {
            return (
                decoded,
                Some(format!("instruction address overflows at 0x{pc:x}")),
            );
        };
        let held = upper.take();
        let mut far = None;
        match instruction.op {
            Op::Auipc => upper = Some((instruction.rd, destination(xlen, pc, instruction.imm))),
            Op::Lui => upper = Some((instruction.rd, destination(xlen, 0, instruction.imm))),
            Op::Jalr => {
                if let Some((register, value)) = held
                    && register == instruction.rs1
                    && register != 0
                {
                    far = Some(destination(xlen, value, instruction.imm));
                }
            }
            _ => {}
        }
        decoded.push(Decoded {
            pc,
            next,
            instruction: Step { instruction, far },
        });
        offset += length;
    }
    (decoded, None)
}

impl Machine for Lifter<'_> {
    type Instruction = Step;

    fn finish(&self, blocks: &mut Vec<vlk_ir::ir::Block>) {
        let observed = vlk_ir::ir::temporaries::EXCLUSIVE_OBSERVED;
        super::exclusive_loops::recover(blocks, observed, self.image.isa);
    }

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    fn branch_target(&self, step: &Step, pc: u64) -> Option<u64> {
        let instruction = &step.instruction;
        match instruction.op {
            Op::Jal if instruction.rd == 0 => Some(self.target_of(pc, instruction.imm)),
            Op::Jalr if instruction.rd == 0 => step.far,
            Op::Branch(_) => Some(self.target_of(pc, instruction.imm)),
            _ => None,
        }
    }

    fn step(&mut self, instruction: &Step, pc: u64) -> bool {
        self.instruction(instruction, pc)
    }
}

mod starts;

pub(super) use starts::units;
pub(crate) use starts::{global_pointer_at_entry, opens};
#[cfg(test)]
mod tests;
