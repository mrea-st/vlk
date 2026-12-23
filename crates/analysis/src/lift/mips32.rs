//! Lifting of MIPS32 and MIPS64 releases 2 and 6. A transfer runs the
//! instruction after it, its delay slot, before control leaves; the two are
//! lifted together, the slot first. Release 6 adds compact transfers, which
//! have no slot. A MIPS32 register holds 32 bits, zero-extended, except that
//! sp and fp are followed at full width for the stack analysis; a MIPS64
//! register holds 64 bits, and the word instructions leave their result
//! sign-extended.

pub mod decode;
mod release6;
mod starts;
mod steps;
pub mod text;

pub(crate) use starts::function_loads;
pub(super) use starts::units;
pub(super) use steps::decode_ordered;

use decode::{Alu, Branch, FloatFormat, FloatOp, FloatTest, Instruction, Op, Rounding, Trap};

use super::Machine;
use super::calls::{self, links_only};
use super::constants::{Known, Rules};
use super::machine::exclusive;
use super::registers::{self, WORD, is_frame_address, low, offset_by};
use steps::written_register;
use vlk_arch::arch::mips32::{F0, F1, FLAG0, FP, GP, HI, LO, RA, SP, THREAD, slot};
use vlk_arch::arch::mips64;
use vlk_ir::ir::{
    BinOp, Cond, Expr, MachineInstruction, Operation, Ordering, RegRef, Stmt, StmtKind,
};
use vlk_types::types::{CallKind, Convention, Precision};

/// The registers that hold a branch's operands while its delay slot,
/// which may write the registers they were read from, runs.
const HELD: [u16; 2] = vlk_ir::ir::temporaries::MIPS_HELD;
const HALF_ADDRESS: u16 = vlk_ir::ir::temporaries::MIPS_HALF_ADDRESS;
const SWAPPED: u16 = vlk_ir::ir::temporaries::MIPS_SWAPPED;

pub(super) struct Step {
    instruction: Instruction,
    /// The delay slot of a transfer, lifted before the transfer leaves.
    slot: Option<Instruction>,
    /// For the delay slot of a branch that skips it when not taken: where
    /// the branch goes once the slot has run.
    then: Option<u64>,
    unaligned: bool,
    /// The pairs of float registers, a bit each, that the code uses for
    /// more than a single in the even register.
    shared_pairs: u16,
}

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    program: &'a vlk_program::program::Program,
    image: &'a vlk_loader::loader::Image,
    /// The function's start, which t9 holds on entry to position-
    /// independent code.
    start: u64,
    big: bool,
    /// MIPS64 code, whose registers hold 64 bits and whose float
    /// registers each hold a double.
    wide: bool,
    /// Float registers that pair up to hold a double, as on MIPS32 where
    /// each holds 32 bits.
    paired: bool,
    shared_pairs: u16,
    /// What the block has left in the low two bits of the float control
    /// register, which say how a conversion rounds.
    control: Control,
    /// The low two bits a register is known to hold where its whole value
    /// is not, as after `ori` with 3.
    ends: [Option<u8>; 32],
    /// The registers this block set to the stack or frame pointer plus an
    /// offset, so that a sum taken from one is that pointer's too.
    frame: [Option<(u8, i64)>; 32],
    /// The register that held the divisor of the last division, while it
    /// still does.
    divisor: Option<u8>,
}

fn apply(op: Operation, args: Vec<Expr>) -> Expr {
    Expr::Apply { op, args }
}

fn sign_extend(value: Expr) -> Expr {
    registers::sign_extend(value, 4)
}

fn precision(double: bool) -> Precision {
    if double {
        Precision::Double
    } else {
        Precision::Single
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Control {
    Unwritten,
    /// Written with these two bits: 0 to the nearest, 1 toward zero, 2 up,
    /// 3 down.
    Rounds(u8),
    Unknown,
}

/// `size` one bits, up to 64.
fn low_bits(size: u8) -> u64 {
    u64::MAX >> (64 - size)
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a vlk_program::program::Program, start: u64) -> Self {
        let image = program.image();
        Self {
            out: super::Emitter::default(),
            program,
            image,
            start,
            big: image.byte_order() == Some(object::Endianness::Big),
            wide: image.isa == vlk_base::target::Isa::Mips64,
            paired: image.isa == vlk_base::target::Isa::Mips32 && !image.mips_wide_floats,
            shared_pairs: u16::MAX,
            control: Control::Unwritten,
            ends: [None; 32],
            frame: [None; 32],
            divisor: None,
        }
    }

    /// A register's value: on MIPS32 32 bits, except the stack and frame
    /// pointers, which the stack analysis follows at full width.
    fn read(&self, register: u8) -> Expr {
        match slot(register) {
            None => Expr::constant(0),
            Some(index) => registers::read(self.image.isa, index),
        }
    }

    /// What a word instruction leaves of a 32-bit result: on MIPS64 its
    /// sign extension.
    fn word(&self, value: Expr) -> Expr {
        if self.wide { sign_extend(value) } else { value }
    }

    /// The low 32 bits of a register, as a word instruction reads them.
    fn read_word(&self, register: u8) -> Expr {
        if self.wide {
            low(self.read(register))
        } else {
            self.read(register)
        }
    }

    fn float_slot(&self, register: i64) -> u16 {
        let register = (register & 31) as u16;
        if self.wide {
            mips64::F0 + register
        } else if self.paired || register & 1 == 0 {
            F0 + register / 2
        } else {
            F1 + register / 2
        }
    }

    /// A float register's value: where registers pair up a double is the
    /// whole pair, a single the half the register is; elsewhere a single is
    /// the low half of its register.
    fn read_float(&self, register: i64, p: Precision) -> Expr {
        let whole = Expr::reg(self.float_slot(register), 64);
        match p {
            Precision::Double => whole,
            Precision::Single if self.paired && register & 1 == 1 => {
                Expr::bin(BinOp::Shr, whole, Expr::constant(32))
            }
            Precision::Single => low(whole),
        }
    }

    fn flag_slot(&self, flag: u8) -> u16 {
        let first = if self.wide { mips64::FLAG0 } else { FLAG0 };
        first + u16::from(flag & 7)
    }

    fn flag(&self, flag: u8) -> Expr {
        Expr::reg(self.flag_slot(flag), 64)
    }

    fn assign_slot(&mut self, index: u16, value: Expr) {
        self.out
            .stmts
            .push(Stmt::assign(RegRef { index, width: 64 }, value));
    }

    fn write(&mut self, register: u8, value: Expr) {
        self.write_value(register, value, false);
    }

    /// Writes `value` to `register`; on MIPS32 the register keeps its low
    /// 32 bits unless it is a frame address: one the stack or frame pointer
    /// gives itself or the other, or `frame` says.
    fn write_value(&mut self, register: u8, value: Expr, frame: bool) {
        self.ends[usize::from(register & 31)] = None;
        self.frame[usize::from(register & 31)] = None;
        self.divisor.take_if(|divisor| *divisor == register);
        if matches!(slot(register), Some(SP | FP)) {
            for entry in &mut self.frame {
                if entry.is_some_and(|(base, _)| base == register) {
                    *entry = None;
                }
            }
        }
        let Some(index) = slot(register) else {
            return;
        };
        if self.wide {
            self.assign_slot(index, value);
            return;
        }
        let frame = frame || is_frame_address(self.image.isa, index, &value);
        let value = if frame { value } else { low(value) };
        self.assign_slot(index, value);
    }

    fn address(&self, base: u8, offset: i64) -> Expr {
        match slot(base) {
            Some(SP | FP) => Expr::bin(BinOp::Add, self.read(base), Expr::constant(offset as u64)),
            // The whole of a stack address a register holds.
            Some(index) if !self.wide && self.frame_offset(base).is_some() => Expr::bin(
                BinOp::Add,
                Expr::reg(index, 64),
                Expr::constant(offset as u64),
            ),
            _ if self.wide => offset_by(self.read(base), offset),
            _ => low(offset_by(self.read(base), offset)),
        }
    }

    fn unsupported(&mut self, instruction: &Instruction, pc: u64, writes: Option<Vec<u16>>) {
        self.out.stmts.push(Stmt {
            at: None,
            kind: StmtKind::Unsupported {
                text: format!("{} at 0x{pc:x}", text::text(instruction, pc)),
                writes,
            },
        });
    }

    fn ends(&self, register: u8) -> Option<u8> {
        if register == 0 {
            return Some(0);
        }
        self.ends[usize::from(register)]
    }

    fn forget(&mut self) {
        self.control = Control::Unwritten;
        self.ends = [None; 32];
        self.frame = [None; 32];
        self.divisor = None;
    }

    /// The stack or frame pointer a register holds plus an offset.
    fn frame_offset(&self, register: u8) -> Option<(u8, i64)> {
        match slot(register) {
            Some(SP | FP) => Some((register, 0)),
            Some(_) => self.frame[usize::from(register & 31)],
            None => None,
        }
    }

    /// On MIPS32, the stack pointer plus an offset that `source` holds,
    /// where `register`, written from it, is neither the stack nor the frame
    /// pointer, whose writes keep their own rule. The frame pointer may hold
    /// any value once a function does not use it for the frame, so only the
    /// stack pointer's sums are addresses that do not wrap.
    fn stack_address(&self, register: u8, source: u8) -> Option<(u8, i64)> {
        if matches!(slot(register), Some(SP | FP) | None) {
            return None;
        }
        self.frame_offset(source)
            .filter(|(base, _)| slot(*base) == Some(SP))
    }

    /// Writes `base + offset` to `register` where `base` is the stack or
    /// frame pointer.
    fn write_frame(&mut self, register: u8, (base, offset): (u8, i64)) {
        let value = Expr::bin(BinOp::Add, self.read(base), Expr::constant(offset as u64));
        self.write_value(register, value, true);
        if !matches!(slot(register), Some(SP | FP) | None) {
            self.frame[usize::from(register & 31)] = Some((base, offset));
        }
    }

    fn alu(&self, op: Alu, a: Expr, b: Expr) -> Expr {
        let ones = if self.wide { u64::MAX } else { WORD };
        match op {
            Alu::Add => Expr::bin(BinOp::Add, a, b),
            Alu::Sub => Expr::bin(BinOp::Sub, a, b),
            Alu::And => Expr::bin(BinOp::And, a, b),
            Alu::Or => Expr::bin(BinOp::Or, a, b),
            Alu::Xor => Expr::bin(BinOp::Xor, a, b),
            Alu::Nor => Expr::bin(BinOp::Xor, Expr::bin(BinOp::Or, a, b), Expr::constant(ones)),
            Alu::Less => Expr::truth(Cond::Lt, a, b),
            // Below zero's other side, or below one: a test for zero.
            Alu::LessUnsigned if a == Expr::constant(0) => Expr::truth(Cond::Ne, b, a),
            Alu::LessUnsigned if b == Expr::constant(1) => {
                Expr::truth(Cond::Eq, a, Expr::constant(0))
            }
            Alu::LessUnsigned => Expr::truth(Cond::Cc, a, b),
            Alu::ShiftLeft => Expr::bin(BinOp::Shl, a, b),
            Alu::ShiftRight => Expr::bin(BinOp::Shr, a, b),
            Alu::ShiftRightArithmetic => Expr::bin(BinOp::Sar, a, b),
            Alu::Rotate => super::rotate(a, b, 32, true),
        }
    }

    fn product(&self, rs: u8, rt: u8, signed: bool) -> Expr {
        let operand = |register: u8| {
            let value = self.read_word(register);
            if signed { sign_extend(value) } else { value }
        };
        Expr::bin(BinOp::Mul, operand(rs), operand(rt))
    }

    fn set_wide(&mut self, value: Expr) {
        // The value is read twice: hold it so that it is computed once.
        self.assign_slot(vlk_ir::ir::EXCHANGE, value);
        let held = Expr::reg(vlk_ir::ir::EXCHANGE, 64);
        if self.wide {
            self.assign_slot(LO, sign_extend(held.clone()));
            self.assign_slot(
                HI,
                sign_extend(Expr::bin(BinOp::Shr, held, Expr::constant(32))),
            );
        } else {
            self.assign_slot(LO, low(held.clone()));
            self.assign_slot(HI, Expr::bin(BinOp::Shr, held, Expr::constant(32)));
        }
    }

    fn wide(&self) -> Expr {
        let (hi, lo) = if self.wide {
            (Expr::reg(HI, 64), low(Expr::reg(LO, 64)))
        } else {
            (Expr::reg(HI, 32), Expr::reg(LO, 32))
        };
        Expr::bin(BinOp::Or, Expr::bin(BinOp::Shl, hi, Expr::constant(32)), lo)
    }

    fn convention(&self) -> Convention {
        if self.wide {
            Convention::N64
        } else {
            Convention::O32
        }
    }

    /// A call that returns past the delay slot.
    fn call(&mut self, target: Option<u64>, through: Option<Expr>) {
        self.forget();
        self.out
            .stmts
            .extend(calls::bare_through(self.program, target, through));
    }

    /// One half of an unaligned access alone, to a word or a doubleword. The address is
    /// held: the destination may be its base.
    fn half_word(&mut self, op: Op, rs: u8, rt: u8, imm: i64) {
        let double = matches!(
            op,
            Op::LoadLeft { double: true }
                | Op::LoadRight { double: true }
                | Op::StoreLeft { double: true }
                | Op::StoreRight { double: true }
        );
        let (bytes, ones) = if double { (8, u64::MAX) } else { (4, WORD) };
        let last = u64::from(bytes) - 1;
        self.assign_slot(HALF_ADDRESS, self.address(rs, imm));
        let address = Expr::reg(HALF_ADDRESS, if self.wide { 64 } else { 32 });
        let addresses = if self.wide { u64::MAX } else { WORD };
        let aligned = Expr::bin(
            BinOp::And,
            address.clone(),
            Expr::constant(addresses & !last),
        );
        let word = Expr::Load {
            addr: Box::new(aligned.clone()),
            width: bytes,
            signed: false,
        };
        // Eight times the address's place in its word; on a big-endian processor
        // the places count from the other end.
        let within = Expr::bin(BinOp::And, address, Expr::constant(last));
        let within = if self.big {
            Expr::bin(BinOp::Xor, within, Expr::constant(last))
        } else {
            within
        };
        let place = Expr::bin(BinOp::Shl, within, Expr::constant(3));
        let rest = Expr::bin(BinOp::Sub, Expr::constant(last * 8), place.clone());
        let register = if double {
            self.read(rt)
        } else {
            self.read_word(rt)
        };
        let shifted = |op: BinOp, value: Expr, by: Expr| {
            let value = Expr::bin(op, value, by);
            if double { value } else { low(value) }
        };
        // The bits that keep what was there: all but those the
        // shift of a full word reaches.
        let kept = |op: BinOp, by: Expr| {
            Expr::bin(
                BinOp::Xor,
                shifted(op, Expr::constant(ones), by),
                Expr::constant(ones),
            )
        };
        let load = matches!(op, Op::LoadLeft { .. } | Op::LoadRight { .. });
        let (kept, moved) = match op {
            // The register keeps its low bytes.
            Op::LoadLeft { .. } => (
                kept(BinOp::Shl, rest.clone()),
                shifted(BinOp::Shl, word.clone(), rest),
            ),
            // The register keeps its high bytes.
            Op::LoadRight { .. } => (
                kept(BinOp::Shr, place.clone()),
                shifted(BinOp::Shr, word.clone(), place),
            ),
            // The word keeps its high bytes.
            Op::StoreLeft { .. } => (
                kept(BinOp::Shr, rest.clone()),
                shifted(BinOp::Shr, register.clone(), rest),
            ),
            // The word keeps its low bytes.
            _ => (
                kept(BinOp::Shl, place.clone()),
                shifted(BinOp::Shl, register.clone(), place),
            ),
        };
        let old = if load { register } else { word };
        let value = Expr::bin(BinOp::Or, Expr::bin(BinOp::And, old, kept), moved);
        if load {
            let value = if double { value } else { self.word(value) };
            self.write(rt, value);
        } else {
            self.out.stmts.push(Stmt::store(aligned, value, bytes));
        }
    }

    fn plain(&mut self, instruction: &Instruction, pc: u64, unaligned: bool) {
        let Instruction {
            op,
            rs,
            rt,
            rd,
            imm,
            ..
        } = *instruction;
        match op {
            Op::Register(Alu::Or)
                if self.wide && rt == 0 && self.frame[usize::from(rs & 31)].is_some() =>
            {
                if let Some(frame) = self.frame_offset(rs) {
                    self.write_frame(rd, frame);
                }
            }
            // A copy of a stack address, as `move` makes one.
            Op::Register(Alu::Add | Alu::Or)
                if !self.wide && rt == 0 && self.stack_address(rd, rs).is_some() =>
            {
                if let Some(frame) = self.stack_address(rd, rs) {
                    self.write_frame(rd, frame);
                }
            }
            Op::Register(alu) => {
                let shift = matches!(
                    alu,
                    Alu::ShiftLeft | Alu::ShiftRight | Alu::ShiftRightArithmetic | Alu::Rotate
                );
                let value = if shift {
                    let count = Expr::bin(BinOp::And, self.read(rs), Expr::constant(31));
                    self.word_shift(alu, rt, count)
                } else if self.wide && matches!(alu, Alu::Add | Alu::Sub) {
                    sign_extend(self.alu(alu, self.read(rs), self.read(rt)))
                } else {
                    self.alu(alu, self.read(rs), self.read(rt))
                };
                self.write(rd, value);
                if matches!(alu, Alu::Add | Alu::Or) && rt == 0 {
                    self.ends[usize::from(rd)] = self.ends(rs).filter(|_| rd != 0);
                }
            }
            Op::Immediate(alu) => {
                let ends = self.ends(rs);
                let set = (imm & 3) as u8;
                let ends = match alu {
                    Alu::Or if set == 3 => Some(3),
                    Alu::And if set == 0 => Some(0),
                    Alu::Or => ends.map(|ends| ends | set),
                    Alu::And => ends.map(|ends| ends & set),
                    Alu::Xor => ends.map(|ends| ends ^ set),
                    Alu::Add => ends.map(|ends| (ends + set) & 3),
                    _ => None,
                }
                .filter(|_| rt != 0);
                if !self.wide
                    && alu == Alu::Add
                    && let Some((base, offset)) = self.stack_address(rt, rs)
                {
                    self.write_frame(rt, (base, offset.wrapping_add(imm)));
                    self.ends[usize::from(rt)] = ends;
                    return;
                }
                let value = if self.wide {
                    match alu {
                        Alu::Add if rs == 0 => Expr::constant(imm as u64),
                        Alu::Add => sign_extend(offset_by(self.read(rs), imm)),
                        _ => self.alu(alu, self.read(rs), Expr::constant(imm as u64)),
                    }
                } else {
                    let frame = matches!(slot(rs), Some(SP | FP)) && alu == Alu::Add;
                    let operand = if frame {
                        Expr::constant(imm as u64)
                    } else {
                        Expr::constant(u64::from(imm as u32))
                    };
                    match alu {
                        // A negative amount reads as a subtraction.
                        _ if alu == Alu::Add && !frame && rs != 0 && imm < 0 => Expr::bin(
                            BinOp::Sub,
                            self.read(rs),
                            Expr::constant(imm.unsigned_abs()),
                        ),
                        _ => self.alu(alu, self.read(rs), operand),
                    }
                };
                self.write(rt, value);
                self.ends[usize::from(rt)] = ends;
            }
            Op::Shift(alu) => {
                let value = self.word_shift(alu, rt, Expr::constant(imm as u64));
                self.write(rd, value);
            }
            Op::DoubleRegister(Alu::Add)
                if rt == 0 && self.frame[usize::from(rs & 31)].is_some() =>
            {
                if let Some(frame) = self.frame_offset(rs) {
                    self.write_frame(rd, frame);
                }
            }
            Op::DoubleRegister(alu) => {
                let value = match alu {
                    Alu::Add | Alu::Sub => self.alu(alu, self.read(rs), self.read(rt)),
                    Alu::Rotate => super::rotate(self.read(rt), self.read(rs), 64, true),
                    _ => {
                        let count = Expr::bin(BinOp::And, self.read(rs), Expr::constant(63));
                        self.alu(alu, self.read(rt), count)
                    }
                };
                self.write(rd, value);
                if alu == Alu::Add && rt == 0 {
                    self.ends[usize::from(rd)] = self.ends(rs).filter(|_| rd != 0);
                }
            }
            Op::DoubleImmediate => {
                let ends = self
                    .ends(rs)
                    .map(|ends| (ends + (imm & 3) as u8) & 3)
                    .filter(|_| rt != 0);
                match (slot(rs), self.frame_offset(rs)) {
                    (_, Some((base, offset))) => {
                        self.write_frame(rt, (base, offset.wrapping_add(imm)));
                    }
                    (None, _) => self.write(rt, Expr::constant(imm as u64)),
                    (Some(_), None) => self.write(rt, offset_by(self.read(rs), imm)),
                }
                self.ends[usize::from(rt)] = ends;
            }
            Op::DoubleShift(alu) => {
                let value = match alu {
                    Alu::Rotate => {
                        super::rotate(self.read(rt), Expr::constant(imm as u64), 64, true)
                    }
                    _ => self.alu(alu, self.read(rt), Expr::constant(imm as u64)),
                };
                self.write(rd, value);
            }
            Op::Lui => {
                self.write(rt, self.word(Expr::constant(imm as u64)));
                self.ends[usize::from(rt)] = (rt != 0).then_some(0);
            }
            Op::Multiply { .. }
            | Op::MultiplyAdd { .. }
            | Op::Divide { .. }
            | Op::MultiplyLow
            | Op::MoveFromHi
            | Op::MoveFromLo
            | Op::MoveToHi
            | Op::MoveToLo => self.product_op(instruction),
            Op::MoveIfZero | Op::MoveIfNotZero => {
                let cond = if op == Op::MoveIfZero {
                    Cond::Eq
                } else {
                    Cond::Ne
                };
                let value = Expr::Select {
                    cond,
                    lhs: Box::new(self.read(rt)),
                    rhs: Box::new(Expr::constant(0)),
                    then: Box::new(self.read(rs)),
                    els: Box::new(self.read(rd)),
                };
                self.write(rd, value);
            }
            Op::CountLeading { .. }
            | Op::Extract { .. }
            | Op::Insert { .. }
            | Op::SignExtendByte
            | Op::SignExtendHalf
            | Op::SwapBytesInHalves { .. }
            | Op::SwapHalves => self.field_op(instruction),
            Op::Load { .. }
            | Op::Store { .. }
            | Op::LoadRight { .. }
            | Op::StoreRight { .. }
            | Op::LoadLeft { .. }
            | Op::StoreLeft { .. }
            | Op::LoadLinked { .. }
            | Op::StoreConditional { .. } => self.memory_op(instruction, unaligned),
            Op::Syscall => {
                self.forget();
                let convention = if self.wide {
                    Convention::SyscallMips64
                } else {
                    Convention::SyscallMips
                };
                self.out
                    .stmts
                    .push(calls::syscall(convention, self.image.isa, None));
            }
            // Register 29 holds the thread pointer; the others count or name
            // what the processor is.
            Op::ReadHardware if rd != 29 => {
                let writes = slot(rt).into_iter().collect();
                self.unsupported(instruction, pc, Some(writes));
            }
            Op::ReadHardware => {
                self.write(rt, Expr::reg(THREAD, if self.wide { 64 } else { 32 }));
            }
            // The orders of the types the architecture names; any other orders all.
            Op::Sync => self.out.fence(match instruction.imm {
                4 | 18 => Ordering::Release,
                17 | 19 => Ordering::Acquire,
                _ => Ordering::SeqCst,
            }),
            Op::Hint(_) => {}
            // Only a trap in a delay slot is lifted here, where no block can end.
            Op::Trap { .. } => {
                if !self.guards_division(instruction) {
                    self.unsupported(instruction, pc, Some(Vec::new()));
                }
            }
            Op::Unknown => {
                self.forget();
                self.out.stmts.push(super::undecodable(pc));
            }
            Op::Break
            | Op::Jump { .. }
            | Op::JumpRegister { .. }
            | Op::Branch { .. }
            | Op::FloatBranch { .. }
            | Op::FloatBitBranch { .. }
            | Op::CompactBranch { .. }
            | Op::CompactJump { .. }
            | Op::JumpIndexed { .. } => {}
            Op::AddPc { .. }
            | Op::LoadPc { .. }
            | Op::AddUpper { .. }
            | Op::ShiftAdd { .. }
            | Op::SelectZero { .. }
            | Op::Product { .. }
            | Op::Quotient { .. }
            | Op::Align { .. }
            | Op::BitSwap { .. } => self.release6(instruction, pc),
            _ => self.float(instruction, pc),
        }
    }

    /// Products and quotients, and HI and LO, which hold them.
    fn product_op(&mut self, instruction: &Instruction) {
        let Instruction { op, rs, rt, rd, .. } = *instruction;
        match op {
            Op::Multiply {
                signed,
                double: false,
            } => {
                let product = self.product(rs, rt, signed);
                self.set_wide(product);
            }
            Op::Multiply {
                signed,
                double: true,
            } => {
                let (a, b) = (self.read(rs), self.read(rt));
                let high = if signed {
                    BinOp::MulHighS
                } else {
                    BinOp::MulHigh
                };
                self.assign_slot(LO, Expr::bin(BinOp::Mul, a.clone(), b.clone()));
                self.assign_slot(HI, Expr::bin(high, a, b));
            }
            Op::MultiplyAdd { signed, subtract } => {
                let product = self.product(rs, rt, signed);
                let op = if subtract { BinOp::Sub } else { BinOp::Add };
                let value = Expr::bin(op, self.wide(), product);
                self.set_wide(value);
            }
            Op::Divide { signed, double } => {
                self.divisor = Some(rt);
                let (quotient, remainder) = if signed {
                    (BinOp::DivS, BinOp::ModS)
                } else {
                    (BinOp::DivU, BinOp::ModU)
                };
                let (a, b) = if double {
                    (self.read(rs), self.read(rt))
                } else {
                    (self.read_word(rs), self.read_word(rt))
                };
                let q = Expr::bin(quotient, a.clone(), b.clone());
                let r = Expr::bin(remainder, a, b);
                let half = |value| match (double, self.wide) {
                    (true, _) => value,
                    (false, true) => sign_extend(value),
                    (false, false) => low(value),
                };
                let (q, r) = (half(q), half(r));
                self.assign_slot(LO, q);
                self.assign_slot(HI, r);
            }
            Op::MultiplyLow => {
                let value = Expr::bin(BinOp::Mul, self.read(rs), self.read(rt));
                self.write(rd, self.word(value));
            }
            Op::MoveFromHi => self.write(rd, Expr::reg(HI, if self.wide { 64 } else { 32 })),
            Op::MoveFromLo => self.write(rd, Expr::reg(LO, if self.wide { 64 } else { 32 })),
            Op::MoveToHi => {
                let value = self.read(rs);
                let value = if self.wide { value } else { low(value) };
                self.assign_slot(HI, value);
            }
            Op::MoveToLo => {
                let value = self.read(rs);
                let value = if self.wide { value } else { low(value) };
                self.assign_slot(LO, value);
            }
            _ => unreachable!("{op:?}"),
        }
    }

    /// Counts, fields and the order of bytes.
    fn field_op(&mut self, instruction: &Instruction) {
        let Instruction {
            op,
            rs,
            rt,
            rd,
            imm,
            ..
        } = *instruction;
        match op {
            Op::CountLeading { ones, double } => {
                let (value, bits, all) = if double {
                    (self.read(rs), 64, u64::MAX)
                } else {
                    (self.read_word(rs), 32, WORD)
                };
                let value = if ones {
                    Expr::bin(BinOp::Xor, value, Expr::constant(all))
                } else {
                    value
                };
                self.write(
                    rd,
                    Expr::apply(Operation::CountLeadingZeros(bits), vec![value]),
                );
            }
            Op::Extract { size, double } => {
                let value = Expr::bin(BinOp::Shr, self.read(rs), Expr::constant(imm as u64));
                let value = if size == 64 {
                    value
                } else {
                    Expr::bin(BinOp::And, value, Expr::constant(low_bits(size)))
                };
                // Only a field of all 32 bits has a sign to extend.
                let value = if size == 32 && !double {
                    self.word(value)
                } else {
                    value
                };
                self.write(rt, value);
            }
            Op::Insert { size, double } => {
                let mask = low_bits(size) << imm;
                let all = if double { u64::MAX } else { WORD };
                let value = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, self.read(rt), Expr::constant(all & !mask)),
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shl, self.read(rs), Expr::constant(imm as u64)),
                        Expr::constant(mask),
                    ),
                );
                let value = if double { value } else { self.word(value) };
                self.write(rt, value);
            }
            Op::SignExtendByte | Op::SignExtendHalf => {
                let value = Expr::SignExtend {
                    value: Box::new(self.read(rt)),
                    width: if op == Op::SignExtendByte { 1 } else { 2 },
                };
                self.write(rd, value);
            }
            Op::SwapBytesInHalves { double } => {
                let (value, bytes) = if double {
                    (self.read(rt), 0x00ff_00ff_00ff_00ff)
                } else {
                    (self.read_word(rt), 0x00ff_00ff)
                };
                let swapped = Expr::bin(
                    BinOp::Or,
                    Expr::bin(
                        BinOp::Shl,
                        Expr::bin(BinOp::And, value.clone(), Expr::constant(bytes)),
                        Expr::constant(8),
                    ),
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shr, value, Expr::constant(8)),
                        Expr::constant(bytes),
                    ),
                );
                let swapped = if double { swapped } else { self.word(swapped) };
                self.write(rd, swapped);
            }
            Op::SwapHalves => {
                let value = self.read(rt);
                let halves = 0x0000_ffff_0000_ffff;
                let pairs = Expr::bin(
                    BinOp::Or,
                    Expr::bin(
                        BinOp::Shl,
                        Expr::bin(BinOp::And, value.clone(), Expr::constant(halves)),
                        Expr::constant(16),
                    ),
                    Expr::bin(
                        BinOp::And,
                        Expr::bin(BinOp::Shr, value, Expr::constant(16)),
                        Expr::constant(halves),
                    ),
                );
                self.write(rd, super::rotate(pairs, Expr::constant(32), 64, true));
            }
            _ => unreachable!("{op:?}"),
        }
    }

    /// Loads and stores of general registers.
    fn memory_op(&mut self, instruction: &Instruction, unaligned: bool) {
        let Instruction {
            op, rs, rt, imm, ..
        } = *instruction;
        match op {
            Op::Load { bytes, signed } => {
                let address = self.address(rs, imm);
                self.write(
                    rt,
                    Expr::Load {
                        addr: Box::new(address),
                        width: bytes,
                        signed,
                    },
                );
            }
            Op::Store { bytes } => {
                let value = self.read(rt);
                self.out.stmts.push(Stmt::store(
                    self.address(rs, imm),
                    match slot(rt) {
                        Some(index @ (SP | FP)) if !self.wide => Expr::reg(index, 32),
                        _ => value,
                    },
                    bytes,
                ));
            }
            // The two halves of an unaligned access, matched as a pair by
            // the decoder: the right half names the address.
            Op::LoadRight { double } if unaligned => {
                let value = Expr::Load {
                    addr: Box::new(self.address(rs, imm)),
                    width: if double { 8 } else { 4 },
                    signed: self.wide && !double,
                };
                self.write(rt, value);
            }
            Op::StoreRight { double } if unaligned => {
                self.out.stmts.push(Stmt::store(
                    self.address(rs, imm),
                    self.read(rt),
                    if double { 8 } else { 4 },
                ));
            }
            Op::LoadLeft { .. }
            | Op::LoadRight { .. }
            | Op::StoreLeft { .. }
            | Op::StoreRight { .. } => {
                self.half_word(op, rs, rt, imm);
            }
            Op::LoadLinked { double } | Op::StoreConditional { double } => {
                let output = vlk_ir::ir::temporaries::MIPS_OUTPUT;
                let load = matches!(op, Op::LoadLinked { .. });
                let address = self.address(rs, imm);
                let stored = (!load).then(|| self.read(rt));
                let width = if double { 8 } else { 4 };
                self.out
                    .stmts
                    .push(exclusive(address, stored, width, false, output));
                // A load gives the word; a store gives one when it took
                // place, where the monitor's status is zero.
                let value = if load {
                    let value = Expr::reg(output, 64);
                    if double { value } else { self.word(value) }
                } else {
                    Expr::truth(Cond::Eq, Expr::reg(output, 64), Expr::constant(0))
                };
                self.write(rt, value);
            }
            _ => unreachable!("{op:?}"),
        }
    }

    /// A shift of a word by `count`, which is below 32.
    fn word_shift(&self, alu: Alu, rt: u8, count: Expr) -> Expr {
        if !self.wide {
            return self.alu(alu, self.read(rt), count);
        }
        if count == Expr::constant(0) {
            return sign_extend(self.read(rt));
        }
        let value = match alu {
            Alu::ShiftLeft => Expr::bin(BinOp::Shl, self.read(rt), count),
            // Shifting the sign-extended word keeps the shift from depending on the
            // width of the count.
            Alu::ShiftRightArithmetic => Expr::bin(BinOp::Sar, sign_extend(self.read(rt)), count),
            Alu::Rotate => super::rotate(self.read_word(rt), count, 32, true),
            _ => Expr::bin(BinOp::Shr, self.read_word(rt), count),
        };
        sign_extend(value)
    }

    fn indexed(&self, rs: u8, rt: u8) -> Expr {
        let sum = Expr::bin(BinOp::Add, self.read(rs), self.read(rt));
        if self.wide { sum } else { low(sum) }
    }

    fn write_float(&mut self, register: i64, p: Precision, value: Expr) {
        let whole = Expr::reg(self.float_slot(register), 64);
        // A single leaves the other half of its pair as it was. Where the
        // code keeps nothing in that half, the pair holds the single alone.
        // A register that holds a double by itself holds one single, whose
        // upper half the processor leaves undefined.
        let alone = !self.paired || self.shared_pairs >> ((register & 31) / 2) & 1 == 0;
        let value = match p {
            Precision::Double => value,
            Precision::Single if alone => value,
            Precision::Single if register & 1 == 1 => Expr::bin(
                BinOp::Or,
                low(whole),
                Expr::bin(BinOp::Shl, value, Expr::constant(32)),
            ),
            Precision::Single => Expr::bin(
                BinOp::Or,
                Expr::bin(BinOp::And, whole, Expr::constant(!WORD)),
                value,
            ),
        };
        self.assign_slot(self.float_slot(register), value);
    }

    fn float(&mut self, instruction: &Instruction, pc: u64) {
        let Instruction {
            op,
            rs,
            rt,
            rd,
            imm,
            ..
        } = *instruction;
        let (ft, fs, fd) = (i64::from(rt), i64::from(rd), imm);
        match op {
            Op::FloatArithmetic { op, double } => {
                let p = precision(double);
                let a = self.read_float(fs, p);
                let b = self.read_float(ft, p);
                let value = match op {
                    FloatOp::Add => apply(Operation::FloatAdd(p), vec![a, b]),
                    FloatOp::Sub => apply(Operation::FloatSub(p), vec![a, b]),
                    FloatOp::Mul => apply(Operation::FloatMul(p), vec![a, b]),
                    FloatOp::Div => apply(Operation::FloatDiv(p), vec![a, b]),
                    FloatOp::Sqrt => apply(Operation::FloatSqrt(p), vec![a]),
                    FloatOp::Abs => apply(Operation::FloatAbs(p), vec![a]),
                    FloatOp::Negate => apply(Operation::FloatNegate(p), vec![a]),
                    FloatOp::Reciprocal | FloatOp::ReciprocalSquareRoot => {
                        let one = Expr::constant(match p {
                            Precision::Single => 0x3f80_0000,
                            Precision::Double => 0x3ff0_0000_0000_0000,
                        });
                        let divisor = if op == FloatOp::Reciprocal {
                            a
                        } else {
                            apply(Operation::FloatSqrt(p), vec![a])
                        };
                        apply(Operation::FloatDiv(p), vec![one, divisor])
                    }
                    FloatOp::Move => a,
                };
                self.write_float(fd, p, value);
            }
            Op::FloatMultiplyAdd {
                subtract,
                negate,
                double,
            } => {
                let p = precision(double);
                let product = apply(
                    Operation::FloatMul(p),
                    vec![self.read_float(fs, p), self.read_float(ft, p)],
                );
                let addend = self.read_float(i64::from(rs), p);
                let sum = if subtract {
                    apply(Operation::FloatSub(p), vec![product, addend])
                } else {
                    apply(Operation::FloatAdd(p), vec![product, addend])
                };
                let value = if negate {
                    apply(Operation::FloatNegate(p), vec![sum])
                } else {
                    sum
                };
                self.write_float(fd, p, value);
            }
            Op::FloatConvert { from, double } => {
                let to = precision(double);
                let value = match from {
                    FloatFormat::Word => apply(
                        Operation::IntToFloat {
                            signed: true,
                            bits: 32,
                            to,
                        },
                        vec![self.read_float(fs, Precision::Single)],
                    ),
                    FloatFormat::Long => apply(
                        Operation::IntToFloat {
                            signed: true,
                            bits: 64,
                            to,
                        },
                        vec![self.read_float(fs, Precision::Double)],
                    ),
                    FloatFormat::Single | FloatFormat::Double => {
                        let from = precision(from == FloatFormat::Double);
                        apply(
                            Operation::FloatConvert { from, to },
                            vec![self.read_float(fs, from)],
                        )
                    }
                };
                self.write_float(fd, to, value);
            }
            // After a write of the control register whose low bits are
            // not known the rounding is not known here.
            Op::FloatToWord {
                rounding: Rounding::Current,
                ..
            }
            | Op::FloatToLong {
                rounding: Rounding::Current,
                ..
            } if self.control == Control::Unknown => {
                self.unsupported(instruction, pc, Some(vec![self.float_slot(fd)]));
            }
            Op::FloatToWord { rounding, double } | Op::FloatToLong { rounding, double } => {
                let long = matches!(op, Op::FloatToLong { .. });
                let from = precision(double);
                let rounding = self.rounding(rounding);
                let converted = apply(
                    Operation::FloatToInt {
                        signed: true,
                        bits: if long { 64 } else { 32 },
                        from,
                        invalid: if self.image.mips_nan2008 {
                            vlk_ir::ir::Unrepresentable::saturating(vlk_ir::ir::Limit::Zero)
                        } else {
                            vlk_ir::ir::Unrepresentable::constant(vlk_ir::ir::Limit::Greatest)
                        },
                        rounding,
                    },
                    vec![self.read_float(fs, from)],
                );
                let (value, p) = if long {
                    (converted, Precision::Double)
                } else {
                    (low(converted), Precision::Single)
                };
                self.write_float(fd, p, value);
            }
            Op::FloatCompare {
                condition,
                double,
                flag,
            } => {
                let value = self.float_condition(condition, precision(double), fs, ft);
                self.assign_slot(self.flag_slot(flag), value);
            }
            Op::FloatSelect { test, double } => {
                let p = precision(double);
                let (cond, lhs) = match test {
                    FloatTest::Zero => (Cond::Eq, self.read(rt)),
                    FloatTest::NotZero => (Cond::Ne, self.read(rt)),
                    FloatTest::Flag { set: true, flag } => (Cond::Ne, self.flag(flag)),
                    FloatTest::Flag { set: false, flag } => (Cond::Eq, self.flag(flag)),
                };
                let value = Expr::Select {
                    cond,
                    lhs: Box::new(lhs),
                    rhs: Box::new(Expr::constant(0)),
                    then: Box::new(self.read_float(fs, p)),
                    els: Box::new(self.read_float(fd, p)),
                };
                self.write_float(fd, p, value);
            }
            Op::SelectOnFlag { set, flag } => {
                let value = Expr::Select {
                    cond: if set { Cond::Ne } else { Cond::Eq },
                    lhs: Box::new(self.flag(flag)),
                    rhs: Box::new(Expr::constant(0)),
                    then: Box::new(self.read(rs)),
                    els: Box::new(self.read(rd)),
                };
                self.write(rd, value);
            }
            Op::FloatTransfer {
                to_float: false,
                high,
            } if !self.paired => {
                let whole = Expr::reg(self.float_slot(fs), 64);
                let value = if high {
                    Expr::bin(BinOp::Shr, whole, Expr::constant(32))
                } else {
                    whole
                };
                self.write(rt, self.word(value));
            }
            Op::FloatTransfer {
                to_float: true,
                high: true,
            } if !self.paired => {
                let value = Expr::bin(
                    BinOp::Or,
                    self.read_float(fs, Precision::Single),
                    Expr::bin(BinOp::Shl, self.read(rt), Expr::constant(32)),
                );
                self.write_float(fs, Precision::Double, value);
            }
            // mtc1 leaves the upper half of the register as it was, so that
            // mthc1 before or after it builds a double.
            Op::FloatTransfer {
                to_float: true,
                high: false,
            } if !self.paired => {
                let whole = Expr::reg(self.float_slot(fs), 64);
                let value = Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, whole, Expr::constant(!WORD)),
                    self.read_word(rt),
                );
                self.write_float(fs, Precision::Double, value);
            }
            Op::FloatTransfer {
                to_float: false,
                high,
            } => {
                let value = self.read_float(fs | i64::from(high), Precision::Single);
                self.write(rt, value);
            }
            Op::FloatTransfer {
                to_float: true,
                high,
            } => {
                let value = self.read_word(rt);
                self.write_float(fs | i64::from(high), Precision::Single, value);
            }
            Op::DoubleTransfer { to_float: false } => {
                self.write(rt, Expr::reg(self.float_slot(fs), 64));
            }
            Op::DoubleTransfer { to_float: true } => {
                let value = self.read(rt);
                self.write_float(fs, Precision::Double, value);
            }
            Op::FloatControl { write } => {
                let output = RegRef {
                    index: vlk_ir::ir::temporaries::MIPS_OUTPUT,
                    width: 64,
                };
                let (inputs, outputs) = if write {
                    // Register 31 holds the rounding in its low two bits.
                    // Others share those bits or hold none of them.
                    self.control = match self.ends(rt) {
                        Some(ends) if rd == 31 => Control::Rounds(ends),
                        _ => Control::Unknown,
                    };
                    (vec![self.read(rt)], Vec::new())
                } else {
                    (Vec::new(), vec![output])
                };
                self.out.stmts.push(Stmt::machine(
                    MachineInstruction::MipsFloatControl {
                        register: rd,
                        write,
                    },
                    inputs,
                    outputs,
                ));
                if !write {
                    self.write(rt, Expr::reg(output.index, 64));
                }
            }
            Op::FloatLoad { double } => {
                let value = Expr::Load {
                    addr: Box::new(self.address(rs, imm)),
                    width: if double { 8 } else { 4 },
                    signed: false,
                };
                self.write_float(ft, precision(double), value);
            }
            Op::FloatStore { double } => {
                self.out.stmts.push(Stmt::store(
                    self.address(rs, imm),
                    self.read_float(ft, precision(double)),
                    if double { 8 } else { 4 },
                ));
            }
            Op::FloatLoadIndexed { double } => {
                let addr = self.indexed(rs, rt);
                let value = Expr::Load {
                    addr: Box::new(addr),
                    width: if double { 8 } else { 4 },
                    signed: false,
                };
                self.write_float(fd, precision(double), value);
            }
            Op::FloatStoreIndexed { double } => {
                let addr = self.indexed(rs, rt);
                self.out.stmts.push(Stmt::store(
                    addr,
                    self.read_float(fs, precision(double)),
                    if double { 8 } else { 4 },
                ));
            }
            _ => self.release6_float(instruction, pc),
        }
    }

    /// One when `fs` and `ft` compare as the low three bits of a condition
    /// ask: bit 0 for unordered, bit 1 for equal, bit 2 for less.
    fn float_condition(&self, condition: u8, p: Precision, fs: i64, ft: i64) -> Expr {
        let operands = || vec![self.read_float(fs, p), self.read_float(ft, p)];
        let mut terms = Vec::new();
        if condition & 6 == 6 {
            terms.push(apply(Operation::FloatLessEqual(p), operands()));
        } else if condition & 4 != 0 {
            terms.push(apply(Operation::FloatLess(p), operands()));
        } else if condition & 2 != 0 {
            terms.push(apply(Operation::FloatEqual(p), operands()));
        }
        if condition & 1 != 0 {
            terms.push(apply(Operation::FloatUnordered(p), operands()));
        }
        terms
            .into_iter()
            .reduce(|a, b| Expr::bin(BinOp::Or, a, b))
            .unwrap_or(Expr::constant(0))
    }

    /// How a conversion that names `rounding` rounds. A control register
    /// the block has not written is taken to hold its default.
    fn rounding(&self, rounding: Rounding) -> vlk_ir::ir::Rounding {
        match (rounding, self.control) {
            (Rounding::Zero, _) | (Rounding::Current, Control::Rounds(1)) => {
                vlk_ir::ir::Rounding::TowardZero
            }
            (Rounding::Up, _) | (Rounding::Current, Control::Rounds(2)) => vlk_ir::ir::Rounding::Up,
            (Rounding::Down, _) | (Rounding::Current, Control::Rounds(3)) => {
                vlk_ir::ir::Rounding::Down
            }
            (Rounding::Nearest | Rounding::Current, _) => vlk_ir::ir::Rounding::NearestEven,
        }
    }

    /// The operands of a branch, held aside when the delay slot writes
    /// the registers they are read from.
    fn held(
        &mut self,
        operands: [(u8, Expr); 2],
        slot_instruction: Option<&Instruction>,
    ) -> [Expr; 2] {
        let written = slot_instruction.map(written_register);
        let mut index = 0;
        operands.map(|(register, value)| {
            let place = HELD[index];
            index += 1;
            if register != 0 && written == Some(Some(register)) {
                if self.wide {
                    self.assign_slot(place, value);
                    return Expr::reg(place, 64);
                }
                // A branch compares 32-bit values.
                self.assign_slot(place, low(value));
                Expr::reg(place, 32)
            } else {
                value
            }
        })
    }

    fn delay_slot(&mut self, step: &Step, pc: u64) {
        if let Some(slot_instruction) = &step.slot {
            self.plain(slot_instruction, pc.wrapping_add(4), false);
        }
    }

    fn returned(&self) -> Expr {
        Expr::reg(vlk_arch::arch::RETURN, if self.wide { 64 } else { 32 })
    }

    fn tail_call(&mut self, through: Expr) {
        self.out.stmts.push(super::call_through_as(
            CallKind::Tail,
            self.image,
            through,
            self.convention(),
        ));
        self.out.stmts.push(Stmt::ret(self.returned()));
    }

    /// Whether this is the trap on a zero divisor of a division before it,
    /// which is undefined in the IR as well.
    fn guards_division(&self, instruction: &Instruction) -> bool {
        matches!(
            instruction.op,
            Op::Trap {
                test: Trap::Equal,
                immediate: false
            }
        ) && instruction.rt == 0
            && self.divisor == Some(instruction.rs)
    }

    /// Returns whether it ends the block.
    fn trap(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let Op::Trap { test, immediate } = instruction.op else {
            unreachable!("a trap")
        };
        if instruction.always_traps() {
            self.out.stmts.push(Stmt::trap());
            return true;
        }
        if self.guards_division(instruction) {
            return false;
        }
        let cond = match test {
            Trap::GreaterEqual => Cond::Ge,
            Trap::GreaterEqualUnsigned => Cond::Cs,
            Trap::Less => Cond::Lt,
            Trap::LessUnsigned => Cond::Cc,
            Trap::Equal => Cond::Eq,
            Trap::NotEqual => Cond::Ne,
        };
        let compared = if immediate {
            let mask = if self.wide { u64::MAX } else { WORD };
            Expr::constant(instruction.imm as u64 & mask)
        } else {
            self.read(instruction.rt)
        };
        let test = (cond, self.read(instruction.rs), compared);
        self.out
            .when(pc, pc.wrapping_add(4), test, vec![Stmt::trap()]);
        true
    }

    /// Calls `target` when `test` holds, after the statements from `from` on,
    /// which run only then too. Returns whether it ends the block.
    fn call_when(
        &mut self,
        pc: u64,
        next: u64,
        test: (Cond, Expr, Expr),
        from: usize,
        target: u64,
    ) -> bool {
        if !links_only(self.image, target, next) {
            self.call(Some(target), None);
        }
        let stmts = self.out.stmts.split_off(from);
        if stmts.is_empty() {
            return false;
        }
        self.out.when(pc, next, test, stmts);
        true
    }

    /// A conditional branch on general registers. Returns whether it ends
    /// the block.
    fn branch(&mut self, step: &Step, pc: u64) -> bool {
        let instruction = &step.instruction;
        let Op::Branch { test, likely, link } = instruction.op else {
            unreachable!("a branch")
        };
        let Instruction { rs, rt, .. } = *instruction;
        let Some(target) = text::target(instruction, pc) else {
            return true;
        };
        let (cond, rhs) = match test {
            Branch::Equal => (Cond::Eq, self.read(rt)),
            Branch::NotEqual => (Cond::Ne, self.read(rt)),
            Branch::LessEqualZero => (Cond::Le, Expr::constant(0)),
            Branch::GreaterZero => (Cond::Gt, Expr::constant(0)),
            Branch::LessZero => (Cond::Lt, Expr::constant(0)),
            Branch::GreaterEqualZero => (Cond::Ge, Expr::constant(0)),
        };
        let compared = match test {
            Branch::Equal | Branch::NotEqual => rt,
            _ => 0,
        };
        let always =
            matches!(test, Branch::Equal | Branch::GreaterEqualZero) && rs == 0 && compared == 0;
        let next = pc.wrapping_add(8);
        if link {
            self.write(31, Expr::constant(next));
        }
        if likely && link && !always {
            let test = (cond, self.read(rs), rhs);
            let from = self.out.stmts.len();
            self.delay_slot(step, pc);
            return self.call_when(pc, next, test, from, target);
        }
        if likely && !link {
            // The slot runs only when the branch is taken: leave
            // for the instruction past it otherwise. The slot is
            // the next step, which then goes to the target.
            self.out.stmts.push(Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: cond.invert(),
                    lhs: self.read(rs),
                    rhs,
                    target: next,
                },
            });
            return true;
        }
        let [lhs, rhs] = self.held([(rs, self.read(rs)), (compared, rhs)], step.slot.as_ref());
        self.delay_slot(step, pc);
        if link && !always {
            let from = self.out.stmts.len();
            return self.call_when(pc, next, (cond, lhs, rhs), from, target);
        }
        if link {
            if !links_only(self.image, target, next) {
                self.call(Some(target), None);
            }
            return false;
        }
        self.out.stmts.push(if always {
            Stmt::branch(target)
        } else {
            Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond,
                    lhs,
                    rhs,
                    target,
                },
            }
        });
        true
    }

    fn float_branch(&mut self, step: &Step, pc: u64) {
        let Op::FloatBranch { set, likely, flag } = step.instruction.op else {
            unreachable!("a float branch")
        };
        let Some(target) = text::target(&step.instruction, pc) else {
            return;
        };
        if likely {
            self.out.stmts.push(Stmt {
                at: None,
                kind: StmtKind::Brif {
                    cond: if set { Cond::Eq } else { Cond::Ne },
                    lhs: self.flag(flag),
                    rhs: Expr::constant(0),
                    target: pc.wrapping_add(8),
                },
            });
            return;
        }
        // A comparison in the delay slot sets the flag after
        // the branch has read it.
        let compares = step
            .slot
            .as_ref()
            .is_some_and(|slot| matches!(slot.op, Op::FloatCompare { .. }));
        let lhs = if compares {
            self.assign_slot(HELD[0], self.flag(flag));
            Expr::reg(HELD[0], 64)
        } else {
            self.flag(flag)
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

    /// A jump or call to the address the instruction names. Returns
    /// whether it ends the block.
    fn jump(&mut self, step: &Step, pc: u64, link: bool) -> bool {
        let target = text::target(&step.instruction, pc);
        if link {
            self.write(31, Expr::constant(pc.wrapping_add(8)));
        }
        self.delay_slot(step, pc);
        // In an object file, a symbol another module defines is
        // reached through the entry that stands for it.
        let outside = self.image.outside_calls.get(&pc).map(|slot| Expr::Load {
            addr: Box::new(Expr::constant(*slot)),
            width: if self.wide { 8 } else { 4 },
            signed: false,
        });
        match (link, outside) {
            (true, Some(through)) => {
                self.call(None, Some(through));
                false
            }
            (true, None) => {
                if !target.is_some_and(|to| links_only(self.image, to, pc.wrapping_add(8))) {
                    self.call(target, None);
                }
                false
            }
            (false, Some(through)) => {
                self.tail_call(through);
                true
            }
            (false, None) => {
                match target {
                    Some(target) => self.out.stmts.push(Stmt::branch(target)),
                    None => self.unsupported(&step.instruction, pc, None),
                }
                true
            }
        }
    }

    /// A jump or call through a register. Returns whether it ends the
    /// block.
    fn jump_register(&mut self, step: &Step, pc: u64, link: bool) -> bool {
        let Instruction { rs, rd, .. } = step.instruction;
        let returns = !link && slot(rs) == Some(RA);
        let through = self.read(rs);
        let [through, _] = self.held([(rs, through), (0, Expr::constant(0))], step.slot.as_ref());
        if link {
            self.write(rd, Expr::constant(pc.wrapping_add(8)));
        }
        self.delay_slot(step, pc);
        if returns {
            self.out.stmts.push(Stmt::ret(self.returned()));
            true
        } else if link {
            // What the block built in the register may make this
            // a call to a known function, when the block is built.
            self.call(None, Some(through));
            false
        } else {
            self.out.stmts.push(Stmt::jump(through));
            true
        }
    }

    fn step(&mut self, step: &Step, pc: u64) -> bool {
        self.shared_pairs = step.shared_pairs;
        let ended = match step.instruction.op {
            Op::Branch { .. } => self.branch(step, pc),
            Op::FloatBranch { .. } => {
                self.float_branch(step, pc);
                true
            }
            Op::FloatBitBranch { .. } => {
                self.float_bit_branch(step, pc);
                true
            }
            Op::CompactBranch { .. } => self.compact_branch(&step.instruction, pc),
            Op::CompactJump { link } => self.compact_jump(&step.instruction, pc, link),
            Op::JumpIndexed { link } => self.jump_indexed(&step.instruction, pc, link),
            Op::Jump { link } => self.jump(step, pc, link),
            Op::JumpRegister { link } => self.jump_register(step, pc, link),
            Op::Break => {
                self.out.stmts.push(Stmt::trap());
                true
            }
            Op::Trap { .. } => self.trap(&step.instruction, pc),
            _ => {
                self.plain(&step.instruction, pc, step.unaligned);
                false
            }
        };
        match step.then {
            Some(target) if !ended => {
                self.out.stmts.push(Stmt::branch(target));
                true
            }
            _ => ended,
        }
    }
}

impl Machine for Lifter<'_> {
    type Instruction = Step;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    fn branch_target(&self, step: &Step, pc: u64) -> Option<u64> {
        if let Some(target) = step.then {
            return Some(target);
        }
        match step.instruction.op {
            Op::Branch {
                likely: true,
                link: false,
                ..
            }
            | Op::FloatBranch { likely: true, .. } => Some(pc.wrapping_add(8)),
            Op::Branch { link: false, .. }
            | Op::FloatBranch { .. }
            | Op::FloatBitBranch { .. }
            | Op::Jump { link: false }
            | Op::CompactBranch { link: false, .. }
            | Op::CompactJump { link: false } => text::target(&step.instruction, pc),
            _ => None,
        }
    }

    fn step(&mut self, instruction: &Step, pc: u64) -> bool {
        Lifter::step(self, instruction, pc)
    }

    fn finish(&self, blocks: &mut Vec<vlk_ir::ir::Block>) {
        super::exclusive_loops::recover(blocks, vlk_ir::ir::temporaries::EXCLUSIVE_OBSERVED);
    }

    fn rules(&self) -> Rules {
        // The caller of position-independent code leaves the function's
        // address in t9, and a file may give the gp its code runs with.
        let mut at_entry = Known::default();
        if let Some(t9) = slot(25) {
            at_entry.insert(
                t9,
                if self.wide {
                    self.start
                } else {
                    self.start & WORD
                },
            );
        }
        if let Some(address) = self.image.global_pointer {
            at_entry.insert(GP, address);
        }
        Rules {
            at_entry,
            fixed: &[GP],
            frame: &[SP, FP],
            saved: &[16, 17, 18, 19, 20, 21, 22, 23, FP],
            folds: true,
            calls_through_registers: true,
        }
    }

    fn enter_block(&mut self) {
        self.forget();
    }
}

#[cfg(test)]
mod tests;
