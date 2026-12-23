mod atomic;
mod exclusive;
mod float;
mod integer;
mod lanes;
mod memory;
mod moves;
mod structures;
mod system;
mod vector;

use super::lanes::{
    Halving, absolute, absolute_difference, complement, doubling_multiply_high, every_other,
    halved, held_narrow, high_half, inserted, interleaved, lane_shift, lanewise, leading_signs,
    looked_up, narrowed, negated, neighbours_added, replicate, replicated, reverse_lanes, selected,
    shifted_right, transposed, widened, window,
};
use integer::{
    Factors, destination, extend_shift, immediate, lift_alu, lift_bitfield, lift_bitfield_insert,
    lift_conditional_compare, lift_conditional_select, lift_count, lift_extract, lift_mov,
    lift_movk, lift_mul_high, lift_multiply, lift_reverse, lift_variable_shift, lift_with_carry,
    register_width,
};
use lanes::{
    Vector, by_halves, element_bits, immediate_lane, lane, lane_value, simd, source_halves, unzip,
    vector, write_narrow,
};
use memory::{lift_load, lift_pair, lift_store};

use yaxpeax_arch::{Decoder, ReaderBuilder};
use yaxpeax_arm::armv8::a64::{self, Instruction, Operand, SizeCode};

use super::calls::bare;
use super::flags::{Flags, Test};
use super::{Decoded, Machine, Write, flags, reverse_bytes, rotate};
use vlk_arch::arch::aarch64::LR;
use vlk_ir::ir::{BinOp, Cond, Expr, LaneOp, Operation, RegRef, Rounding, Stmt, StmtKind};
use vlk_types::types::{CallKind, Precision};

#[derive(Clone, Copy)]
pub(super) enum LaneParity {
    Odd,
    Even,
}

#[derive(Clone, Copy)]
pub(super) enum MemoryAccess {
    Store,
    Load,
}

#[derive(Clone, Copy)]
pub(super) enum FlagUpdate {
    Set,
    Preserve,
}

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    program: &'a vlk_program::program::Program,
    image: &'a vlk_loader::loader::Image,
    /// The convention of a call through a register: the procedure call
    /// standard's in Go's assembly, which calls C code such as the vDSO
    /// that way and keeps values in the registers C preserves.
    indirect: vlk_types::types::Convention,
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a vlk_program::program::Program, addr: u64) -> Self {
        let image = program.image();
        let indirect = if crate::lift::convention_of(program, addr).go_assembly() {
            vlk_types::types::Convention::of(image.isa, image.format, false)
        } else {
            crate::lift::language_convention(image, addr)
        };
        Self {
            out: super::Emitter::default(),
            program,
            image,
            indirect,
        }
    }

    /// A pending relocation overrides the encoded branch offset.
    fn target_of(&self, operand: Operand, pc: u64) -> Option<u64> {
        if let Some(target) = self.image.relocations.get(&pc) {
            return Some(*target);
        }
        relative_target(operand, pc)
    }

    /// `cond` under the flags; flags set in another block are unknown.
    fn test(&self, cond: Cond) -> Test {
        self.out.test(cond, vlk_base::target::Isa::AArch64)
    }

    fn hold(&mut self, value: Expr) -> Expr {
        self.out.hold(value)
    }

    fn read_simd(&self, slot: u16, bits: u16) -> Expr {
        let register = Expr::reg(slot, 64);
        if bits >= 64 {
            register
        } else {
            Expr::bin(
                BinOp::And,
                register,
                Expr::number(vlk_ir::ir::semantics::mask(u32::from(bits))),
            )
        }
    }

    /// A write of `bits` to a vector register, given as its low and high
    /// halves: below 128 bits the high half is zero, and a scalar clears
    /// the bits above it.
    fn write_simd(&mut self, slot: u16, bits: u16, (low, high): (Expr, Expr)) {
        let low = if bits < 64 {
            Expr::bin(
                BinOp::And,
                low,
                Expr::number(vlk_ir::ir::semantics::mask(u32::from(bits))),
            )
        } else {
            low
        };
        self.assign(
            RegRef {
                index: slot,
                width: 64,
            },
            low,
        );
        self.assign(
            RegRef {
                index: slot + 1,
                width: 64,
            },
            high,
        );
    }

    /// A write of a vector's halves; a 64-bit vector clears the high half.
    /// The high half is held first when it reads the low one it replaces.
    fn write_vector(&mut self, Vector { slot, full, .. }: Vector, low: Expr, high: Expr) {
        let high = if full {
            if vlk_ir::ir::visit::count_register(&high, slot) != 0 {
                self.hold(high)
            } else {
                high
            }
        } else {
            Expr::number(0)
        };
        self.write_simd(slot, 128, (low, high));
    }

    fn simd_store(&mut self, slot: u16, bits: u16, address: &Expr) {
        if bits == 128 {
            let high = Expr::bin(BinOp::Add, address.clone(), Expr::number(8));
            self.out.store(address.clone(), Expr::reg(slot, 64), 8);
            self.out.store(high, Expr::reg(slot + 1, 64), 8);
        } else {
            let value = self.read_simd(slot, bits);
            self.out.store(address.clone(), value, (bits / 8) as u8);
        }
    }

    /// The condition encoded as `code`; `al` and `nv` both always hold.
    fn test_code(&self, code: u8) -> Test {
        match Cond::from_code(code) {
            Some(cond) => self.test(cond),
            None => Test::Always,
        }
    }

    /// The condition a conditional compare runs under, read from the flags it
    /// replaces. The operands of the new flags may take the registers that
    /// keep those of the old ones, so a condition on these is held apart.
    fn earlier_condition(&mut self, operand: Operand) -> Test {
        let earlier = match operand {
            Operand::ConditionCode(code) => self.test_code(code),
            _ => Test::Unknown,
        };
        self.out.set_flags(None);
        let kept = |expr: &Expr| {
            vlk_ir::ir::FLAG_OPERANDS
                .iter()
                .any(|&index| vlk_ir::ir::visit::reads_register(expr, index))
        };
        match earlier {
            Test::Compare(cond, width, lhs, rhs) if kept(&lhs) || kept(&rhs) => {
                let value = self.hold(Expr::holds(cond, width, lhs, rhs));
                super::flags::compared(Cond::Ne, value, Expr::number(0))
            }
            other => other,
        }
    }

    fn select(&mut self, dest: RegRef, test: Test, then: Expr, els: Expr) {
        match test.select(then, els) {
            Some(value) => self.assign(dest, value),
            None => self.out.stmts.push(Stmt::unsupported(
                "conditional select on flags not modelled here".to_owned(),
            )),
        }
    }

    fn read_reg(index: u16, width: u8) -> Expr {
        if index == 31 && width == 32 {
            return Expr::number(0);
        }
        let slot = Expr::reg(index, 64);
        if width == 32 {
            Expr::bin(BinOp::And, slot, Expr::number(0xffff_ffff))
        } else {
            slot
        }
    }

    fn assign(&mut self, dest: RegRef, value: Expr) {
        self.out.preserve(Write::Register(dest.index, Some(&value)));
        let value = if dest.width == 32 {
            Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
        } else {
            value
        };
        self.out.stmts.push(Stmt::assign(
            RegRef {
                index: dest.index,
                width: 64,
            },
            value,
        ));
    }

    /// Writes a general register, or nothing for the zero register; none for an
    /// operand that is no such register.
    fn put(&mut self, operand: Operand, value: Expr) -> Option<()> {
        register_width(operand)?;
        if let Some(dest) = destination(operand) {
            self.assign(dest, value);
        }
        Some(())
    }

    fn operand(&self, operand: Operand, width: u8) -> Option<Expr> {
        match operand {
            Operand::Register(_, 31) => Some(Expr::number(0)),
            Operand::Register(_, index) => Some(Self::read_reg(index, width)),
            Operand::RegisterOrSP(_, 31) => Some(Expr::reg(31, 64)),
            // A 32-bit operand reads only the register's low half.
            Operand::RegisterOrSP(size, index) => {
                if size == SizeCode::X {
                    Some(Expr::reg(index, 64))
                } else {
                    Some(Self::read_reg(index, 32))
                }
            }
            Operand::Immediate(value) => Some(Expr::number(value as u64)),
            Operand::Imm16(value) => Some(Expr::number(value as u64)),
            Operand::Imm64(value) => Some(Expr::number(value)),
            Operand::ImmShift(value, shift) => Some(Expr::number((value as u64) << shift)),
            Operand::RegShift(style, amount, size, index) => {
                let source = if size == SizeCode::X { 64 } else { 32 };
                let value = if index == 31 {
                    Expr::number(0)
                } else {
                    Self::read_reg(index, source)
                };
                let extended = extend_shift(style, amount as u64, value, size);
                // A sign-extended source of a 32-bit operation keeps its low half.
                let signed = matches!(
                    style,
                    a64::ShiftStyle::SXTB
                        | a64::ShiftStyle::SXTH
                        | a64::ShiftStyle::SXTW
                        | a64::ShiftStyle::SXTX
                );
                Some(if width == 32 && signed {
                    Expr::bin(BinOp::And, extended, Expr::number(0xffff_ffff))
                } else {
                    extended
                })
            }
            Operand::PCOffset(offset) => Some(Expr::number(offset as u64)),
            // A vector operand, which the scalar handlers cannot express.
            _ => None,
        }
    }
}

/// Whether an instruction writes NZCV; `msr` stands for the writes to PSTATE
/// (`cfinv`, `axflag`) the decoder shows as one.
fn sets_flags(opcode: a64::Opcode) -> bool {
    use a64::Opcode as O;
    matches!(
        opcode,
        O::ADDS
            | O::SUBS
            | O::ANDS
            | O::BICS
            | O::ADCS
            | O::SBCS
            | O::CCMP
            | O::CCMN
            | O::FCMP
            | O::FCMPE
            | O::FCCMP
            | O::FCCMPE
            | O::MSR
            | O::RMIF
            | O::SETF8
            | O::SETF16
            | O::SUBPS
    )
}

fn possibly_written_registers(instruction: &Instruction) -> Vec<u16> {
    let vector = |number: u16| {
        let slot = vlk_arch::arch::aarch64::V0 + 2 * number;
        [slot, slot + 1]
    };
    let mut out = Vec::new();
    for operand in instruction.operands {
        match operand {
            Operand::Register(_, 31) => {}
            Operand::Register(_, index) | Operand::RegisterOrSP(_, index) => out.push(index),
            Operand::SIMDRegister(_, number)
            | Operand::SIMDRegisterElements(_, number, _)
            | Operand::SIMDRegisterElementsLane(_, number, ..)
            | Operand::SIMDRegisterElementsMultipleLane(_, number, ..) => {
                out.extend(vector(number))
            }
            Operand::SIMDRegisterGroup(_, number, _, count)
            | Operand::SIMDRegisterGroupLane(number, _, count, _) => {
                for offset in 0..u16::from(count) {
                    out.extend(vector((number + offset) % 32));
                }
            }
            Operand::RegPreIndex(base, _, true)
            | Operand::RegPostIndex(base, _)
            | Operand::RegPostIndexReg(base, _) => out.push(base),
            _ => {}
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn link(lifter: &mut Lifter, pc: u64) {
    let dest = RegRef {
        index: LR,
        width: 64,
    };
    lifter.assign(dest, Expr::number(pc.wrapping_add(4)));
}

fn relative_target(operand: Operand, pc: u64) -> Option<u64> {
    match operand {
        Operand::PCOffset(offset) => Some(pc.wrapping_add(offset as u64)),
        _ => None,
    }
}

/// A branch to `target` where `value` is, or is not, zero.
fn branch_on_zero(lifter: &mut Lifter, value: Expr, target: u64, non_zero: bool) {
    lifter.out.stmts.push(Stmt::brif(
        if non_zero { Cond::Ne } else { Cond::Eq },
        value,
        Expr::number(0),
        target,
    ));
}

/// Whether an instruction names a vector register, whose forms of `add` and others
/// share their opcode with those of general registers.
fn names_vector(instruction: &Instruction) -> bool {
    instruction.operands.iter().any(|operand| {
        matches!(
            operand,
            Operand::SIMDRegister(..)
                | Operand::SIMDRegisterElements(..)
                | Operand::SIMDRegisterElementsLane(..)
                | Operand::SIMDRegisterElementsMultipleLane(..)
                | Operand::SIMDRegisterGroup(..)
                | Operand::SIMDRegisterGroupLane(..)
        )
    })
}

/// Appends the instruction's statements and tells whether it ends the block; none for
/// one that is not lifted.
fn lift_instruction(lifter: &mut Lifter, instruction: &Instruction, pc: u64) -> Option<bool> {
    use FlagUpdate::{Preserve, Set};
    use a64::Opcode as O;
    let operands = instruction.operands;
    if let Some(form) = atomic::atomic(instruction.opcode) {
        return atomic::lift(lifter, instruction, form).map(|()| false);
    }
    if let Some(form) = exclusive::exclusive(instruction.opcode) {
        return exclusive::lift(lifter, instruction, form).map(|()| false);
    }
    if let Some(form) = structures::structures(instruction.opcode) {
        return structures::lift(lifter, instruction, form).map(|()| false);
    }
    if names_vector(instruction)
        && !matches!(
            instruction.opcode,
            O::LDR | O::LDUR | O::STR | O::STUR | O::LDP | O::STP | O::LDNP | O::STNP
        )
    {
        return moves::lift_move(lifter, instruction)
            .or_else(|| float::lift_float(lifter, instruction))
            .or_else(|| vector::lift_vector(lifter, instruction))
            .map(|()| false);
    }

    match instruction.opcode {
        O::ADD => lift_alu(lifter, operands, BinOp::Add, false, Preserve)?,
        O::ADDS => lift_alu(lifter, operands, BinOp::Add, false, Set)?,
        O::SUB => lift_alu(lifter, operands, BinOp::Sub, false, Preserve)?,
        O::SUBS => lift_alu(lifter, operands, BinOp::Sub, false, Set)?,
        O::AND => lift_alu(lifter, operands, BinOp::And, false, Preserve)?,
        O::ANDS => lift_alu(lifter, operands, BinOp::And, false, Set)?,
        O::ORR => lift_alu(lifter, operands, BinOp::Or, false, Preserve)?,
        O::EOR => lift_alu(lifter, operands, BinOp::Xor, false, Preserve)?,
        O::BIC => lift_alu(lifter, operands, BinOp::And, true, Preserve)?,
        O::BICS => lift_alu(lifter, operands, BinOp::And, true, Set)?,
        O::ORN => lift_alu(lifter, operands, BinOp::Or, true, Preserve)?,
        O::EON => lift_alu(lifter, operands, BinOp::Xor, true, Preserve)?,
        O::SDIV => lift_alu(lifter, operands, BinOp::DivS, false, Preserve)?,
        O::UDIV => lift_alu(lifter, operands, BinOp::DivU, false, Preserve)?,
        O::UMULH => lift_mul_high(lifter, operands, BinOp::MulHigh)?,
        O::SMULH => lift_mul_high(lifter, operands, BinOp::MulHighS)?,
        O::MADD => lift_multiply(lifter, operands, Factors::Whole, false)?,
        O::MSUB => lift_multiply(lifter, operands, Factors::Whole, true)?,
        O::UMADDL => lift_multiply(lifter, operands, Factors::Unsigned, false)?,
        O::UMSUBL => lift_multiply(lifter, operands, Factors::Unsigned, true)?,
        O::SMADDL => lift_multiply(lifter, operands, Factors::Signed, false)?,
        O::SMSUBL => lift_multiply(lifter, operands, Factors::Signed, true)?,
        O::CSEL | O::CSINC | O::CSINV | O::CSNEG => {
            lift_conditional_select(lifter, operands, instruction.opcode)?
        }
        O::CCMP => lift_conditional_compare(lifter, operands, false)?,
        O::CCMN => lift_conditional_compare(lifter, operands, true)?,
        O::ADC => lift_with_carry(lifter, operands, false, Preserve)?,
        O::ADCS => lift_with_carry(lifter, operands, false, Set)?,
        O::SBC => lift_with_carry(lifter, operands, true, Preserve)?,
        O::SBCS => lift_with_carry(lifter, operands, true, Set)?,
        O::BFM => lift_bitfield_insert(lifter, operands)?,
        O::UBFM => lift_bitfield(lifter, operands, false)?,
        O::SBFM => lift_bitfield(lifter, operands, true)?,
        O::MOVZ => lift_mov(lifter, operands, false)?,
        O::MOVN => lift_mov(lifter, operands, true)?,
        O::MOVK => lift_movk(lifter, operands)?,
        O::LSLV => lift_variable_shift(lifter, operands, Some(BinOp::Shl))?,
        O::LSRV => lift_variable_shift(lifter, operands, Some(BinOp::Shr))?,
        O::ASRV => lift_variable_shift(lifter, operands, Some(BinOp::Sar))?,
        O::RORV => lift_variable_shift(lifter, operands, None)?,
        O::EXTR => lift_extract(lifter, operands)?,
        O::REV => lift_reverse(lifter, operands, None)?,
        O::REV16 => lift_reverse(lifter, operands, Some(2))?,
        O::REV32 => lift_reverse(lifter, operands, Some(4))?,
        O::CLZ | O::CLS | O::RBIT => lift_count(lifter, operands, instruction.opcode)?,
        O::LDR | O::LDUR | O::LDRAA | O::LDRAB => lift_load(lifter, operands, None, false, pc)?,
        O::LDRB | O::LDURB => lift_load(lifter, operands, Some(1), false, pc)?,
        O::LDRH | O::LDURH => lift_load(lifter, operands, Some(2), false, pc)?,
        O::LDRSB | O::LDURSB => lift_load(lifter, operands, Some(1), true, pc)?,
        O::LDRSH | O::LDURSH => lift_load(lifter, operands, Some(2), true, pc)?,
        O::LDRSW | O::LDURSW => lift_load(lifter, operands, Some(4), true, pc)?,
        O::STR | O::STUR => lift_store(lifter, operands, None)?,
        O::STRB | O::STURB => lift_store(lifter, operands, Some(1))?,
        O::STRH | O::STURH => lift_store(lifter, operands, Some(2))?,
        O::LDP | O::LDNP => lift_pair(lifter, operands, MemoryAccess::Load, None)?,
        O::LDPSW => lift_pair(lifter, operands, MemoryAccess::Load, Some(4))?,
        O::STP | O::STNP => lift_pair(lifter, operands, MemoryAccess::Store, None)?,
        O::B => {
            let target = lifter.target_of(operands[0], pc)?;
            // In an object a branch to itself is an unresolved reference to another
            // function, so a tail call; in a linked image it is an endless loop.
            if target == pc && lifter.image.relocatable {
                lifter.out.stmts.extend([
                    bare(CallKind::Tail, lifter.program, None),
                    Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 64)),
                ]);
                return Some(true);
            }
            // Whether a branch out of the function is a tail call is
            // decided once its blocks are known.
            lifter.out.stmts.push(Stmt::branch(target));
            return Some(true);
        }
        O::Bcc(code) => {
            let target = lifter.target_of(operands[0], pc)?;
            let test = lifter.test_code(code);
            // Only a condition the flags here leave open names itself in the branch.
            let cond = Cond::from_code(code).unwrap_or(Cond::Eq);
            lifter.out.stmts.extend(test.branch(cond, target));
            return Some(true);
        }
        O::CBZ | O::CBNZ => {
            // `cbz w0` tests only the low half.
            let value = lifter.operand(operands[0], register_width(operands[0])?)?;
            let target = relative_target(operands[1], pc)?;
            branch_on_zero(lifter, value, target, instruction.opcode == O::CBNZ);
            return Some(true);
        }
        O::TBZ | O::TBNZ => {
            let bit = Expr::number(1 << (immediate(operands[1])? & 63));
            let value = Expr::bin(BinOp::And, lifter.operand(operands[0], 64)?, bit);
            let target = relative_target(operands[2], pc)?;
            branch_on_zero(lifter, value, target, instruction.opcode == O::TBNZ);
            return Some(true);
        }
        O::BR | O::BRAA | O::BRAAZ | O::BRAB | O::BRABZ => {
            let target = lifter.operand(operands[0], 64)?;
            lifter.out.stmts.push(Stmt::jump(target));
            return Some(true);
        }
        O::BLR | O::BLRAA | O::BLRAAZ | O::BLRAB | O::BLRABZ => {
            let mut through = lifter.operand(operands[0], 64)?;
            // A call leaves the flags undefined.
            lifter.out.set_flags(None);
            // `blr x30` jumps to the address x30 held before the link.
            if matches!(through, Expr::Reg { index: LR, .. }) {
                through = lifter.hold(through);
            }
            link(lifter, pc);
            lifter.out.stmts.push(super::call_through_as(
                CallKind::Invoke,
                lifter.image,
                through,
                lifter.indirect,
            ));
        }
        O::BL => {
            let target = lifter.target_of(operands[0], pc);
            // An outlined sequence runs as part of its caller: it reads and
            // leaves flags and registers no call would.
            if let Some(body) = target.and_then(|target| {
                let body = returning_body(lifter.image, target)?;
                (named_outlined(lifter.image, target)
                    || body.iter().any(|step| sets_flags(step.instruction.opcode))
                        && flags_read_from(lifter.image, pc + 4)
                    || leaves_preserved(lifter.program, target, &body))
                .then_some(body)
            }) {
                link(lifter, pc);
                for step in &body {
                    Machine::step(lifter, &step.instruction, step.pc);
                }
                return Some(false);
            }
            lifter.out.set_flags(None);
            link(lifter, pc);
            lifter
                .out
                .stmts
                .push(bare(CallKind::Invoke, lifter.program, target));
        }
        O::BRK | O::UDF => {
            lifter.out.stmts.push(Stmt::trap());
            return Some(true);
        }
        O::ERET | O::ERETAA | O::ERETAB => {
            lifter.out.stmts.push(Stmt {
                at: None,
                kind: StmtKind::ExceptionReturn,
            });
            return Some(true);
        }
        O::RET
        | O::RETAA
        | O::RETAB
        | O::RETAASPPC
        | O::RETABSPPC
        | O::RETAASPPCR
        | O::RETABSPPCR => {
            let value = Lifter::read_reg(0, 64);
            lifter.out.stmts.push(Stmt::ret(value));
            return Some(true);
        }
        O::ADRP | O::ADR => {
            let Operand::PCOffset(offset) = operands[1] else {
                return None;
            };
            let base = if instruction.opcode == O::ADRP {
                pc & !0xfff
            } else {
                pc
            };
            let address = base.wrapping_add_signed(offset);
            lifter.put(operands[0], Expr::address(address))?;
        }
        // Pointers carry no authentication codes in this model, so signing,
        // authenticating and stripping keep their values.
        O::PACIA
        | O::PACIB
        | O::PACDA
        | O::PACDB
        | O::AUTIA
        | O::AUTIB
        | O::AUTDA
        | O::AUTDB
        | O::PACIZA
        | O::PACIZB
        | O::PACDZA
        | O::PACDZB
        | O::AUTIZA
        | O::AUTIZB
        | O::AUTDZA
        | O::AUTDZB
        | O::PACIASP
        | O::PACIAZ
        | O::PACIA1716
        | O::PACIBSP
        | O::PACIBZ
        | O::PACIB1716
        | O::AUTIASP
        | O::AUTIAZ
        | O::AUTIA1716
        | O::AUTIBSP
        | O::AUTIBZ
        | O::AUTIB1716
        | O::PACIASPPC
        | O::PACIBSPPC
        | O::PACNBIASPPC
        | O::PACNBIBSPPC
        | O::PACIA171615
        | O::PACIB171615
        | O::AUTIASPPC
        | O::AUTIBSPPC
        | O::AUTIASPPCR
        | O::AUTIBSPPCR
        | O::AUTIA171615
        | O::AUTIB171615
        | O::PACM
        | O::XPACI
        | O::XPACD
        | O::XPACLRI
        | O::HINT => {}
        // The next exclusive store follows an exclusive load of its own.
        O::CLREX => {}
        O::CRC32B
        | O::CRC32H
        | O::CRC32W
        | O::CRC32X
        | O::CRC32CB
        | O::CRC32CH
        | O::CRC32CW
        | O::CRC32CX => {
            let (castagnoli, bits) = match instruction.opcode {
                O::CRC32B => (false, 8),
                O::CRC32H => (false, 16),
                O::CRC32W => (false, 32),
                O::CRC32X => (false, 64),
                O::CRC32CB => (true, 8),
                O::CRC32CH => (true, 16),
                O::CRC32CW => (true, 32),
                _ => (true, 64),
            };
            let crc = lifter.operand(operands[1], 32)?;
            let data = lifter.operand(operands[2], bits.max(32))?;
            let op = Operation::Crc32 { castagnoli, bits };
            lifter.put(operands[0], Expr::apply(op, vec![crc, data]))?;
        }
        // The kernel does not look at the immediate. Darwin takes the number in another
        // register, which no convention here names.
        O::SVC if lifter.image.format != vlk_base::target::Format::MachO => {
            let call = super::calls::syscall(
                vlk_types::types::Convention::SyscallArm,
                lifter.image.isa,
                None,
            );
            lifter.out.stmts.push(call);
        }
        _ => system::lift(lifter, instruction)?,
    }
    Some(false)
}

const OUTLINED_LIMIT: u64 = 32;

fn named_outlined(image: &vlk_loader::loader::Image, address: u64) -> bool {
    image.functions.get(&address).is_some_and(|function| {
        function.name.iter().chain(&function.aliases).any(|name| {
            name.trim_start_matches('_')
                .starts_with("OUTLINED_FUNCTION_")
        })
    })
}

fn instructions(
    image: &vlk_loader::loader::Image,
    address: u64,
) -> impl Iterator<Item = Decoded<Instruction>> + '_ {
    (0..=OUTLINED_LIMIT).map_while(move |index| {
        let pc = address.checked_add(index * 4)?;
        decode(image.read_vaddr(pc, 4)?, pc).0.pop()
    })
}

/// Whether the code at `address`, where a call returns, reads the flags
/// before it sets them. No convention keeps flags over a call, so a callee
/// that sets them is then a piece of its caller.
fn flags_read_from(image: &vlk_loader::loader::Image, address: u64) -> bool {
    instructions(image, address)
        .find_map(|step| {
            let opcode = step.instruction.opcode;
            if uses_flags(opcode) {
                Some(true)
            } else {
                (sets_flags(opcode) || leaves(opcode)).then_some(false)
            }
        })
        .unwrap_or(false)
}

/// The few instructions at `address` up to a plain return to the caller,
/// when every one of them runs: they then run in the caller with whatever
/// registers and flags it has. One that names the link register may return
/// elsewhere.
fn returning_body(
    image: &vlk_loader::loader::Image,
    address: u64,
) -> Option<Vec<Decoded<Instruction>>> {
    let mut body = Vec::new();
    for step in instructions(image, address) {
        if step.instruction.opcode == a64::Opcode::RET {
            let plain = matches!(step.instruction.operands[0], Operand::Register(_, LR));
            return plain.then_some(body);
        }
        if leaves(step.instruction.opcode)
            || possibly_written_registers(&step.instruction).contains(&LR)
        {
            return None;
        }
        body.push(step);
    }
    None
}

/// Whether `body`, the code at `address`, returns with another value in a register that
/// the convention preserves, which it did not store first. It is then a piece of its
/// callers.
fn leaves_preserved(
    program: &vlk_program::program::Program,
    address: u64,
    body: &[Decoded<Instruction>],
) -> bool {
    use vlk_types::types::Convention;
    let convention = crate::lift::convention_of(program, address);
    if !matches!(convention, Convention::Aapcs64 | Convention::AppleArm64) {
        return false;
    }
    let mut lifter = Lifter::new(program, address);
    for step in body {
        Machine::step(&mut lifter, &step.instruction, step.pc);
    }
    let general = 19..=28;
    let vectors = vlk_arch::arch::aarch64::V0..vlk_arch::arch::aarch64::V0 + 64;
    let mut stored = rustc_hash::FxHashSet::default();
    lifter.out.stmts.iter().any(|stmt| {
        match &stmt.kind {
            StmtKind::Store { value, .. } => {
                vlk_ir::ir::visit::collect_reads(value, &mut stored);
            }
            StmtKind::Assign { dest, .. } => {
                return (general.contains(&dest.index) || vectors.contains(&dest.index))
                    && !convention.clobbered().contains(&dest.index)
                    && !stored.contains(&dest.index);
            }
            _ => {}
        }
        false
    })
}

fn uses_flags(opcode: a64::Opcode) -> bool {
    use a64::Opcode as O;
    matches!(
        opcode,
        O::Bcc(0..14)
            | O::CSEL
            | O::CSINC
            | O::CSINV
            | O::CSNEG
            | O::FCSEL
            | O::CCMP
            | O::CCMN
            | O::FCCMP
            | O::FCCMPE
            | O::ADC
            | O::ADCS
            | O::SBC
            | O::SBCS
    )
}

/// Whether control may go elsewhere than to the next instruction.
fn leaves(opcode: a64::Opcode) -> bool {
    use a64::Opcode as O;
    matches!(
        opcode,
        O::B | O::Bcc(_)
            | O::BL
            | O::BLR
            | O::BLRAA
            | O::BLRAAZ
            | O::BLRAB
            | O::BLRABZ
            | O::BR
            | O::BRAA
            | O::BRAAZ
            | O::BRAB
            | O::BRABZ
            | O::CBZ
            | O::CBNZ
            | O::TBZ
            | O::TBNZ
            | O::RET
            | O::RETAA
            | O::RETAB
            | O::RETAASPPC
            | O::RETABSPPC
            | O::RETAASPPCR
            | O::RETABSPPCR
            | O::ERET
            | O::ERETAA
            | O::ERETAB
            | O::BRK
            | O::HLT
            | O::UDF
            | O::SVC
            | O::HVC
            | O::SMC
    )
}

fn branch_target(instruction: &Instruction, pc: u64) -> Option<u64> {
    use a64::Opcode as O;
    match instruction.opcode {
        O::B | O::Bcc(_) | O::BL => relative_target(instruction.operands[0], pc),
        O::CBZ | O::CBNZ => relative_target(instruction.operands[1], pc),
        O::TBZ | O::TBNZ => relative_target(instruction.operands[2], pc),
        _ => None,
    }
}

/// Gives a write to a system register the register its word names. The
/// decoder reads four of the five bits, so `msr dit, xzr` came out as
/// writing x15.
pub fn written_register(word: &[u8], instruction: &mut Instruction) {
    if instruction.opcode == a64::Opcode::MSR
        && let Operand::Register(_, register) = &mut instruction.operands[1]
        && let Some(first) = word.first()
    {
        *register = u16::from(first & 31);
    }
}

/// The undefined instruction Go writes where control never arrives.
const GO_UNDEFINED: u32 = 0xbea7_1700;

/// Whether `instruction` takes two or more vectors, each of one 64-bit
/// lane. The Advanced SIMD instructions whose vectors share a shape reserve
/// that arrangement, as their scalar forms name D registers instead; those
/// that take it, as `uaddlp v0.1d, v1.2s` and `pmull v0.1q, v1.1d, v2.1d`
/// do, widen or narrow.
fn same_single_doubles(instruction: &Instruction) -> bool {
    let vectors: Vec<&Operand> = instruction
        .operands
        .iter()
        .filter(|operand| {
            matches!(
                operand,
                Operand::SIMDRegister(..)
                    | Operand::SIMDRegisterElements(..)
                    | Operand::SIMDRegisterElementsLane(..)
                    | Operand::SIMDRegisterElementsMultipleLane(..)
                    | Operand::SIMDRegisterGroup(..)
                    | Operand::SIMDRegisterGroupLane(..)
            )
        })
        .collect();
    vectors.len() >= 2
        && vectors.iter().all(|operand| {
            matches!(
                operand,
                Operand::SIMDRegisterElements(a64::SIMDSizeCode::D, _, a64::SIMDSizeCode::D)
            )
        })
}

pub(super) fn decode(bytes: &[u8], addr: u64) -> (Vec<Decoded<Instruction>>, Option<String>) {
    let mut reader = ReaderBuilder::<u64, u8>::read_at(bytes, 0);
    let decoder = a64::InstDecoder::default();
    let count = bytes.len() / 4;
    let mut decoded = Vec::new();
    let mut pc = addr;
    for _ in 0..count {
        let Some(next) = pc.checked_add(4) else {
            return (
                decoded,
                Some(format!("instruction address overflows at 0x{pc:x}")),
            );
        };
        match decoder.decode(&mut reader) {
            Ok(instruction) if same_single_doubles(&instruction) => {
                return (
                    decoded,
                    Some(format!(
                        "undecodable instruction at 0x{pc:x}: the 1D arrangement is reserved"
                    )),
                );
            }
            Ok(mut instruction) => {
                if let Some(word) = bytes.get((pc - addr) as usize..(next - addr) as usize) {
                    written_register(word, &mut instruction);
                }
                decoded.push(Decoded {
                    pc,
                    next,
                    instruction,
                });
            }
            // Go's assembler marks code that is never reached with this
            // word, which no processor decodes: it traps like `udf`.
            Err(_)
                if bytes.get((pc - addr) as usize..(next - addr) as usize)
                    == Some(&GO_UNDEFINED.to_le_bytes()[..])
                    && let Ok(instruction) = decoder
                        .decode(&mut ReaderBuilder::<u64, u8>::read_at(&[0u8; 4][..], 0)) =>
            {
                decoded.push(Decoded {
                    pc,
                    next,
                    instruction,
                });
            }
            Err(error) => {
                return (
                    decoded,
                    Some(format!("undecodable instruction at 0x{pc:x}: {error}")),
                );
            }
        }
        pc = next;
    }
    (decoded, None)
}

impl Machine for Lifter<'_> {
    type Instruction = Instruction;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    fn branch_target(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        // In an object file a call or jump whose target the linker fills
        // in encodes its own address: its relocation says where it goes.
        if matches!(instruction.opcode, a64::Opcode::B | a64::Opcode::BL)
            && let Some(target) = self.image.relocations.get(&pc)
        {
            return Some(*target);
        }
        branch_target(instruction, pc)
    }

    fn step(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let from = self.out.stmts.len();
        lift_instruction(self, instruction, pc).unwrap_or_else(|| {
            let note = format!("{:?} at 0x{pc:x}", instruction.opcode);
            self.out.give_up(from, note);
            false
        })
    }

    fn written(&mut self, instruction: &Instruction) -> Option<Vec<u16>> {
        Some(possibly_written_registers(instruction))
    }

    fn sets_flags(&self, instruction: &Instruction) -> bool {
        sets_flags(instruction.opcode)
    }

    fn reads_flags(&self, instruction: &Instruction) -> bool {
        uses_flags(instruction.opcode)
    }

    fn finish(&self, blocks: &mut Vec<vlk_ir::ir::Block>) {
        super::exclusive_loops::recover(
            blocks,
            vlk_ir::ir::temporaries::AARCH64_ATOMIC,
            vlk_arch::arch::pointer_bytes(self.image.isa),
        );
    }
}

#[cfg(test)]
mod tests;
