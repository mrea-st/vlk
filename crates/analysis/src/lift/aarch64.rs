mod atomic;
mod authentication;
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
    Halving, absolute, absolute_difference, accumulated_high, complement, doubled,
    doubling_multiply_high, every_other, halved, held_left, held_narrow, held_shift, high_half,
    inserted, interleaved, lane_shift, lanes_in_memory, lanewise, leading_signs, looked_up,
    mixed_sum, narrowed, negated, neighbours_added, replicate, replicated, reverse_lanes, selected,
    shifted_right, transposed, variable_shift, widened, window,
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
use vlk_arch::arch::RegisterIndex;

use yaxpeax_arch::{Decoder, ReaderBuilder};
use yaxpeax_arm::armv8::a64::{self, Instruction, Operand, SizeCode};

use super::calls::bare;
use super::flags::{Flags, Test};
use super::{Decoded, Machine, Write, flags, reverse_bytes, rotate};
use vlk_arch::arch::aarch64::LR;
use vlk_ir::ir::arm32::PrivilegedCall;
use vlk_ir::ir::{
    BinOp, Cond, Expr, LaneOp, Operation, RegRef, ReturnInstruction, Rounding, Stmt, StmtKind,
};
use vlk_program::program::Outlined;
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
    /// that way and keeps values in the registers C preserves. Assembly of
    /// Go's register ABI shows by its stack pointer that it calls C.
    indirect: vlk_types::types::Convention,
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a vlk_program::program::Program, addr: u64) -> Self {
        let image = program.image();
        let indirect = if crate::lift::convention_of(program, addr).go_assembly() {
            vlk_types::types::Convention::of(image.isa, image.format, false)
        } else {
            crate::lift::pointer_convention(image, addr)
        };
        Self {
            out: super::Emitter::default(),
            program,
            image,
            indirect,
        }
    }

    /// In an object file a branch whose target the linker fills in encodes its own
    /// address: its relocation says where it goes.
    fn target_of(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        let encoded = branch_target(instruction, pc)?;
        Some(self.image.relocations.get(&pc).copied().unwrap_or(encoded))
    }

    /// `cond` under the flags; flags set in another block are unknown.
    fn test(&self, cond: Cond) -> Test {
        self.out.test(cond, vlk_base::target::Isa::AArch64)
    }

    fn hold(&mut self, value: Expr) -> Expr {
        self.out.hold(value)
    }

    fn read_simd(&self, slot: RegisterIndex, bits: u16) -> Expr {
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
    fn write_simd(&mut self, slot: RegisterIndex, bits: u16, (low, high): (Expr, Expr)) {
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

    /// The addresses of the low and the high half of the 128 bits at `address`.
    fn half_addresses(&self, address: &Expr) -> [Expr; 2] {
        let after = Expr::bin(BinOp::Add, address.clone(), Expr::number(8));
        if self.image.byte_order() == Some(object::Endianness::Big) {
            [after, address.clone()]
        } else {
            [address.clone(), after]
        }
    }

    fn simd_store(&mut self, slot: RegisterIndex, bits: u16, address: &Expr) {
        if bits == 128 {
            for (half, address) in (slot..).zip(self.half_addresses(address)) {
                self.out.store(address, Expr::reg(half, 64), 8);
            }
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

    fn read_reg(index: RegisterIndex, width: u8) -> Expr {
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
        let value = if dest.width == 32 {
            Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
        } else {
            value
        };
        self.out.assign(dest.index, value);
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
            Operand::Register(_, index) => Some(Self::read_reg(index.into(), width)),
            Operand::RegisterOrSP(_, 31) => Some(Expr::reg(31, 64)),
            // A 32-bit operand reads only the register's low half.
            Operand::RegisterOrSP(size, index) => {
                if size == SizeCode::X {
                    Some(Expr::reg(index.into(), 64))
                } else {
                    Some(Self::read_reg(index.into(), 32))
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
                    Self::read_reg(index.into(), source)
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
/// (`cfinv`, `axflag`) the decoder shows as one. A word that does not decode may.
fn sets_flags(instruction: &Instruction) -> bool {
    use a64::Opcode as O;
    matches!(
        instruction.opcode,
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
            | O::RMIF
            | O::SETF8
            | O::SETF16
            | O::SUBPS
            | O::FJCVTZS
            | O::HVC
            | O::SMC
            | O::Invalid
    ) || system::reads_random(instruction)
        || instruction.opcode == O::MSR && !system::writes_state_field(instruction)
}

fn possibly_written_registers(instruction: &Instruction) -> Vec<RegisterIndex> {
    let vector = |number: u16| {
        let slot = vlk_arch::arch::aarch64::V0 + 2 * RegisterIndex::from(number);
        [slot, slot + 1]
    };
    let mut out = Vec::new();
    for operand in instruction.operands {
        match operand {
            Operand::Register(_, 31) => {}
            Operand::Register(_, index) | Operand::RegisterOrSP(_, index) => {
                out.push(index.into());
            }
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
            | Operand::RegPostIndexReg(base, _) => out.push(base.into()),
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

/// A branch to `target` where the low `width` bits of `value` are, or are not, zero.
fn branch_on_zero(lifter: &mut Lifter, value: Expr, width: u8, target: u64, non_zero: bool) {
    lifter.out.stmts.push(Stmt::branch_if(
        if non_zero { Cond::Ne } else { Cond::Eq },
        width,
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
            let target = lifter.target_of(instruction, pc)?;
            // A branch the linker has yet to fill in encodes its own address, and is a tail
            // call; any other to itself is an endless loop.
            if target == pc && lifter.image.awaits_target(pc) {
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
        O::TBZ | O::Bcc(_) if authentication::ends_check(lifter.image, pc) => {
            let target = lifter.target_of(instruction, pc)?;
            lifter.out.stmts.push(Stmt::branch(target));
            return Some(true);
        }
        O::Bcc(code) | O::BCcc(code) => {
            let target = lifter.target_of(instruction, pc)?;
            let test = lifter.test_code(code);
            // Only a condition the flags here leave open names itself in the branch.
            let cond = Cond::from_code(code).unwrap_or(Cond::Eq);
            lifter.out.stmts.extend(test.branch(cond, target));
            return Some(true);
        }
        O::CBZ | O::CBNZ => {
            // `cbz w0` tests only the low half.
            let width = register_width(operands[0])?;
            let value = lifter.operand(operands[0], width)?;
            let target = lifter.target_of(instruction, pc)?;
            branch_on_zero(lifter, value, width, target, instruction.opcode == O::CBNZ);
            return Some(true);
        }
        O::TBZ | O::TBNZ => {
            let bit = Expr::number(1 << (immediate(operands[1])? & 63));
            let value = Expr::bin(BinOp::And, lifter.operand(operands[0], 64)?, bit);
            let target = lifter.target_of(instruction, pc)?;
            branch_on_zero(lifter, value, 64, target, instruction.opcode == O::TBNZ);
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
            let target = lifter.target_of(instruction, pc);
            if let Some(stub) = target.and_then(|at| lifter.image.argument_stubs.get(&at)) {
                lifter.out.set_flags(None);
                link(lifter, pc);
                let called = super::argument_stubs::call(CallKind::Invoke, lifter.program, stub);
                lifter.out.stmts.extend(called);
                return Some(false);
            }
            // An outlined sequence runs as part of its caller: it reads and
            // leaves flags and registers no call would.
            if let Some(body) = target
                .filter(|target| match outlined(lifter.program, *target) {
                    Outlined::Never => false,
                    Outlined::WhereFlagsAreRead => flags_read_from(lifter.image, pc + 4),
                    Outlined::Always => true,
                })
                .and_then(|target| returning_body(lifter.image, target))
            {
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
        | O::XPACLRI => {}
        O::HINT => system::hint(lifter, operands)?,
        // The next exclusive store follows an exclusive load of its own.
        O::CLREX => {}
        opcode if let Some((castagnoli, bits)) = checksum(opcode) => {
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
            lifter.out.push_writing(call);
        }
        O::SVC | O::HVC | O::SMC => {
            let call = match instruction.opcode {
                O::SVC => PrivilegedCall::Supervisor,
                O::HVC => PrivilegedCall::Hypervisor,
                _ => PrivilegedCall::Monitor,
            };
            let number = immediate(operands[0])? as u32;
            lifter
                .out
                .privileged_call(vlk_base::target::Isa::AArch64, call, number, pc);
        }
        _ => system::lift(lifter, instruction)?,
    }
    Some(false)
}

const OUTLINED_LIMIT: u64 = 32;

/// Whether a checksum is of the Castagnoli polynomial, and how many bits it adds.
fn checksum(opcode: a64::Opcode) -> Option<(bool, u8)> {
    use a64::Opcode as O;
    Some(match opcode {
        O::CRC32B => (false, 8),
        O::CRC32H => (false, 16),
        O::CRC32W => (false, 32),
        O::CRC32X => (false, 64),
        O::CRC32CB => (true, 8),
        O::CRC32CH => (true, 16),
        O::CRC32CW => (true, 32),
        O::CRC32CX => (true, 64),
        _ => return None,
    })
}

fn outlined(program: &vlk_program::program::Program, address: u64) -> Outlined {
    program.facts().outlined.get_or(address, || {
        let image = program.image();
        let Some(body) = returning_body(image, address) else {
            return Outlined::Never;
        };
        if named_outlined(image, address)
            || in_go_block_code(image, address)
            || leaves_preserved(program, address, &body)
        {
            Outlined::Always
        } else if body.iter().any(|step| sets_flags(&step.instruction)) {
            Outlined::WhereFlagsAreRead
        } else {
            Outlined::Never
        }
    })
}

fn named_outlined(image: &vlk_loader::loader::Image, address: u64) -> bool {
    image.functions.get(&address).is_some_and(|function| {
        function.name.iter().chain(&function.aliases).any(|name| {
            name.trim_start_matches('_')
                .starts_with("OUTLINED_FUNCTION_")
        })
    })
}

/// Whether `address` lies in the code Go zeroes or copies a block with, entered where as much
/// of it is left as the block needs. It takes the block in registers that no convention
/// passes an argument in.
fn in_go_block_code(image: &vlk_loader::loader::Image, address: u64) -> bool {
    let function = image.functions.range(..=address).next_back();
    function.is_some_and(|(_, function)| {
        image.go_code(function.addr)
            && matches!(
                function.name.as_deref(),
                Some("runtime.duffzero" | "runtime.duffcopy")
            )
    })
}

/// The instructions of Go's code that copies a block: a load and a store of 16 bytes each
/// for up to 2048 bytes, and a return.
const GO_BLOCK_LIMIT: u64 = 256;

fn instructions(
    image: &vlk_loader::loader::Image,
    address: u64,
    limit: u64,
) -> impl Iterator<Item = Decoded<Instruction>> + '_ {
    (0..=limit).map_while(move |index| {
        let pc = address.checked_add(index * 4)?;
        decode(image.read_vaddr(pc, 4)?, pc).0.pop()
    })
}

/// Whether the code at `address`, where a call returns, reads the flags
/// before it sets them. No convention keeps flags over a call, so a callee
/// that sets them is then a piece of its caller.
fn flags_read_from(image: &vlk_loader::loader::Image, address: u64) -> bool {
    instructions(image, address, OUTLINED_LIMIT)
        .find_map(|step| {
            let opcode = step.instruction.opcode;
            if uses_flags(&step.instruction) {
                Some(true)
            } else {
                (sets_flags(&step.instruction) || leaves(opcode)).then_some(false)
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
    let limit = if in_go_block_code(image, address) {
        GO_BLOCK_LIMIT
    } else {
        OUTLINED_LIMIT
    };
    let mut body = Vec::new();
    for step in instructions(image, address, limit) {
        if step.instruction.opcode == a64::Opcode::RET {
            let plain = matches!(step.instruction.operands[0],
                Operand::Register(_, register) if LR == RegisterIndex::from(register));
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
    if !matches!(
        convention,
        Convention::Aapcs64 | Convention::AppleArm64 | Convention::WindowsArm64
    ) {
        return false;
    }
    let general = 19..=28;
    let vectors = vlk_arch::arch::aarch64::V0..vlk_arch::arch::aarch64::V0 + 64;
    let mut stored = rustc_hash::FxHashSet::default();
    lifted(program, address, body).iter().any(|stmt| {
        match &stmt.kind {
            StmtKind::Store { value, .. } => {
                vlk_ir::ir::visit::collect_reads(value, &mut stored);
            }
            StmtKind::Assign { dest, .. } => {
                return (general.contains(&dest.index) || vectors.contains(&dest.index))
                    && !convention.clobbered().contains(dest.index)
                    && !stored.contains(&dest.index);
            }
            _ => {}
        }
        false
    })
}

fn lifted(
    program: &vlk_program::program::Program,
    address: u64,
    body: &[Decoded<Instruction>],
) -> Vec<Stmt> {
    let mut lifter = Lifter::new(program, address);
    for step in body {
        Machine::step(&mut lifter, &step.instruction, step.pc);
    }
    lifter.out.stmts
}

/// The general registers in which the sequence at `address` leaves its callers a value, where
/// it runs as a piece of each: those it writes and does not read again, and those the
/// convention preserves.
pub(crate) fn left_by_sequence(
    program: &vlk_program::program::Program,
    address: u64,
) -> Vec<RegisterIndex> {
    if program.image().isa != vlk_base::target::Isa::AArch64
        || !matches!(outlined(program, address), Outlined::Always)
    {
        return Vec::new();
    }
    let body = returning_body(program.image(), address).unwrap_or_default();
    let preserved = 19..=28;
    let mut read = rustc_hash::FxHashSet::default();
    let mut left = std::collections::BTreeSet::new();
    for stmt in lifted(program, address, &body).iter().rev() {
        if let StmtKind::Assign { dest, .. } = &stmt.kind
            && dest.index < LR
            && (preserved.contains(&dest.index) || !read.contains(&dest.index))
        {
            left.insert(dest.index);
        }
        read.extend(vlk_ir::ir::visit::statement_reads(stmt));
    }
    left.into_iter().collect()
}

fn uses_flags(instruction: &Instruction) -> bool {
    use a64::Opcode as O;
    matches!(
        instruction.opcode,
        O::Bcc(0..14)
            | O::BCcc(0..14)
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
    ) || system::reads_flags(instruction)
}

/// Whether control may go elsewhere than to the next instruction.
fn leaves(opcode: a64::Opcode) -> bool {
    use a64::Opcode as O;
    matches!(
        opcode,
        O::B | O::Bcc(_)
            | O::BCcc(_)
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

/// The target that a direct branch or call encodes.
pub(super) fn branch_target(instruction: &Instruction, pc: u64) -> Option<u64> {
    use a64::Opcode as O;
    let operand = match instruction.opcode {
        O::B | O::Bcc(_) | O::BCcc(_) | O::BL => 0,
        O::CBZ | O::CBNZ => 1,
        O::TBZ | O::TBNZ => 2,
        _ => return None,
    };
    match instruction.operands[operand] {
        Operand::PCOffset(offset) => Some(pc.wrapping_add(offset as u64)),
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

/// Encodings the manual reserves although the decoder names an instruction for them, as
/// the bits of a word they fix and the values of those.
const RESERVED: [(u32, u32); 33] = [
    // Shifts of a W register by 32 or more, and an addition of one rotated.
    (0x9f00_8000, 0x0a00_8000),
    (0x9f20_8000, 0x0b00_8000),
    (0x1fe0_0000, 0x0bc0_0000),
    // Additions of an extended register shifted by more than 4, or with bits 23:22 set.
    (0x1f20_1400, 0x0b20_1400),
    (0x1f20_1800, 0x0b20_1800),
    (0x1f60_0000, 0x0b60_0000),
    (0x1fa0_0000, 0x0ba0_0000),
    // An immediate moved to the upper half of a W register.
    (0x9fc0_0000, 0x12c0_0000),
    // An index extended from a byte or a halfword.
    (0x3b20_4c00, 0x3820_0800),
    // Fixed-point conversions of a W register with more than 32 fraction bits.
    (0xff20_8000, 0x1e00_0000),
    // Structures of two or more elements in vectors of one.
    (0xff20_fc00, 0x0c00_0c00),
    (0xff20_fc00, 0x0c00_4c00),
    (0xff20_fc00, 0x0c00_8c00),
    // Narrowing and widening shifts whose narrow lanes have 64 bits.
    (0x9fc0_fc00, 0x0f40_8400),
    (0x9fc0_fc00, 0x0f40_8c00),
    (0x9fc0_fc00, 0x0f40_9400),
    (0x9fc0_fc00, 0x0f40_9c00),
    (0x9fc0_fc00, 0x0f40_a400),
    // Halving, minimum, maximum, difference and product of 64-bit lanes.
    (0x9fe0_fc00, 0x0ee0_0400),
    (0x9fe0_fc00, 0x0ee0_1400),
    (0x9fe0_fc00, 0x0ee0_2400),
    (0x9fe0_fc00, 0x0ee0_6400),
    (0x9fe0_fc00, 0x0ee0_6c00),
    (0x9fe0_fc00, 0x0ee0_7400),
    (0x9fe0_fc00, 0x0ee0_7c00),
    (0x9fe0_fc00, 0x0ee0_9400),
    (0x9fe0_fc00, 0x0ee0_9c00),
    (0x9fe0_fc00, 0x0ee0_a400),
    (0x9fe0_fc00, 0x0ee0_ac00),
    (0x9fe0_fc00, 0x0ee0_b400),
    // Doubling products of bytes, and polynomial ones of wider lanes.
    (0x9fe0_fc00, 0x0e20_b400),
    (0xbfe0_fc00, 0x2e60_9c00),
    (0xbfe0_fc00, 0x2ea0_9c00),
];

fn reserved(word: [u8; 4]) -> bool {
    let word = u32::from_le_bytes(word);
    RESERVED
        .iter()
        .any(|(fixed, values)| word & fixed == *values)
}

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

/// The instruction of a word, `Invalid` for one the manual leaves unallocated.
pub(super) fn decode_word(word: [u8; 4]) -> Instruction {
    // Go's assembler marks code that is never reached with a word no processor decodes: it
    // traps like `udf`.
    let word = if u32::from_le_bytes(word) == GO_UNDEFINED {
        [0; 4]
    } else {
        word
    };
    if let Some(instruction) = widening_product(u32::from_le_bytes(word)) {
        return instruction;
    }
    let mut reader = ReaderBuilder::<u64, u8>::read_at(&word[..], 0);
    match a64::InstDecoder::default().decode(&mut reader) {
        Ok(mut instruction) if !reserved(word) && !same_single_doubles(&instruction) => {
            written_register(&word, &mut instruction);
            instruction
        }
        _ => bounded_rounding(u32::from_le_bytes(word)).unwrap_or_default(),
    }
}

/// `frint32x` and `frint64x` of vectors, which the decoder does not know.
fn bounded_rounding(word: u32) -> Option<Instruction> {
    use a64::{Opcode, SIMDSizeCode};
    let opcode = match word & 0xbfbf_fc00 {
        0x2e21_e800 => Opcode::FRINT32X,
        0x2e21_f800 => Opcode::FRINT64X,
        _ => return None,
    };
    let (size, lane) = match (word >> 30 & 1, word >> 22 & 1) {
        (0, 0) => (SIMDSizeCode::D, SIMDSizeCode::S),
        (1, 0) => (SIMDSizeCode::Q, SIMDSizeCode::S),
        (1, _) => (SIMDSizeCode::Q, SIMDSizeCode::D),
        _ => return None,
    };
    let vector = |low: u32| Operand::SIMDRegisterElements(size, (word >> low & 31) as u16, lane);
    Some(Instruction {
        opcode,
        operands: [vector(0), vector(5), Operand::Nothing, Operand::Nothing],
    })
}

/// The products of halves added to singles. The decoder does not know those of two vectors,
/// and by an element takes the ones of the upper halves for the ones of the lower.
fn widening_product(word: u32) -> Option<Instruction> {
    use a64::{Opcode, SIMDSizeCode};
    let opcode = match (word & 0xbfe0_fc00, word & 0xbfc0_f400) {
        (0x0e20_ec00, _) | (_, 0x0f80_0000) => Opcode::FMLAL,
        (0x0ea0_ec00, _) | (_, 0x0f80_4000) => Opcode::FMLSL,
        (0x2e20_cc00, _) | (_, 0x2f80_8000) => Opcode::FMLAL2,
        (0x2ea0_cc00, _) | (_, 0x2f80_c000) => Opcode::FMLSL2,
        _ => return None,
    };
    let field = |low: u32, bits: u32| (word >> low & ((1 << bits) - 1)) as u16;
    let size = if field(30, 1) == 1 {
        SIMDSizeCode::Q
    } else {
        SIMDSizeCode::D
    };
    let vector = |number, lane| Operand::SIMDRegisterElements(size, number, lane);
    let by_element = field(24, 1) == 1;
    let factor = if by_element {
        let index = (field(11, 1) << 2 | field(20, 2)) as u8;
        Operand::SIMDRegisterElementsLane(SIMDSizeCode::Q, field(16, 4), SIMDSizeCode::H, index)
    } else {
        vector(field(16, 5), SIMDSizeCode::H)
    };
    Some(Instruction {
        opcode,
        operands: [
            vector(field(0, 5), SIMDSizeCode::S),
            vector(field(5, 5), SIMDSizeCode::H),
            factor,
            Operand::Nothing,
        ],
    })
}

fn undecodable(instruction: &Instruction) -> bool {
    instruction.opcode == a64::Opcode::Invalid
}

pub(super) fn decode(bytes: &[u8], addr: u64) -> (Vec<Decoded<Instruction>>, Option<String>) {
    let words = bytes.as_chunks().0;
    let mut decoded = Vec::with_capacity(words.len());
    let mut pc = addr;
    for word in words {
        let Some(next) = pc.checked_add(4) else {
            return (
                decoded,
                Some(format!("instruction address overflows at 0x{pc:x}")),
            );
        };
        decoded.push(Decoded {
            pc,
            next,
            instruction: decode_word(*word),
        });
        pc = next;
    }
    super::known(decoded, undecodable)
}

impl Machine for Lifter<'_> {
    type Instruction = Instruction;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    fn branch_target(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        self.target_of(instruction, pc)
    }

    fn jump_target(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        (self.target_of(instruction, pc)).filter(|_| instruction.opcode != a64::Opcode::BL)
    }

    fn step(&mut self, instruction: &Instruction, pc: u64) -> bool {
        if undecodable(instruction) {
            self.out.stmts.push(super::undecodable(pc));
            return false;
        }
        let from = self.out.stmts.len();
        let lifted = lift_instruction(self, instruction, pc);
        let rounded = self.out.round_from(from);
        lifted.filter(|_| rounded).unwrap_or_else(|| {
            let note = format!("{:?} at 0x{pc:x}", instruction.opcode);
            self.out.give_up(from, note);
            false
        })
    }

    fn returned(&self, instruction: &Instruction) -> Option<ReturnInstruction> {
        use a64::Opcode as O;
        let target = match instruction.opcode {
            O::RET => self.operand(instruction.operands[0], 64),
            O::RETAA | O::RETAB | O::RETAASPPC | O::RETABSPPC | O::RETAASPPCR | O::RETABSPPCR => {
                None
            }
            _ => return None,
        };
        Some(ReturnInstruction {
            target,
            released: 0,
        })
    }

    fn written(&mut self, instruction: &Instruction) -> Option<Vec<RegisterIndex>> {
        use a64::Opcode as O;
        let opaque = matches!(instruction.opcode, O::Invalid | O::SVC | O::HVC | O::SMC);
        (!opaque).then(|| possibly_written_registers(instruction))
    }

    fn used(&mut self, instruction: &Instruction) -> Option<Vec<RegisterIndex>> {
        (instruction.opcode == a64::Opcode::MRS).then(Vec::new)
    }

    fn sets_flags(&self, instruction: &Instruction) -> bool {
        // Darwin tells by the carry whether a call failed.
        let darwin = self.image.format == vlk_base::target::Format::MachO;
        sets_flags(instruction) || darwin && instruction.opcode == a64::Opcode::SVC
    }

    fn reads_flags(&self, instruction: &Instruction) -> bool {
        uses_flags(instruction)
    }

    fn finish(&self, blocks: &mut Vec<vlk_ir::ir::Block>) {
        system::refuse_changed_status(blocks);
        let observed = vlk_ir::ir::temporaries::AARCH64_ATOMIC;
        super::exclusive_loops::recover(blocks, observed, self.image.isa);
    }
}

#[cfg(test)]
mod tests;
