mod atomic;
mod bits;
mod float;
mod integer;
mod legacy;
mod machine;
mod operands;
pub(super) mod string;
mod system;
mod vector;
mod wide_registers;
mod x87;

use integer::{
    add_through, binary, condition, hold, hold_at, lift_bits, lift_count, lift_exchange, lift_lahf,
    lift_mul_high, shift, signed_product_lost, stack_adjust, stack_reads_before, unknown_flags,
    wide_divide, with_carry,
};
use operands::{
    effective_address, gpr, in_segment, load_at, memory_address, memory_width, operand,
    operand_width, write_destination, write_operand,
};
use string::{lift_string, string_size};
use vlk_arch::arch::RegisterIndex;
pub(crate) use wide_registers::clobber_wide_registers;
pub(super) use x87::returned_float;
use x87::{call_leaving_results, lift_x87};
pub(crate) use x87::{
    float_result, leave_extended, leaves_extended, long_double_result, unknown_results,
};

use iced_x86::{
    ConditionCode, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register,
    RflagsBits,
};
use vlk_arch::arch::x86::{RAX, RBP, RCX, RDX, RSP};
use vlk_base::target::{Format, Isa};

use super::calls::{bare, syscall};
use super::flags::{Flags, Test};
use super::{Decoded, Machine, Write, call_through_as, flags, reverse_bytes, rotate};
use crate::lift::WholeProgram;
use vlk_ir::ir::semantics::mask;
use vlk_ir::ir::{
    BinOp, Block, Cond, Expr, LaneOp, MachineInstruction, Operation, Ordering, RegRef,
    ReturnInstruction, Stmt, StmtKind,
};
use vlk_loader::loader::{Image, X87Precision};
use vlk_types::types::{CallKind, Convention, Precision};

/// The flags conditions read; the direction flag is none of them.
const CONDITION_FLAGS: u32 = RflagsBits::CF
    | RflagsBits::PF
    | RflagsBits::AF
    | RflagsBits::ZF
    | RflagsBits::SF
    | RflagsBits::OF;

pub(super) const DIRECTION: RegisterIndex = vlk_ir::ir::temporaries::DIRECTION;

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    info: iced_x86::InstructionInfoFactory,
    /// The `hlt` instructions that wait for an interrupt.
    interruptible: rustc_hash::FxHashSet<u64>,
    /// The body of a `rep` string instruction's loop, after its test.
    extra: Vec<(Block, super::carry::Exit)>,
    program: &'a vlk_program::program::Program,
    image: &'a Image,
    /// The convention of a call through a pointer.
    indirect: Convention,
    x87: x87::Stack,
}

impl<'a> Lifter<'a> {
    pub(super) fn new(program: &'a vlk_program::program::Program, addr: u64) -> Self {
        let image = program.image();
        Self {
            out: super::Emitter::default(),
            info: iced_x86::InstructionInfoFactory::new(),
            interruptible: rustc_hash::FxHashSet::default(),
            extra: Vec::new(),
            program,
            image,
            indirect: crate::lift::pointer_convention(image, addr),
            x87: x87::Stack::default(),
        }
    }

    fn word_bits(&self) -> u8 {
        if self.image.isa == Isa::I386 { 32 } else { 64 }
    }

    fn set_flags(&mut self, flags: Flags) {
        self.out.set_flags(Some(flags));
    }

    /// The flags as they are before the instruction being lifted sets its own.
    fn earlier(&self) -> Option<&Flags> {
        self.out.flags.pending.as_ref()
    }

    fn test(&self, cond: Cond) -> Test {
        self.out.test(cond, Isa::X86_64)
    }

    fn condition_test(&self, code: ConditionCode) -> Test {
        let parity = |even| self.out.ask(flags::PARITY, |flags| flags.parity(even));
        match code {
            ConditionCode::p => parity(true),
            ConditionCode::np => parity(false),
            code => condition(code).map_or(Test::Unknown, |cond| self.test(cond)),
        }
    }

    fn carry(&self) -> Option<Expr> {
        self.test(Cond::Cc).select(Expr::number(1), Expr::number(0))
    }

    fn read_reg(index: RegisterIndex, width: u8) -> Expr {
        let slot = Expr::reg(index, 64);
        match width {
            32 => Expr::bin(BinOp::And, slot, Expr::number(0xffff_ffff)),
            16 => Expr::bin(BinOp::And, slot, Expr::number(0xffff)),
            8 => Expr::bin(BinOp::And, slot, Expr::number(0xff)),
            _ => slot,
        }
    }

    fn assign(&mut self, index: RegisterIndex, width: u8, value: Expr) {
        let value = match width {
            32 => Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff)),
            16 | 8 => {
                let bits = if width == 16 { 16 } else { 8 };
                let mask = (1u64 << bits) - 1;
                let keep = Expr::bin(BinOp::And, Expr::reg(index, 64), Expr::number(!mask));
                let inserted = Expr::bin(BinOp::And, value, Expr::number(mask));
                Expr::bin(BinOp::Or, keep, inserted)
            }
            _ => value,
        };
        self.out.assign(index, value);
    }
}

fn written_registers(
    instruction_info_factory: &mut iced_x86::InstructionInfoFactory,
    instruction: &Instruction,
) -> Vec<RegisterIndex> {
    use iced_x86::OpAccess;
    accessed_registers(instruction_info_factory, instruction, |used| {
        matches!(
            used.access(),
            OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite | OpAccess::ReadCondWrite
        )
    })
}

fn accessed_registers(
    instruction_info_factory: &mut iced_x86::InstructionInfoFactory,
    instruction: &Instruction,
    counts: impl Fn(&iced_x86::UsedRegister) -> bool,
) -> Vec<RegisterIndex> {
    let mut out = Vec::new();
    let used = instruction_info_factory.info(instruction).used_registers();
    for used in used.iter().filter(|used| counts(used)) {
        let register = used.register();
        if let Some((index, _)) = gpr(register.full_register()) {
            out.push(index);
        } else if register.is_xmm() || register.is_ymm() || register.is_zmm() {
            // A VEX or EVEX write clears the bits above it.
            out.extend((0..8).filter_map(|part| {
                vlk_arch::arch::x86::vector_slot(register.number() as RegisterIndex, part)
            }));
        } else if register.is_k() {
            out.push(vlk_arch::arch::x86::K0 + register.number() as RegisterIndex);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn resolved_target(instruction: &Instruction, relocation_target: Option<u64>) -> u64 {
    relocation_target.unwrap_or_else(|| instruction.near_branch_target())
}

fn return_address_register(image: &Image, target: u64) -> Option<RegisterIndex> {
    let end = target.checked_add(4)?;
    if !image.sections.iter().any(|section| {
        section.executable
            && section.vaddr <= target
            && section
                .vaddr
                .checked_add(section.size)
                .is_some_and(|limit| end <= limit)
    }) {
        return None;
    }
    let Some([0x8b, modrm, 0x24, 0xc3]) = image.read_vaddr(target, 4) else {
        return None;
    };
    if modrm & 0xc7 != 0x04 {
        return None;
    }
    let register = RegisterIndex::from((modrm >> 3) & 7);
    if register == RSP {
        return None;
    }
    Some(register)
}

/// A call. Returns whether it ends the block: a call through the slot
/// of an import that does not return.
fn call(lifter: &mut Lifter, ins: &Instruction, relocation_target: Option<u64>) -> Option<bool> {
    if lifter.image.isa == Isa::I386 && ins.op0_kind() == OpKind::NearBranch32 {
        let target = resolved_target(ins, relocation_target);
        let return_register = return_address_register(lifter.image, target);
        if target == ins.next_ip() || return_register.is_some() {
            stack_adjust(lifter, -4);
            let return_address = Expr::address(ins.next_ip());
            lifter
                .out
                .store(Lifter::read_reg(RSP, 32), return_address, 4);
            if let Some(register) = return_register {
                lifter.assign(register, 32, Expr::address(ins.next_ip()));
                stack_adjust(lifter, 4);
            }
            return Some(false);
        }
    }
    // A call leaves the flags undefined: none of the compare before
    // it is read after it.
    lifter.out.set_flags(None);
    if matches!(
        ins.op0_kind(),
        OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64
    ) {
        let target = resolved_target(ins, relocation_target);
        let call = bare(CallKind::Invoke, lifter.program, Some(target));
        call_leaving_results(lifter, ins, call);
    } else {
        let through = operand(ins, 0)?;
        // A pointer the image fills itself is a call to its function.
        if let Some(target) = super::pointer_target(lifter.image, &through) {
            let call = bare(CallKind::Invoke, lifter.program, Some(target));
            call_leaving_results(lifter, ins, call);
        } else {
            let noreturn = super::import_called(lifter.image, &through)
                .is_some_and(|summary| summary.noreturn);
            let cleanup = vlk_prototypes::prototypes::import_name(lifter.image, &through)
                .and_then(|name| vlk_prototypes::prototypes::i386_import(lifter.image, name))
                .map_or(0, |properties| properties.1);
            let call = call_through_as(CallKind::Invoke, lifter.image, through, lifter.indirect);
            call_leaving_results(lifter, ins, call);
            if cleanup != 0 {
                stack_adjust(lifter, i64::from(cleanup));
            }
            if noreturn {
                lifter.out.stmts.push(Stmt::trap());
                return Some(true);
            }
        }
    }
    lifter.assign(DIRECTION, 64, Expr::number(0));
    Some(false)
}

/// A jump: a branch where the instruction names its target, a tail call
/// where it goes through a pointer to a function, and an indirect branch
/// otherwise.
fn jump(lifter: &mut Lifter, ins: &Instruction, relocation_target: Option<u64>) -> Option<()> {
    if relocation_target.is_some()
        || matches!(
            ins.op0_kind(),
            OpKind::NearBranch16 | OpKind::NearBranch32 | OpKind::NearBranch64
        )
    {
        // Whether a jump out of the function is a tail call is
        // decided once its blocks are known.
        lifter
            .out
            .stmts
            .push(Stmt::branch(resolved_target(ins, relocation_target)));
    } else {
        let target = match linkage_slot(lifter.image, ins) {
            Some(slot) => load_at(Expr::address(slot), 4),
            None => operand(ins, 0)?,
        };
        match super::pointer_target(lifter.image, &target) {
            Some(target) => lifter.out.stmts.extend([
                bare(CallKind::Tail, lifter.program, Some(target)),
                Stmt::ret(Expr::reg(vlk_arch::arch::RETURN, 64)),
            ]),
            // A jump through an import's slot calls it for the result.
            None if let Some(summary) = super::import_called(lifter.image, &target) => {
                lifter.out.stmts.push(call_through_as(
                    CallKind::Tail,
                    lifter.image,
                    target,
                    lifter.indirect,
                ));
                lifter.out.stmts.push(if summary.noreturn {
                    Stmt::trap()
                } else {
                    Stmt::ret(Lifter::read_reg(RAX, lifter.word_bits()))
                });
            }
            None => lifter.out.stmts.push(Stmt::jump(target)),
        }
    }
    Some(())
}

/// The slot an i386 linkage stub jumps through, which it names from ebx: the caller's
/// address of the global offset table.
fn linkage_slot(image: &Image, ins: &Instruction) -> Option<u64> {
    if image.isa != Isa::I386
        || ins.memory_base() != Register::EBX
        || ins.memory_index() != Register::None
        || !image.section_at(ins.ip())?.holds_stubs()
    {
        return None;
    }
    let table = offset_table(image)?;
    Some(u64::from(
        (table as u32).wrapping_add(ins.memory_displacement32()),
    ))
}

/// The bytes of stack arguments that `instruction` takes off, for a return.
pub(super) fn released(instruction: &Instruction) -> Option<u16> {
    (instruction.flow_control() == FlowControl::Return).then(|| {
        if instruction.op_count() == 0 {
            0
        } else {
            instruction.immediate16()
        }
    })
}

/// The address position-independent i386 code counts its data from.
pub(crate) fn offset_table(image: &Image) -> Option<u64> {
    if image.isa != Isa::I386 {
        return None;
    }
    [".got.plt", ".got"]
        .into_iter()
        .find_map(|name| image.sections.iter().find(|section| section.name == name))
        .map(|section| section.vaddr)
}

/// Appends the statements of `ins` and tells whether it ends the block; none where its
/// form is not lifted.
fn lift_instruction(
    lifter: &mut Lifter,
    ins: &Instruction,
    relocation_target: Option<u64>,
) -> Option<bool> {
    use Mnemonic::*;
    if atomic::is_atomic(ins) {
        atomic::lift(lifter, ins)?;
        return Some(false);
    }
    let mnemonic = ins.mnemonic();
    match mnemonic {
        Mov if system::is_move(ins) => system::lift(lifter, ins)?,
        Mov => write_destination(lifter, ins, operand(ins, 1)?)?,
        Lea => {
            let (index, width) = gpr(ins.op0_register())?;
            lifter.assign(index, width, effective_address(ins));
        }
        Add => binary(lifter, ins, BinOp::Add)?,
        Sub => binary(lifter, ins, BinOp::Sub)?,
        And => binary(lifter, ins, BinOp::And)?,
        Or => binary(lifter, ins, BinOp::Or)?,
        Xor => binary(lifter, ins, BinOp::Xor)?,
        Mul => lift_mul_high(lifter, ins, false)?,
        Imul if ins.op_count() == 1 => lift_mul_high(lifter, ins, true)?,
        Imul => {
            let first = ins.op_count() - 2;
            let (a, b) = (operand(ins, first)?, operand(ins, first + 1)?);
            let width = operand_width(ins, 0)?;
            lifter.set_flags(Flags::product(signed_product_lost(&a, &b, width)));
            write_destination(lifter, ins, Expr::bin(BinOp::Mul, a, b))?;
        }
        Cmp => {
            let (a, b) = (operand(ins, 0)?, operand(ins, 1)?);
            lifter.set_flags(Flags::difference(operand_width(ins, 0)?, a, b));
        }
        Test => {
            let masked = Expr::bin(BinOp::And, operand(ins, 0)?, operand(ins, 1)?);
            lifter.set_flags(Flags::logic(operand_width(ins, 0)?, masked));
        }
        Shl | Sal => shift(lifter, ins, BinOp::Shl)?,
        Shr => shift(lifter, ins, BinOp::Shr)?,
        Sar => shift(lifter, ins, BinOp::Sar)?,
        Movzx => write_destination(lifter, ins, operand(ins, 1)?)?,
        Movsx | Movsxd => {
            let value = sign_extended(operand(ins, 1)?, operand_width(ins, 1)?);
            write_destination(lifter, ins, value)?;
        }
        // The accumulator widened to twice its width.
        Cbw | Cwde | Cdqe => {
            let width = match mnemonic {
                Cbw => 8,
                Cwde => 16,
                _ => 32,
            };
            let value = sign_extended(Lifter::read_reg(RAX, width), width);
            lifter.assign(RAX, 2 * width, value);
        }
        // rdx (edx, dx) receives copies of the accumulator's sign bit.
        Cwd | Cdq | Cqo => {
            let width = match mnemonic {
                Cwd => 16,
                Cdq => 32,
                _ => 64,
            };
            let sign = Expr::op(
                BinOp::Sar,
                width,
                Lifter::read_reg(RAX, width),
                Expr::number(u64::from(width) - 1),
            );
            lifter.assign(RDX, width, sign);
        }
        Neg => {
            let value = operand(ins, 0)?;
            let width = operand_width(ins, 0)?;
            lifter.set_flags(Flags::difference(width, Expr::number(0), value.clone()));
            let negated = Expr::bin(BinOp::Sub, Expr::number(0), value);
            write_destination(lifter, ins, negated)?;
        }
        Not => {
            let ones = Expr::number(mask(operand_width(ins, 0)?.into()));
            let inverted = Expr::bin(BinOp::Xor, operand(ins, 0)?, ones);
            write_destination(lifter, ins, inverted)?;
        }
        // Both leave the carry as it was.
        Inc | Dec => {
            let (value, one) = (operand(ins, 0)?, Expr::number(1));
            let width = operand_width(ins, 0)?;
            let (op, flags) = if mnemonic == Inc {
                (BinOp::Add, Flags::sum(width, value.clone(), one.clone()))
            } else {
                (
                    BinOp::Sub,
                    Flags::difference(width, value.clone(), one.clone()),
                )
            };
            lifter.set_flags(flags.keeping(flags::CARRY, lifter.earlier()));
            write_destination(lifter, ins, Expr::bin(op, value, one))?;
        }
        Div | Idiv => {
            let (divisor, width) = (operand(ins, 0)?, operand_width(ins, 0)?);
            wide_divide(lifter, mnemonic == Idiv, width, divisor);
        }
        Adc => with_carry(lifter, ins, false)?,
        Sbb => with_carry(lifter, ins, true)?,
        Adcx | Adox => add_through(lifter, ins)?,
        Xchg | Xadd | Cmpxchg => lift_exchange(lifter, ins)?,
        Rol | Ror | Rcl | Rcr | Shld | Shrd | Bswap | Bt | Bts | Btr | Btc => {
            lift_bits(lifter, ins)?
        }
        Tzcnt | Lzcnt | Popcnt | Bsf | Bsr => lift_count(lifter, ins)?,
        // The Castagnoli checksum, updated with the source's bytes.
        Crc32 => {
            let crc = Expr::bin(BinOp::And, operand(ins, 0)?, Expr::number(0xffff_ffff));
            let op = Operation::Crc32 {
                castagnoli: true,
                bits: operand_width(ins, 1)?,
            };
            write_destination(lifter, ins, Expr::apply(op, vec![crc, operand(ins, 1)?]))?;
        }
        Push => {
            let bytes = ins.stack_pointer_increment().unsigned_abs() as u8;
            // The value is read before the stack pointer moves.
            let value = match system::segment(lifter, ins.op0_register()) {
                Some(selector) => selector,
                None => stack_reads_before(operand(ins, 0)?, bytes.into()),
            };
            stack_adjust(lifter, -i64::from(bytes));
            lifter.out.store(Lifter::read_reg(RSP, 64), value, bytes);
        }
        Pop if ins.op0_register().is_segment_register() => system::pop_segment(lifter, ins)?,
        Pop => {
            let bytes = operand_width(ins, 0)? / 8;
            let value = load_at(Lifter::read_reg(RSP, 64), bytes);
            match gpr(ins.op0_register()) {
                Some((index, width)) if index != RSP => {
                    lifter.assign(index, width, value);
                    stack_adjust(lifter, bytes.into());
                }
                // A stack pointer popped, and the address of one in memory, come after
                // the pointer moves.
                _ => {
                    let value = hold(lifter, value);
                    stack_adjust(lifter, bytes.into());
                    write_destination(lifter, ins, value)?;
                }
            }
        }
        Leave => {
            let bits = lifter.word_bits();
            let base = Lifter::read_reg(RBP, bits);
            lifter.assign(RSP, bits, base.clone());
            lifter.assign(RBP, bits, load_at(base, bits / 8));
            stack_adjust(lifter, i64::from(bits / 8));
        }
        Call => return call(lifter, ins, relocation_target),
        Jmp => {
            jump(lifter, ins, relocation_target)?;
            return Some(true);
        }
        Iret | Iretd | Iretq | Sysret | Sysretq | Sysexit | Sysexitq => {
            lifter.out.stmts.push(Stmt {
                at: None,
                kind: StmtKind::ExceptionReturn,
            });
            return Some(true);
        }
        Ret | Retf => {
            let bits = lifter.word_bits();
            let value = lifter.x87.returned();
            lifter.out.stmts.push(Stmt::ret(
                value.unwrap_or_else(|| Lifter::read_reg(RAX, bits)),
            ));
            return Some(true);
        }
        Syscall => {
            let call = syscall(Convention::SyscallX86, lifter.image.isa, None);
            lifter.out.push_writing(call);
        }
        Int if ins.immediate8() == 0x80 && lifter.image.isa == Isa::I386 => {
            let call = syscall(Convention::SyscallI386, lifter.image.isa, None);
            lifter.out.push_writing(call);
        }
        // `hlt` faults outside the kernel. In it, execution goes on after an
        // interrupt, which `sti` before it lets in.
        Hlt if lifter.interruptible.contains(&ins.ip()) => system::lift(lifter, ins)?,
        // Vector 0x29 is the fast failure of a PE image's system, which ends the
        // process.
        Int if ins.immediate8() != 3
            && !(ins.immediate8() == 0x29 && lifter.image.format == Format::Pe) =>
        {
            system::lift(lifter, ins)?;
        }
        Int | Int3 | Ud2 | Hlt => {
            lifter.out.stmts.push(Stmt::trap());
            return Some(true);
        }
        // Hints change nothing a program sees, and `emms` only empties the x87 stack, which
        // is told of each instruction after it.
        Nop | Emms | Endbr32 | Endbr64 | Reservednop | Pause | Wait | Prefetchnta | Prefetcht0
        | Prefetcht1 | Prefetcht2 | Prefetchw => {}
        Mfence | Lfence | Sfence => {
            lifter.out.preserve(Write::Memory);
            lifter.out.stmts.push(Stmt::machine(
                match mnemonic {
                    Mfence => MachineInstruction::Fence(Ordering::SeqCst),
                    _ => MachineInstruction::X86Fence {
                        stores: mnemonic == Sfence,
                    },
                },
                Vec::new(),
                Vec::new(),
            ));
        }
        Std | Cld => lifter.assign(DIRECTION, 64, Expr::number(u64::from(mnemonic == Std))),
        Clc | Stc | Cmc => {
            let carry = match mnemonic {
                Cmc => lifter
                    .carry()
                    .map(|carry| Expr::bin(BinOp::Xor, carry, Expr::number(1))),
                _ => Some(Expr::number(u64::from(mnemonic == Stc))),
            };
            if carry.is_none() {
                unknown_flags(lifter, ins, flags::CARRY)?;
            }
            let flags = Flags::carry_if_known(carry);
            lifter.set_flags(flags.keeping(flags::ALL & !flags::CARRY, lifter.earlier()));
        }
        Lahf => lift_lahf(lifter, ins)?,
        // Overflow, which `ah` does not hold, stays as it was.
        Sahf => {
            let overflow = lifter
                .test(Cond::Vs)
                .select(Expr::number(1), Expr::number(0));
            let ah = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, Expr::reg(RAX, 64), Expr::number(8)),
                Expr::number(0xff),
            );
            lifter.set_flags(Flags::stored(ah, overflow));
        }
        _ if ins.flow_control() == FlowControl::ConditionalBranch => {
            let target = resolved_target(ins, relocation_target);
            if ins.is_jcx_short() || ins.is_loop() || ins.is_loopcc() {
                counted_branch(lifter, ins, target);
            } else {
                let stmt = conditional_branch(lifter, ins.condition_code(), target);
                lifter.out.stmts.extend(stmt);
            }
            return Some(true);
        }
        _ if ins.condition_code() != ConditionCode::None => conditional(lifter, ins)?,
        _ if string_size(ins).is_some() => return Some(lift_string(lifter, ins)),
        _ => {
            if vector::lift(lifter, ins).is_none()
                && machine::lift(lifter, mnemonic).is_none()
                && system::lift(lifter, ins).is_none()
                && legacy::lift(lifter, ins).is_none()
                && lift_x87(lifter, ins).is_none()
            {
                bits::lift(lifter, ins)?;
            }
        }
    }
    Some(false)
}

/// `cmovcc` and `setcc`.
fn conditional(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    let test = lifter.condition_test(ins.condition_code());
    let (name, value) = match ins.op_count() {
        1 => ("setcc", test.select(Expr::number(1), Expr::number(0))),
        2 => ("cmov", test.select(operand(ins, 1)?, operand(ins, 0)?)),
        _ => return None,
    };
    let Some(value) = value else {
        let note = format!("{name} without compare at 0x{:x}", ins.ip());
        lifter.out.stmts.push(Stmt::unsupported(note));
        return Some(());
    };
    write_destination(lifter, ins, value)
}

fn sign_extended(value: Expr, bits: u8) -> Expr {
    Expr::SignExtend {
        value: Box::new(value),
        width: bits / 8,
    }
}

/// A branch to `target` where `code` holds; none where it never does.
fn conditional_branch(lifter: &mut Lifter, code: ConditionCode, target: u64) -> Option<Stmt> {
    let test = match (lifter.condition_test(code), condition(code)) {
        (test, Some(cond)) => return test.branch(cond, target),
        // No condition of the IR names the parity flag.
        (Test::Unknown, None) => super::flags::compared(
            if code == ConditionCode::p {
                Cond::Ne
            } else {
                Cond::Eq
            },
            Expr::bin(
                BinOp::And,
                machine::read_flags(lifter),
                Expr::number(1 << 2),
            ),
            Expr::number(0),
        ),
        (test, None) => test,
    };
    test.branch(Cond::Eq, target)
}

/// `jrcxz` branches where the counter is zero. `loop` counts it down, leaving the
/// flags alone, and branches where it is not zero; `loope` and `loopne` only
/// where their condition holds too.
fn counted_branch(lifter: &mut Lifter, ins: &Instruction, target: u64) {
    let width = lifter
        .info
        .info(ins)
        .used_registers()
        .iter()
        .find_map(|used| gpr(used.register()).filter(|(index, _)| *index == RCX))
        .map_or(lifter.word_bits(), |(_, width)| width);
    let branch = |cond| {
        Stmt::branch_if(
            cond,
            width,
            Lifter::read_reg(RCX, width),
            Expr::number(0),
            target,
        )
    };
    if ins.is_jcx_short() {
        lifter.out.stmts.push(branch(Cond::Eq));
        return;
    }
    let count = Expr::bin(BinOp::Sub, Lifter::read_reg(RCX, width), Expr::number(1));
    lifter.assign(RCX, width, count);
    let ends = match ins.condition_code() {
        ConditionCode::e => ConditionCode::ne,
        ConditionCode::ne => ConditionCode::e,
        _ => {
            lifter.out.stmts.push(branch(Cond::Ne));
            return;
        }
    };
    let leave = conditional_branch(lifter, ends, ins.next_ip());
    lifter.out.stmts.extend(leave);
    lifter.extra.push((
        Block {
            start: ins.ip() + 1,
            stmts: vec![branch(Cond::Ne)],
        },
        super::carry::Exit::default(),
    ));
}

fn branch_target(instruction: &Instruction, relocation_target: Option<u64>) -> Option<u64> {
    match instruction.flow_control() {
        FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch => {
            Some(resolved_target(instruction, relocation_target))
        }
        FlowControl::IndirectBranch => relocation_target,
        _ => None,
    }
}

pub(super) fn decode(bytes: &[u8], addr: u64) -> (Vec<Decoded<Instruction>>, Option<String>) {
    decode_mode(bytes, addr, 64)
}

pub(super) fn decode32(bytes: &[u8], addr: u64) -> (Vec<Decoded<Instruction>>, Option<String>) {
    decode_mode(bytes, addr, 32)
}

pub(super) fn decode_mode(
    bytes: &[u8],
    addr: u64,
    bitness: u32,
) -> (Vec<Decoded<Instruction>>, Option<String>) {
    let mut decoder = Decoder::with_ip(bitness, bytes, addr, DecoderOptions::NONE);
    let mut decoded = Vec::new();
    while decoder.can_decode() {
        let instruction = decoder.decode();
        decoded.push(Decoded {
            pc: instruction.ip(),
            next: instruction.next_ip(),
            instruction,
        });
    }
    (decoded, None)
}

impl Lifter<'_> {
    /// The bits x87 arithmetic keeps where the control word asks for `bits`: a
    /// function that asks for a double's itself is left alone.
    fn x87_precision(&self, bits: x87::SignificandBits) -> Option<X87Precision> {
        match bits {
            x87::SignificandBits::All => Some(X87Precision::Extended),
            x87::SignificandBits::Double => None,
            x87::SignificandBits::Entry => self.image.x87_precision,
        }
    }
}

/// A function is entered with the direction flag clear, so one that never sets it reads
/// it nowhere. In another it is still to be cleared on entry.
fn settle_direction(blocks: &mut [Block]) {
    let writes = |stmt: &Stmt| matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == DIRECTION);
    let sets = |stmt: &Stmt| {
        writes(stmt)
            && !matches!(&stmt.kind, StmtKind::Assign { value, .. } if *value == Expr::number(0))
    };
    if blocks.iter().flat_map(|block| &block.stmts).any(sets) {
        return;
    }
    let reads = |stmt: &Stmt| {
        let mut operands = stmt.operands().into_iter();
        operands.any(|operand| vlk_ir::ir::visit::reads_register(operand, DIRECTION))
    };
    for block in blocks {
        block.stmts.retain(|stmt| !writes(stmt));
        for stmt in block.stmts.iter_mut().filter(|stmt| reads(stmt)) {
            vlk_ir::ir::visit::replace_reads(stmt, &[(DIRECTION, Expr::number(0))]);
        }
    }
}

impl Machine for Lifter<'_> {
    type Instruction = Instruction;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    fn branch_target(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        branch_target(instruction, self.image.relocations.get(&pc).copied())
    }

    fn returned(&self, instruction: &Instruction) -> Option<ReturnInstruction> {
        let bits = self.word_bits();
        released(instruction).map(|released| ReturnInstruction {
            target: Some(load_at(Lifter::read_reg(RSP, bits), bits / 8)),
            released,
        })
    }

    fn is_breakpoint(&self, instruction: &Instruction) -> bool {
        match instruction.mnemonic() {
            Mnemonic::Int3 => true,
            Mnemonic::Int => instruction.immediate8() == 3,
            _ => false,
        }
    }

    fn prepare(
        &mut self,
        decoded: &[Decoded<Instruction>],
        extra_targets: &rustc_hash::FxHashSet<u64>,
        returns: &dyn Fn(u64) -> bool,
    ) {
        self.interruptible = decoded
            .windows(2)
            .filter(|pair| {
                pair[0].instruction.mnemonic() == Mnemonic::Sti
                    && pair[1].instruction.mnemonic() == Mnemonic::Hlt
            })
            .map(|pair| pair[1].pc)
            .collect();
        self.x87 = x87::Stack::of(
            decoded,
            extra_targets,
            returns,
            &|instruction| match instruction.flow_control() {
                FlowControl::Call => {
                    let relocated = self.image.relocations.get(&instruction.ip()).copied();
                    Some(resolved_target(instruction, relocated))
                }
                _ => self.branch_target(instruction, instruction.ip()),
            },
            &|instruction| {
                // A function that takes its arguments off the stack leaves the
                // pointer past them.
                self.image.isa != Isa::I386
                    || instruction.flow_control() == FlowControl::Call
                        && matches!(
                            super::convention_of(
                                self.program,
                                resolved_target(
                                    instruction,
                                    self.image.relocations.get(&instruction.ip()).copied(),
                                ),
                            ),
                            Convention::Cdecl | Convention::Regparm
                        )
            },
        );
    }

    fn step(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let relocation_target = self.image.relocations.get(&pc).copied();
        let from = self.out.stmts.len();
        match lift_instruction(self, instruction, relocation_target)
            .filter(|_| self.out.rounds_as_known())
        {
            Some(ended) => {
                let flags =
                    self.out.flags.written || instruction.rflags_read() & CONDITION_FLAGS != 0;
                self.out.read_once(from, flags);
                ended
            }
            None => {
                let note = format!("{:?} at 0x{pc:x}", instruction.mnemonic());
                self.out.give_up(from, note);
                false
            }
        }
    }

    fn written(&mut self, instruction: &Instruction) -> Option<Vec<RegisterIndex>> {
        let mut written = written_registers(&mut self.info, instruction);
        if x87::is_multimedia(instruction) {
            written.extend(x87::multimedia_writes(self, instruction));
        }
        Some(written)
    }

    fn used(&mut self, instruction: &Instruction) -> Option<Vec<RegisterIndex>> {
        // A write of 8 or 16 bits keeps the rest of the register.
        let used = |used: &iced_x86::UsedRegister| {
            used.access() != iced_x86::OpAccess::Write || used.register().size() < 4
        };
        // What the system does with the registers when called is not known.
        let known = instruction.flow_control() == FlowControl::Next
            && !x87::is_multimedia(instruction)
            && !x87::is_x87(instruction);
        known.then(|| accessed_registers(&mut self.info, instruction, used))
    }

    fn sets_flags(&self, instruction: &Instruction) -> bool {
        instruction.rflags_modified() & CONDITION_FLAGS != 0
    }

    fn reads_flags(&self, instruction: &Instruction) -> bool {
        instruction.rflags_read() & CONDITION_FLAGS != 0 && !self.sets_flags(instruction)
    }

    fn place_arguments(&self, summaries: super::Summaries<'_>, start: u64, blocks: &mut [Block]) {
        place_stack_arguments(self.program, summaries, start, blocks);
    }

    fn finish(&self, blocks: &mut Vec<Block>) {
        settle_direction(blocks);
    }

    fn take_extra_blocks(&mut self) -> Vec<(Block, super::carry::Exit)> {
        std::mem::take(&mut self.extra)
    }
}

/// Gives the calls of i386 code that have none yet the arguments stored for them on the
/// stack.
pub(crate) fn place_stack_arguments(
    program: &vlk_program::program::Program,
    summaries: super::Summaries<'_>,
    start: u64,
    blocks: &mut [Block],
) {
    let image = program.image();
    if image.isa != Isa::I386 {
        return;
    }
    let own = super::convention_of(program, start);
    let types = vlk_loader::loader::dwarf::function_types(image, start);
    let words = types
        .as_deref()
        .and_then(|types| crate::conventions::declared::own_words(image, own, types));
    // What a pointer's type says of a call is not known here.
    let named = |target: Option<u64>| {
        let target = target?;
        let convention = super::convention_of(program, target);
        let taken = summaries(target).arguments;
        Some(taken.map_or(0, |arguments| arguments.counted(convention)))
    };
    let function = image.functions.get(&start);
    let size = function.and_then(|function| function.size).unwrap_or(0);
    let pads = image.landing_pads_of(start..start.saturating_add(size));
    program.place_stacked(own, &pads, &named, words, blocks);
}
