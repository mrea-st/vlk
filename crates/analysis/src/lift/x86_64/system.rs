//! The instructions on the state of the processor, on ports and on the caches.

use iced_x86::{Code, CodeSize, Register};
use vlk_arch::arch::x86::{FS_BASE, GS_BASE, RAX, RCX, RDX, RSP};
use vlk_ir::ir::x86::{self, Bank, Place, Plain, Selector, State, System};
use vlk_ir::ir::{BinOp, Cond, Expr, MachineInstruction, Stmt};

use super::machine::run;
use super::{
    Flags, Instruction, Lifter, Mnemonic, Write, gpr, load_at, memory_address, operand,
    operand_width, stack_adjust, write_destination, write_operand,
};
use crate::lift::flags::{ALL, ZERO};

/// The register of the processor's state that `mov` names so.
fn state(register: Register) -> Option<State> {
    let number = register.number() as u8;
    if register.is_cr() {
        Some(State::Control(number))
    } else if register.is_dr() {
        Some(State::Debug(number))
    } else if register.is_segment_register() {
        Some(State::Segment(number))
    } else {
        None
    }
}

/// Whether `ins` moves a register of the processor's state.
pub(super) fn is_move(ins: &Instruction) -> bool {
    [ins.op0_register(), ins.op1_register()]
        .into_iter()
        .any(|register| state(register).is_some())
}

fn read(lifter: &mut Lifter, register: State) -> Expr {
    let system = System::State {
        register,
        write: false,
    };
    let [value] = run(lifter, MachineInstruction::X86System(system), Vec::new());
    value
}

/// The selector in a segment register.
pub(super) fn segment(lifter: &mut Lifter, register: Register) -> Option<Expr> {
    register
        .is_segment_register()
        .then(|| read(lifter, State::Segment(register.number() as u8)))
}

fn act(lifter: &mut Lifter, system: System, inputs: Vec<Expr>) {
    lifter.out.preserve(Write::Memory);
    let [] = run(lifter, MachineInstruction::X86System(system), inputs);
}

/// None where the base of a segment would change to one that no instruction reads.
fn write(lifter: &mut Lifter, register: State, value: Expr) -> Option<()> {
    let base = match register {
        State::Segment(4) => Some(FS_BASE),
        State::Segment(5) => Some(GS_BASE),
        _ => None,
    };
    let system = System::State {
        register,
        write: true,
    };
    let Some(base) = base else {
        act(lifter, system, vec![value]);
        return Some(());
    };
    if lifter.word_bits() == 32 {
        return None;
    }
    lifter.out.preserve(Write::Memory);
    let [new] = run(lifter, MachineInstruction::X86System(system), vec![value]);
    lifter.assign(base, 64, new);
    Some(())
}

pub(super) fn write_segment(lifter: &mut Lifter, register: Register, selector: Expr) -> Option<()> {
    write(lifter, State::Segment(register.number() as u8), selector)
}

pub(super) fn pop_segment(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    let bits = lifter.word_bits();
    let selector = load_at(Lifter::read_reg(RSP, bits), 2);
    write_segment(lifter, ins.op0_register(), selector)?;
    stack_adjust(lifter, ins.stack_pointer_increment().into());
    Some(())
}

pub(super) fn lift(lifter: &mut Lifter, ins: &Instruction) -> Option<()> {
    use Mnemonic::*;
    let mnemonic = ins.mnemonic();
    if let Some(plain) = plain(mnemonic) {
        act(lifter, System::Plain(plain), Vec::new());
        return Some(());
    }
    match mnemonic {
        Ldmxcsr | Vldmxcsr => write(lifter, State::FloatControl, operand(ins, 0)?),
        Stmxcsr | Vstmxcsr => {
            let value = read(lifter, State::FloatControl);
            write_destination(lifter, ins, value)
        }
        Mov => match (state(ins.op0_register()), state(ins.op1_register())) {
            (Some(register), _) => write(lifter, register, operand(ins, 1)?),
            (_, Some(register)) => {
                let value = read(lifter, register);
                write_destination(lifter, ins, value)
            }
            _ => None,
        },
        Sldt | Str | Smsw | Rdpid => {
            let register = match mnemonic {
                Sldt => State::LocalTable,
                Str => State::Task,
                Smsw => State::MachineStatus,
                _ => State::ProcessorId,
            };
            let value = read(lifter, register);
            write_destination(lifter, ins, value)
        }
        Lldt => write(lifter, State::LocalTable, operand(ins, 0)?),
        Ltr => write(lifter, State::Task, operand(ins, 0)?),
        Lmsw => write(lifter, State::MachineStatus, operand(ins, 0)?),
        Rdpkru => {
            let value = read(lifter, State::ProtectionKeys);
            lifter.assign(RAX, 32, value);
            lifter.assign(RDX, 32, Expr::number(0));
            Some(())
        }
        Wrpkru => write(lifter, State::ProtectionKeys, Lifter::read_reg(RAX, 32)),
        Rdfsbase => write_destination(lifter, ins, Expr::reg(FS_BASE, 64)),
        Rdgsbase => write_destination(lifter, ins, Expr::reg(GS_BASE, 64)),
        Wrfsbase | Wrgsbase => {
            let gs = mnemonic == Wrgsbase;
            let value = operand(ins, 0)?;
            write(lifter, State::SegmentBase { gs }, value.clone())?;
            lifter.assign(if gs { GS_BASE } else { FS_BASE }, 64, value);
            Some(())
        }
        Swapgs => {
            lifter.out.preserve(Write::Memory);
            let swap = MachineInstruction::X86System(System::SwapBase);
            let [base] = run(lifter, swap, Vec::new());
            lifter.assign(GS_BASE, 64, base);
            Some(())
        }
        Rdmsr | Rdpmc => {
            let bank = if mnemonic == Rdmsr {
                Bank::ModelSpecific
            } else {
                Bank::Counter
            };
            let system = System::Numbered { bank, write: false };
            let number = vec![Lifter::read_reg(RCX, 32)];
            let [low, high] = run(lifter, MachineInstruction::X86System(system), number);
            lifter.assign(RAX, 32, low);
            lifter.assign(RDX, 32, high);
            Some(())
        }
        Wrmsr | Xsetbv => {
            let bank = if mnemonic == Wrmsr {
                Bank::ModelSpecific
            } else {
                Bank::Extended
            };
            let inputs = [RCX, RAX, RDX].map(|register| Lifter::read_reg(register, 32));
            act(
                lifter,
                System::Numbered { bank, write: true },
                inputs.to_vec(),
            );
            Some(())
        }
        Sgdt | Sidt | Lgdt | Lidt => {
            let system = System::Table {
                interrupt: matches!(mnemonic, Sidt | Lidt),
                store: matches!(mnemonic, Sgdt | Sidt),
                base: if ins.code_size() == CodeSize::Code64 {
                    8
                } else {
                    4
                },
            };
            act(lifter, system, vec![memory_address(ins)?]);
            Some(())
        }
        Clflush | Clflushopt | Clwb | Invlpg => {
            let place = match mnemonic {
                Clflush => Place::FlushLine,
                Clflushopt => Place::FlushLineUnordered,
                Clwb => Place::WriteBackLine,
                _ => Place::InvalidatePage,
            };
            act(lifter, System::Place(place), vec![memory_address(ins)?]);
            Some(())
        }
        Monitor => {
            let bits = match ins.code() {
                Code::Monitorq => 64,
                Code::Monitord => 32,
                _ => return None,
            };
            let inputs = vec![
                Lifter::read_reg(RAX, bits),
                Lifter::read_reg(RCX, 32),
                Lifter::read_reg(RDX, 32),
            ];
            act(lifter, System::Monitor { wait: false }, inputs);
            Some(())
        }
        Mwait => {
            let inputs = [RAX, RCX].map(|register| Lifter::read_reg(register, 32));
            act(lifter, System::Monitor { wait: true }, inputs.to_vec());
            Some(())
        }
        In => {
            let width = operand_width(ins, 0)? / 8;
            let system = System::Port {
                width,
                write: false,
            };
            lifter.out.preserve(Write::Memory);
            let port = vec![operand(ins, 1)?];
            let [value] = run(lifter, MachineInstruction::X86System(system), port);
            write_destination(lifter, ins, value)
        }
        Out => {
            let width = operand_width(ins, 1)? / 8;
            let inputs = vec![operand(ins, 0)?, operand(ins, 1)?];
            act(lifter, System::Port { width, write: true }, inputs);
            Some(())
        }
        // The carry says whether there was a number; the other flags are clear.
        Rdrand | Rdseed => {
            let system = System::Random {
                seed: mnemonic == Rdseed,
                bits: operand_width(ins, 0)?,
            };
            let [value, given] = run(lifter, MachineInstruction::X86System(system), Vec::new());
            lifter.set_flags(Flags::stored(given, Some(Expr::number(0))));
            write_destination(lifter, ins, value)
        }
        Lar | Lsl => {
            let selector = if mnemonic == Lar {
                Selector::Rights
            } else {
                Selector::Limit
            };
            let system = MachineInstruction::X86System(System::Selector(selector));
            let named = Expr::bin(BinOp::And, operand(ins, 1)?, Expr::number(0xffff));
            let [value, found] = run(lifter, system, vec![named]);
            zero_flag(lifter, found.clone());
            let (index, width) = gpr(ins.op0_register())?;
            // Without one the whole register stays as it was.
            let old = Expr::reg(index, 64);
            let new = match width {
                16 => Expr::bin(
                    BinOp::Or,
                    Expr::bin(BinOp::And, old.clone(), Expr::number(!0xffff)),
                    Expr::bin(BinOp::And, value, Expr::number(0xffff)),
                ),
                _ => value,
            };
            let kept = Expr::select(Cond::Ne, 64, found, Expr::number(0), new, old);
            lifter.assign(index, 64, kept);
            Some(())
        }
        Verr | Verw => {
            let selector = if mnemonic == Verr {
                Selector::Readable
            } else {
                Selector::Writable
            };
            let system = MachineInstruction::X86System(System::Selector(selector));
            let [allowed] = run(lifter, system, vec![operand(ins, 0)?]);
            zero_flag(lifter, allowed);
            Some(())
        }
        Rdsspd | Rdsspq => {
            let (index, bits) = gpr(ins.op0_register())?;
            let system = System::ShadowStack { drop: false, bits };
            let old = vec![Expr::reg(index, 64)];
            let [value] = run(lifter, MachineInstruction::X86System(system), old);
            lifter.assign(index, 64, value);
            Some(())
        }
        Incsspd | Incsspq => {
            let bits = operand_width(ins, 0)?;
            let system = System::ShadowStack { drop: true, bits };
            act(lifter, system, vec![operand(ins, 0)?]);
            Some(())
        }
        // The call is certain; which registers it uses is for the called software to say.
        Int | Vmcall | Vmmcall => {
            let call = match mnemonic {
                Int => x86::Call::Interrupt(ins.immediate8()),
                Vmcall => x86::Call::Hypervisor,
                _ => x86::Call::HypervisorOfAmd,
            };
            let instruction = MachineInstruction::X86System(System::Call(call));
            lifter
                .out
                .push_writing(Stmt::machine(instruction, Vec::new(), Vec::new()));
            let text = format!(
                "registers that {} takes and gives back at {:#x}",
                call.text(),
                ins.ip()
            );
            lifter
                .out
                .stmts
                .push(Stmt::privileged(text, lifter.image.isa));
            Some(())
        }
        // A store past the caches is a store.
        Movnti => write_operand(lifter, ins, 0, operand(ins, 1)?),
        _ => None,
    }
}

/// Sets the zero flag alone to `bit`.
fn zero_flag(lifter: &mut Lifter, bit: Expr) {
    lifter.set_flags(Flags::zero(bit).keeping(ALL & !ZERO, lifter.earlier()));
}

fn plain(mnemonic: Mnemonic) -> Option<Plain> {
    Some(match mnemonic {
        Mnemonic::Cli => Plain::DisableInterrupts,
        Mnemonic::Sti => Plain::EnableInterrupts,
        Mnemonic::Hlt => Plain::Wait,
        Mnemonic::Clts => Plain::ClearTaskSwitched,
        Mnemonic::Wbinvd => Plain::WriteBackCaches,
        Mnemonic::Wbnoinvd => Plain::CleanCaches,
        Mnemonic::Invd => Plain::DropCaches,
        Mnemonic::Stac => Plain::AllowUserAccess,
        Mnemonic::Clac => Plain::RefuseUserAccess,
        Mnemonic::Serialize => Plain::Serialize,
        _ => return None,
    })
}
