pub mod aarch64;
mod argument_stubs;
mod arm32;
mod convention;
pub use arm32::{
    disassembly as arm32_disassembly, instruction as arm32_instruction,
    literal_address as arm32_literal_address,
};
#[cfg(test)]
mod atomic_tests;
mod build;
mod calls;
mod carry;
mod choices;
pub mod constant_data;
mod constants;
mod exclusive_loops;
pub mod execution;
mod exits;
mod flags;
mod float_bits;
mod formats;
#[cfg(test)]
mod hardware;
mod hashes;
pub(crate) mod indirect_jumps;
pub mod known_registers;
mod lanes;
mod machine;
pub(crate) mod messages;
pub mod mips32;
pub(crate) mod origins;
pub mod powerpc;
mod program;
pub(crate) use program::WholeProgram;
mod registers;
pub mod riscv64;
mod rounding;
mod scan;
#[cfg(test)]
mod testing;
pub mod wasm;
pub use scan::scan;
pub(crate) use scan::{arm32_direct_transfers, arm32_handlers, direct_transfers};
mod stack_probes;
mod stack_results;
pub(crate) mod system_calls;
pub mod transfers;
pub(crate) use transfers::transfers;
mod windows;
mod x86_64;
pub(crate) use x86_64::{
    clobber_wide_registers, float_result as x87_float_result, leaves_extended,
    long_double_result as x87_long_double_result, offset_table, place_stack_arguments,
};

use build::{Request, lift_continuing};
use calls::tail_call;
pub(crate) use calls::{
    arguments, call, call_through, call_through_as, count_further_arguments, counts_floats_in,
    first_part, format_call_arguments, format_string, import_called, low_byte, passed_constants,
    passed_value, places_taken, pointer_target, result_address, returned, stack_argument,
    stack_moved, take_result_address, unread_arguments, variadic_arguments,
};
#[cfg(test)]
use carry::{Carried, Exit, condition_values};
pub(crate) use exits::stack_heights;
#[cfg(test)]
use machine::recover_operand;
use machine::{Decoded, Emitter, Machine, Write, arm_hint, known, undecodable};
pub(crate) use stack_probes::drop_stack_probes;
use stack_results::take_stack_results;
pub(crate) use stack_results::{stack_result_places, stored_stack_results};
use vlk_arch::arch::RegisterIndex;

use rustc_hash::FxHashSet;
use std::ops::{Bound, RangeBounds};
use std::sync::Arc;

use vlk_arch::arch::x86::EXTENDED_BYTES;
use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind, visit};
use vlk_loader::loader::Image;
use vlk_program::program::{Code, Program, Returned, Summary};

pub use convention::{
    callee_cleanup, convention_of, language_convention, named_convention, pointer_convention,
};
pub(crate) use convention::{only_stored, write_barrier_arguments, write_barrier_buffer};

/// A signed operand in the text of an instruction.
fn hex(value: i64) -> String {
    if value < 0 {
        format!("-0x{:x}", value.unsigned_abs())
    } else {
        format!("0x{value:x}")
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ReferenceKind {
    Branch,
    Memory,
    LiteralPool,
    IndirectControlFlow,
    Address,
}

#[derive(Clone, Copy, Debug)]
pub struct Reference {
    pub address: u64,
    pub kind: ReferenceKind,
}

#[derive(Debug)]
pub struct RawInstruction {
    pub addr: u64,
    pub end: u64,
    pub text: String,
    pub reference: Option<Reference>,
}

pub fn load(path: &std::path::Path) -> vlk_base::error::Result<Image> {
    load_with_arch(path, None)
}

pub fn load_with_arch(
    path: &std::path::Path,
    arch: Option<vlk_loader::loader::Architecture>,
) -> vlk_base::error::Result<Image> {
    vlk_loader::loader::load(&path.into(), arch, None, None, &scan, |_| false)
}

pub type Summaries<'a> = &'a dyn Fn(u64) -> Summary;

/// What a call needs of its callee's summary. Lifting reads nothing else,
/// so lifts that differ only in the rest are the same lift.
pub(crate) fn call_summary(isa: Isa, summary: Summary) -> Summary {
    Summary {
        narrow_return: false,
        returned: Returned::default(),
        writes_only_frame: false,
        // Of what comes back on the x87 stack: every float on i386, a `long double` on
        // x86-64.
        float_return: match (isa, summary.float_return) {
            (Isa::I386, bytes) | (Isa::X86_64, bytes @ EXTENDED_BYTES) => bytes,
            _ => 0,
        },
        ..summary
    }
}

/// The function a call reaches: its target, or for a call through the
/// entry of an import, the entry, which stands for what it names. None for
/// a message, which goes to whatever method its receiver has.
pub(crate) fn called(image: &vlk_loader::loader::Image, stmt: &Stmt) -> Option<u64> {
    match &stmt.kind {
        StmtKind::Call(call) if call.message.is_some() => None,
        StmtKind::Call(call)
            if let Call {
                target: None,
                through: Some(through),
                ..
            } = &**call =>
        {
            vlk_prototypes::prototypes::pointer_slot(image.isa, through)
                .filter(|slot| image.imports.contains_key(slot))
        }
        StmtKind::Call(call) => call.target,
        _ => None,
    }
}

pub fn lift_for_execution(
    program: &Program,
    addr: u64,
    size: u64,
    targets: &FxHashSet<u64>,
) -> Result<Vec<Block>, LiftError> {
    lift_to_run(program, addr, size, targets, false)
}

fn lift_to_run(
    program: &Program,
    addr: u64,
    size: u64,
    targets: &FxHashSet<u64>,
    returns_flags: bool,
) -> Result<Vec<Block>, LiftError> {
    lift_in_mode(
        program,
        addr,
        size,
        targets,
        &|_| Summary::default(),
        execution::Mode::Execution { returns_flags },
    )
}

/// The function at `addr` as the engines run it, which leaves the flags as [`FLAGS`] says
/// where `returns_flags`. Where code after it is one of the block starts `targets`, it ends in
/// an empty block there.
pub fn code_for_execution(
    program: &Program,
    addr: u64,
    size: u64,
    targets: &FxHashSet<u64>,
    returns_flags: bool,
) -> Result<Arc<Code>, LiftError> {
    let executed = &program.facts().lifts.executed[usize::from(returns_flags)];
    executed.get(addr, size, targets, || {
        let mut blocks = lift_to_run(program, addr, size, targets, returns_flags)?;
        let end = addr.wrapping_add(size);
        if targets.contains(&end) {
            blocks.push(Block {
                start: end,
                stmts: Vec::new(),
            });
        }
        Ok(blocks)
    })
}

pub(crate) fn lift_unpaired(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    lift_in_mode(
        program,
        addr,
        size,
        extra_targets,
        summaries,
        execution::Mode::Analysis,
    )
}

fn lift_in_mode(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
    mode: execution::Mode,
) -> Result<Vec<Block>, LiftError> {
    let image = program.image();
    let addr = image.code_address(addr);
    let Some(bytes) = image.read_vaddr(addr, size) else {
        return Err(LiftError::Unreadable);
    };
    lift_bytes(program, addr, bytes, extra_targets, summaries, mode)
}

/// The blocks of code a running program holds at `addr` in memory it
/// wrote, which the file does not have.
pub fn lift_written_for_execution(
    program: &Program,
    addr: u64,
    bytes: &[u8],
    returns_flags: bool,
) -> Result<Vec<Block>, LiftError> {
    lift_bytes(
        program,
        addr,
        bytes,
        &FxHashSet::default(),
        &|_| Summary::default(),
        execution::Mode::Execution { returns_flags },
    )
}

fn lift_bytes(
    program: &Program,
    addr: u64,
    bytes: &[u8],
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
    mode: execution::Mode,
) -> Result<Vec<Block>, LiftError> {
    let image = program.image();
    let summaries: Summaries<'_> = &|target| call_summary(image.isa, summaries(target));
    let request = Request {
        program,
        summaries,
        extra_targets,
        mode,
    };
    let lift = Lift {
        request,
        addr,
        bytes,
    };
    let mut blocks =
        with_lifter(program, addr, bytes, &lift).ok_or(LiftError::UnsupportedIsa)??;
    if image.go
        && mode == execution::Mode::Analysis
        && matches!(image.isa, Isa::AArch64 | Isa::I386 | Isa::X86_64)
    {
        take_stack_results(&mut blocks, program, summaries, addr);
    }
    if mode == execution::Mode::Analysis {
        stack_probes::join_probe_loops(&mut blocks, image.isa);
    }
    Ok(blocks)
}

/// What is done with the lifter and the decoder of an instruction set.
trait WithLifter {
    type Found;
    fn run<M: Machine>(
        &self,
        machine: impl Fn() -> M,
        decode: build::Decoder<'_, M::Instruction>,
    ) -> Self::Found;
}

/// Runs `task` for the code `bytes` at `addr`; none where it cannot be lifted.
fn with_lifter<T: WithLifter>(
    program: &Program,
    addr: u64,
    bytes: &[u8],
    task: &T,
) -> Option<T::Found> {
    let image = program.image();
    Some(match image.isa {
        Isa::Arm32 if !arm32::lifts(image, addr, bytes) => return None,
        Isa::Arm32 => task.run(|| arm32::Lifter::new(program), &|bytes, at| {
            arm32::decode_known(image, bytes, at)
        }),
        Isa::AArch64 => task.run(|| aarch64::Lifter::new(program, addr), &aarch64::decode),
        Isa::I386 | Isa::X86_64 => task.run(
            || x86_64::Lifter::new(program, addr),
            if image.isa == Isa::I386 {
                &x86_64::decode32
            } else {
                &x86_64::decode
            },
        ),
        Isa::RiscV32 | Isa::RiscV64 => task.run(|| riscv64::Lifter::new(program), &|bytes, at| {
            riscv64::decode_known(bytes, at, riscv64::decode::Xlen::of(image.isa))
        }),
        Isa::Mips32 | Isa::Mips64 => task
            .run(|| mips32::Lifter::new(program, addr), &|bytes, at| {
                mips32::decode_ordered(bytes, at, mips32::decode::Variant::of(image))
            }),
        Isa::PowerPc | Isa::PowerPc64 => task
            .run(|| powerpc::Lifter::new(program, addr), &|bytes, at| {
                powerpc::decode_words(bytes, at, powerpc::Variant::of(image))
            }),
        Isa::Wasm32 => {
            let module = image.wasm.as_deref()?;
            task.run(|| wasm::Lifter::new(program, module, addr), &|bytes, at| {
                wasm::decode::decode(module, bytes, at)
            })
        }
        Isa::Unsupported => return None,
    })
}

struct Lift<'a> {
    request: Request<'a>,
    addr: u64,
    bytes: &'a [u8],
}

impl WithLifter for Lift<'_> {
    type Found = Result<Vec<Block>, LiftError>;

    fn run<M: Machine>(
        &self,
        machine: impl Fn() -> M,
        decode: build::Decoder<'_, M::Instruction>,
    ) -> Self::Found {
        lift_continuing(self.request, machine, self.addr, self.bytes, decode)
    }
}

/// Whether instructions read a register, as they are encoded: the lifted code no longer shows
/// it where what the register held was known, or where nothing uses what they compute.
struct Reads<'a> {
    register: RegisterIndex,
    start: u64,
    /// Where the instructions that count are.
    addresses: (Bound<u64>, Bound<u64>),
    except: &'a [u64],
    bytes: &'a [u8],
}

impl WithLifter for Reads<'_> {
    type Found = bool;

    fn run<M: Machine>(
        &self,
        machine: impl Fn() -> M,
        decode: build::Decoder<'_, M::Instruction>,
    ) -> bool {
        let mut machine = machine();
        let (mut decoded, _) = decode(self.bytes, self.start);
        decoded.retain(|decoded| {
            let origin = machine.origin(&decoded.instruction, decoded.pc);
            self.addresses.contains(&origin) && !self.except.contains(&origin)
        });
        machine.prepare(&decoded, &FxHashSet::default(), &|_| true);
        decoded.iter().any(|decoded| {
            machine.step(&decoded.instruction, decoded.pc);
            let blocks = machine.take_extra_blocks();
            let out = machine.out();
            let stmts = std::mem::take(&mut out.stmts);
            let compared = out
                .flags
                .pending
                .iter_mut()
                .flat_map(flags::Flags::operands_mut)
                .any(|(value, _)| visit::reads_register(value, self.register));
            compared
                || blocks
                    .iter()
                    .flat_map(|(block, _)| &block.stmts)
                    .chain(&stmts)
                    .filter(|stmt| !matches!(stmt.kind, StmtKind::Ret { .. }))
                    .any(|stmt| visit::statement_reads_register(stmt, self.register))
        })
    }
}

/// Whether an instruction at one of the addresses from `start` to `end`, or one in its delay
/// slot, reads `register`. That at `start` counts with `first`, and none does that is in
/// `except` or that returns.
pub(crate) fn instructions_read(
    program: &Program,
    (start, end): (u64, u64),
    first: bool,
    except: &[u64],
    register: RegisterIndex,
) -> bool {
    let size = end.saturating_sub(start);
    // No instruction is longer than 15 bytes.
    let bytes = (1..=15)
        .rev()
        .find_map(|last| program.image().read_vaddr(start, size.saturating_add(last)));
    bytes.is_none_or(|bytes| {
        let reads = Reads {
            register,
            start,
            addresses: (
                if first {
                    Bound::Included(start)
                } else {
                    Bound::Excluded(start)
                },
                Bound::Included(end),
            ),
            except,
            bytes,
        };
        with_lifter(program, start, bytes, &reads).unwrap_or(true)
    })
}

/// The instruction word `bytes` hold, in the given byte order.
pub fn word(bytes: [u8; 4], big: bool) -> u32 {
    if big {
        u32::from_be_bytes(bytes)
    } else {
        u32::from_le_bytes(bytes)
    }
}

#[cfg(test)]
mod smt_tests;

/// `op` as an instruction of `width` bits computes it. Bits above the width are left for
/// the write to clear.
fn operation(op: vlk_ir::ir::BinOp, width: u8, lhs: Expr, rhs: Expr) -> Expr {
    let width = if op.reads_sign() { width } else { 64 };
    Expr::op(op, width, lhs, rhs)
}

/// `value`, `width` bits wide, rotated by `amount`, which wraps at the width,
/// towards the low bits or the high ones. Bits above the width are left for
/// the write to clear.
fn rotate(value: Expr, amount: Expr, width: u8, right: bool) -> Expr {
    use vlk_ir::ir::BinOp;
    let bits = u64::from(width);
    let (amount, back) = match amount {
        Expr::Const(amount, _) => match amount % bits {
            0 => return value,
            amount => (Expr::number(amount), Expr::number(bits - amount)),
        },
        amount => {
            let amount = Expr::bin(BinOp::And, amount, Expr::number(bits - 1));
            // A rotation by zero shifts back by zero too, not by the width.
            let back = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Sub, Expr::number(bits), amount.clone()),
                Expr::number(bits - 1),
            );
            (amount, back)
        }
    };
    let (towards, from) = if right {
        (BinOp::Shr, BinOp::Shl)
    } else {
        (BinOp::Shl, BinOp::Shr)
    };
    Expr::bin(
        BinOp::Or,
        Expr::bin(towards, value.clone(), amount),
        Expr::bin(from, value, back),
    )
}

fn reverse_bytes(value: Expr, width: u8, chunk: u8) -> Expr {
    use vlk_ir::ir::BinOp;
    let bytes = width / 8;
    (0..bytes)
        .map(|byte| {
            let start = byte - byte % chunk;
            let target = start + (chunk - 1 - byte % chunk);
            let field = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Shr, value.clone(), Expr::number(8 * u64::from(byte))),
                Expr::number(0xff),
            );
            Expr::bin(BinOp::Shl, field, Expr::number(8 * u64::from(target)))
        })
        .reduce(|all, field| Expr::bin(BinOp::Or, all, field))
        .unwrap_or(value)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod i386_tests;
