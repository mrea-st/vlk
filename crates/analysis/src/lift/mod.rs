pub mod aarch64;
mod arm32;
mod convention;
pub use arm32::disassembly as arm32_disassembly;
pub use arm32::instruction as arm32_instruction;
pub use arm32::literal_address as arm32_literal_address;
#[cfg(test)]
mod atomic_tests;
mod build;
mod calls;
mod carry;
mod composites;
mod constants;
mod exclusive_loops;
pub mod execution;
mod exits;
mod flags;
mod float_bits;
mod formats;
mod global_pointer;
#[cfg(test)]
mod hardware;
mod lanes;
mod machine;
pub mod mips32;
pub(crate) mod origins;
pub mod pairs32;
pub mod powerpc;
mod registers;
pub mod riscv64;
mod rounding;
mod scan;
pub(crate) mod soft_float;
#[cfg(test)]
mod testing;
pub mod wasm;
pub(crate) use global_pointer::drop_global_pointer_saves;
pub use scan::scan;
pub(crate) use scan::{arm32_direct_transfers, direct_transfers};
mod stack_probes;
mod stack_results;
mod transfers;
pub(crate) use transfers::transfers;
mod windows;
mod x86_64;
pub(crate) use x86_64::{
    float_result as x87_float_result, leaves_extended,
    long_double_result as x87_long_double_result, offset_table, place_stack_arguments,
};

use build::{Request, lift_continuing};
use calls::tail_call;
pub(crate) use calls::{
    arguments, call, call_through, call_through_as, count_further_arguments, counts_floats_in,
    format_call_arguments, format_string, import_called, places_taken, pointer_target,
    result_address, returned, stack_argument, take_result_address, unread_arguments,
    variadic_arguments,
};
#[cfg(test)]
use carry::{Carried, Exit, condition_values};
pub(crate) use exits::stack_heights;
#[cfg(test)]
use machine::recover_operand;
use machine::{Decoded, Emitter, Machine, Write, arm_hint, known, undecodable};
use stack_probes::drop_stack_probes;
use stack_results::take_stack_results;
pub(crate) use stack_results::{stack_result_places, stored_stack_results};

use rustc_hash::FxHashSet;
use std::ops::{Bound, RangeBounds};
use std::sync::Arc;

use crate::analysis::x87_result::EXTENDED_BYTES;
use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Call, Expr, Stmt, StmtKind, visit};
use vlk_loader::loader::Image;
use vlk_program::program::{Program, Returned, Summary};

pub use convention::callee_cleanup;
pub use convention::{convention_of, language_convention, pointer_convention};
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
    vlk_loader::loader::load(path, arch, None, None, &scan, |_| false)
}

pub type Summaries<'a> = &'a dyn Fn(u64) -> Summary;

/// `extra_targets` adds block starts the branches alone do not show, such as jump-table
/// cases.
pub fn lift(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
) -> Result<Vec<Block>, LiftError> {
    let summaries = |target| crate::analysis::summary(program, target);
    if extra_targets.is_empty() {
        return lift_shared(program, addr, size, &summaries).map(Arc::unwrap_or_clone);
    }
    lift_with(program, addr, size, extra_targets, &summaries)
}

/// `lift_with` and no extra block starts, sharing the lift with every other
/// caller that gets the same summaries.
pub fn lift_shared(
    program: &Program,
    addr: u64,
    size: u64,
    summaries: Summaries<'_>,
) -> Result<Arc<Vec<Block>>, LiftError> {
    lift_shared_with_targets(program, addr, size, &FxHashSet::default(), summaries)
}

#[expect(
    clippy::rc_buffer,
    reason = "Shared blocks retain Vec ownership so an unshared lift can be taken without cloning its blocks."
)]
pub(crate) fn lift_shared_with_targets(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Arc<Vec<Block>>, LiftError> {
    let isa = program.image().isa;
    if let Some(found) = program
        .facts()
        .lifts
        .find(addr, size, extra_targets, |target, summary| {
            call_summary(isa, summaries(target)) == *summary
        })
    {
        return found;
    }
    let answers = std::cell::RefCell::new(Vec::new());
    let blocks = lift_with(program, addr, size, extra_targets, &|target| {
        let summary = summaries(target);
        answers
            .borrow_mut()
            .push((target, call_summary(isa, summary.clone())));
        summary
    })
    .map(|mut blocks| {
        for block in &mut blocks {
            block.stmts.shrink_to_fit();
        }
        blocks.shrink_to_fit();
        Arc::new(blocks)
    });
    let mut answers = answers.into_inner();
    answers.sort_unstable_by_key(|(target, _)| *target);
    answers.dedup_by_key(|(target, _)| *target);
    let unknown = call_summary(isa, Summary::default());
    let without_summaries = answers.iter().all(|(_, answer)| *answer == unknown);
    program.facts().lifts.record(
        addr,
        size,
        extra_targets,
        answers,
        without_summaries,
        blocks,
    )
}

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

pub fn lift_with(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    let image = program.image();
    let lifted = lift_unpaired(program, addr, size, extra_targets, summaries);
    lifted.map(|mut blocks| {
        if vlk_arch::arch::register_pairs(image.isa) {
            for block in &mut blocks {
                block.stmts = std::mem::take(&mut block.stmts)
                    .into_iter()
                    .flat_map(|stmt| {
                        let target = called(image, &stmt);
                        pairs32::split_call(program, addr, target, stmt)
                    })
                    .collect();
            }
        } else {
            for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                composites::call(program, stmt, summaries);
            }
        }
        drop_stack_probes(&mut blocks, image);
        if image.isa == Isa::X86_64 {
            x86_64::clobber_wide_registers(&mut blocks);
        }
        blocks
    })
}

/// The function a call reaches: its target, or for a call through the
/// entry of an import, the entry, which stands for what it names.
pub(crate) fn called(image: &vlk_loader::loader::Image, stmt: &Stmt) -> Option<u64> {
    match &stmt.kind {
        StmtKind::Call(Call {
            target: None,
            through: Some(through),
            ..
        }) => vlk_prototypes::prototypes::pointer_slot(image.isa, through)
            .filter(|slot| image.imports.contains_key(slot)),
        StmtKind::Call(Call { target, .. }) => *target,
        _ => None,
    }
}

pub fn lift_for_execution(
    program: &Program,
    addr: u64,
    size: u64,
    targets: &FxHashSet<u64>,
) -> Result<Vec<Block>, LiftError> {
    lift_in_mode(
        program,
        addr,
        size,
        targets,
        &|_| Summary::default(),
        execution::Mode::Execution,
    )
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
) -> Result<Vec<Block>, LiftError> {
    lift_bytes(
        program,
        addr,
        bytes,
        &FxHashSet::default(),
        &|_| Summary::default(),
        execution::Mode::Execution,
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
    register: u16,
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
    register: u16,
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
