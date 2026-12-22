pub mod aarch64;
mod arm32;
mod convention;
pub use arm32::disassembly as arm32_disassembly;
pub use arm32::fold_literals;
pub use arm32::literal as arm32_literal;
pub use arm32::literal_address as arm32_literal_address;
pub use arm32::position_independent_instruction as arm32_position_independent_instruction;
#[cfg(test)]
mod atomic_tests;
mod build;
mod calls;
mod carry;
mod constants;
pub mod execution;
mod exits;
mod flags;
#[cfg(test)]
mod hardware;
mod lanes;
mod machine;
pub mod mips32;
pub mod pairs32;
pub mod powerpc;
pub mod riscv64;
mod scan;
pub(crate) mod soft_float;
pub mod wasm;
pub(crate) use scan::arm32_direct_transfers;
pub use scan::scan;
mod stack_results;
mod windows;
mod x86_64;
pub(crate) use x86_64::{
    drop_unread as drop_unread_x87, float_result as x87_float_result,
    long_double_result as x87_long_double_result, unknown_result as x87_unknown_result,
};

use build::lift_continuing;
use calls::tail_call;
pub(crate) use calls::{
    arguments, call, call_through, call_through_as, count_further_arguments, format_call_arguments,
    guess_stack_arguments, import_called, pointer_target, returned,
};
use carry::flag_predecessors;
#[cfg(test)]
use carry::{Carried, Exit, carry_flags, carry_zero, condition_values};
pub(crate) use exits::stack_heights;
#[cfg(test)]
use machine::recover_operand;
use machine::{Decoded, Emitter, Machine, Write};
pub(crate) use stack_results::stack_results;
use stack_results::take_stack_results;

use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::{Block, Expr, RegRef, Stmt};
use vlk_loader::loader::{Image, Summary};
use vlk_program::program::Program;

pub use convention::callee_cleanup;
pub use convention::{convention_of, language_convention};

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
    let isa = program.image.isa;
    if let Some(found) = program
        .lifts
        .find(addr, size, extra_targets, |target, summary| {
            call_summary(isa, summaries(target)) == summary
        })
    {
        return found;
    }
    let answers = std::cell::RefCell::new(Vec::new());
    let blocks = lift_with(program, addr, size, extra_targets, &|target| {
        let summary = summaries(target);
        answers
            .borrow_mut()
            .push((target, call_summary(isa, summary)));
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
    program.lifts.record(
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
        // On i386 a float comes back on the x87 stack, widened.
        float_return: if isa == Isa::I386 {
            summary.float_return
        } else {
            0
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
    let image = &program.image;
    let lifted = lift_unpaired(program, addr, size, extra_targets, summaries);
    lifted.map(|mut blocks| {
        if vlk_arch::arch::register_pairs(image.isa) {
            for block in &mut blocks {
                let mut statements = Vec::new();
                for mut stmt in std::mem::take(&mut block.stmts) {
                    let target = called(image, &stmt);
                    let pair = pairs32::call(program, target, &mut stmt);
                    soft_float::lower(image, target, &mut stmt);
                    let word_remainder = pairs32::word_remainder(image, target, &mut stmt);
                    let remainder = if (pair || word_remainder) && image.isa == Isa::Arm32 {
                        pairs32::remainder_arguments(image, target, &mut stmt)
                    } else {
                        None
                    };
                    let has_remainder = remainder.is_some();
                    if let Some(captures) = remainder {
                        statements.extend(captures);
                    }
                    statements.push(stmt);
                    if has_remainder {
                        statements.push(pairs32::remainder_value());
                    }
                    if pair {
                        statements
                            .extend(pairs32::split_result(image.isa, pairs32::high_first(image)));
                    }
                    if word_remainder {
                        statements.extend(pairs32::split_word_result());
                    } else if has_remainder {
                        statements.extend(pairs32::split_remainder(pairs32::high_first(image)));
                    }
                }
                block.stmts = statements;
            }
        }
        drop_stack_probes(&mut blocks, image);
        if image.isa == Isa::X86_64 {
            clobber_wide_registers(&mut blocks);
        }
        blocks
    })
}

/// The function a call reaches: its target, or for a call through the
/// entry of an import, the entry, which stands for what it names.
pub(crate) fn called(image: &vlk_loader::loader::Image, stmt: &Stmt) -> Option<u64> {
    match stmt {
        Stmt::Call {
            target: None,
            through: Some(Expr::Load { addr: slot, .. }),
            ..
        } => match slot.as_ref() {
            Expr::Const(slot) if image.imports.contains_key(slot) => Some(*slot),
            _ => None,
        },
        Stmt::Call { target, .. } => *target,
        _ => None,
    }
}

/// Every convention lets a call change the zmm bits above ymm, zmm16 to zmm31 and the
/// mask registers; only functions that name them get the change made explicit. A
/// clearing alone, as each VEX write does, is dropped: no caller relies on it.
fn clobber_wide_registers(blocks: &mut [Block]) {
    let wide = vlk_arch::arch::x86::ZMM_UPPER..vlk_arch::arch::x86::ST0;
    let clears = |stmt: &Stmt| matches!(stmt, Stmt::Assign { dest, value: Expr::Const(0), .. } if wide.contains(&dest.index));
    let named = vlk_ir::ir::visit::named_wide_x86_registers(
        blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| !clears(stmt)),
    );
    if named.is_empty() {
        for block in blocks {
            block.stmts.retain(|stmt| !clears(stmt));
        }
        return;
    }
    for block in blocks {
        let mut statements = Vec::with_capacity(block.stmts.len());
        for stmt in std::mem::take(&mut block.stmts) {
            let call = matches!(stmt, Stmt::Call { .. });
            statements.push(stmt);
            if call {
                statements.extend(named.iter().map(|index| Stmt::Assign {
                    dest: vlk_ir::ir::RegRef {
                        index: *index,
                        width: 64,
                    },
                    value: Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
                    at: None,
                }));
            }
        }
        block.stmts = statements;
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
    let image = &program.image;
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
    let image = &program.image;
    let summaries: Summaries<'_> = &|target| call_summary(image.isa, summaries(target));
    match image.isa {
        Isa::Arm32 => match mode {
            execution::Mode::Analysis => {
                arm32::lift(program, addr, bytes, extra_targets, summaries)
            }
            execution::Mode::Execution => {
                arm32::lift_in_mode(program, addr, bytes, extra_targets, summaries, mode)
            }
        },
        Isa::AArch64 => {
            let mut blocks = match lift_continuing(
                program,
                summaries,
                || execution::Located::new(aarch64::Lifter::new(image, addr), mode),
                addr,
                bytes,
                &aarch64::decode,
                extra_targets,
            ) {
                Ok(blocks) => blocks,
                Err(error) => return Err(error),
            };
            if mode == execution::Mode::Analysis {
                aarch64::recover_atomic_loops(image, &mut blocks);
                if image.go {
                    take_stack_results(&mut blocks, image, summaries);
                }
            }
            Ok(blocks)
        }
        Isa::I386 | Isa::X86_64 => {
            let mut blocks = match lift_continuing(
                program,
                summaries,
                || execution::Located::new(x86_64::Lifter::new(image, addr), mode),
                addr,
                bytes,
                &if image.isa == Isa::I386 {
                    x86_64::decode32
                } else {
                    x86_64::decode
                },
                extra_targets,
            ) {
                Ok(result) => result,
                Err(error) => return Err(error),
            };
            if mode == execution::Mode::Execution {
                return Ok(blocks);
            }
            let direction = blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
                matches!(stmt, Stmt::Assign { dest, value, .. } if dest.index == x86_64::DIRECTION && *value != Expr::constant(0))
            });
            if !direction {
                for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
                    vlk_ir::ir::visit::replace_reads(
                        stmt,
                        &[(x86_64::DIRECTION, Expr::constant(0))],
                    );
                }
                for block in &mut blocks {
                    block.stmts.retain(|stmt| {
                        !matches!(stmt, Stmt::Assign { dest, .. } if dest.index == x86_64::DIRECTION)
                    });
                }
            }
            if direction && let Some(entry) = blocks.first_mut() {
                entry.stmts.insert(
                    0,
                    Stmt::Assign {
                        dest: RegRef {
                            index: x86_64::DIRECTION,
                            width: 64,
                        },
                        value: Expr::constant(0),
                        at: None,
                    },
                );
            }
            if image.go {
                take_stack_results(&mut blocks, image, summaries);
            }
            Ok(blocks)
        }
        Isa::RiscV32 | Isa::RiscV64 => lift_continuing(
            program,
            summaries,
            || execution::Located::new(riscv64::Lifter::new(image), mode),
            addr,
            bytes,
            if image.isa == Isa::RiscV32 {
                &riscv64::decode32
            } else {
                &riscv64::decode
            },
            extra_targets,
        ),
        Isa::Mips32 | Isa::Mips64 => lift_continuing(
            program,
            summaries,
            || execution::Located::new(mips32::Lifter::new(image, addr), mode),
            addr,
            bytes,
            &|bytes, at| mips32::decode_ordered(bytes, at, mips32::decode::Variant::of(image)),
            extra_targets,
        ),
        Isa::PowerPc | Isa::PowerPc64 => lift_continuing(
            program,
            summaries,
            || execution::Located::new(powerpc::Lifter::new(image, addr), mode),
            addr,
            bytes,
            match (
                image.isa == Isa::PowerPc64,
                image.byte_order() == Some(object::Endianness::Big),
            ) {
                (false, _) => &powerpc::decode,
                (true, false) => &powerpc::decode64,
                (true, true) => &powerpc::decode64_big,
            },
            extra_targets,
        ),
        Isa::Wasm32 => {
            let Some(module) = image.wasm.as_deref() else {
                return Err(LiftError::UnsupportedIsa);
            };
            lift_continuing(
                program,
                summaries,
                || execution::Located::new(wasm::Lifter::new(module, addr), mode),
                addr,
                bytes,
                &|bytes, at| wasm::decode::decode(module, bytes, at),
                extra_targets,
            )
        }
        Isa::Unsupported => Err(LiftError::UnsupportedIsa),
    }
}

/// The stack probe touches each page the frame will cover and keeps the registers around
/// it, the arguments included, which a call would leave unknown.
fn drop_stack_probes(blocks: &mut [Block], image: &Image) {
    if !matches!(
        image.format,
        vlk_base::target::Format::MachO | vlk_base::target::Format::Pe
    ) {
        return;
    }
    let sp = vlk_arch::arch::stack_pointer(image.isa);
    for block in blocks {
        let mut slots: FxHashMap<u16, u64> = FxHashMap::default();
        let mut addresses: FxHashMap<u16, u64> = FxHashMap::default();
        let mut probes = Vec::new();
        for (position, stmt) in block.stmts.iter().enumerate() {
            let name = match stmt {
                Stmt::Call {
                    through: Some(Expr::Reg { index, width: 64 }),
                    ..
                } => slots
                    .get(index)
                    .filter(|slot| {
                        image
                            .import_addends
                            .get(slot)
                            .is_none_or(|addend| *addend == 0)
                    })
                    .and_then(|slot| image.imports.get(slot))
                    .map(String::as_str),
                Stmt::Call {
                    through: Some(through),
                    ..
                } => vlk_prototypes::prototypes::import_name(image, through),
                Stmt::Call {
                    target: Some(target),
                    through: None,
                    ..
                } => image
                    .functions
                    .get(target)
                    .filter(|function| {
                        function
                            .sources
                            .contains(&vlk_loader::loader::NameSource::Plt)
                    })
                    .and_then(|function| function.name.as_deref()),
                _ => None,
            };
            let probe = match image.format {
                vlk_base::target::Format::MachO => match image.isa {
                    Isa::X86_64 => name == Some("____chkstk_darwin"),
                    Isa::AArch64 => name == Some("___chkstk_darwin"),
                    Isa::Arm32
                    | Isa::I386
                    | Isa::Wasm32
                    | Isa::RiscV32
                    | Isa::RiscV64
                    | Isa::Mips32
                    | Isa::Mips64
                    | Isa::PowerPc
                    | Isa::PowerPc64
                    | Isa::Unsupported => false,
                },
                vlk_base::target::Format::Pe if image.isa == vlk_base::target::Isa::X86_64 => {
                    name == Some("__chkstk")
                }
                _ => false,
            };
            if probe {
                probes.push(position);
            }
            let mut slot = None;
            let mut address = None;
            if let Stmt::Assign { dest, value, .. } = stmt
                && dest.width == 64
            {
                match value {
                    Expr::Load { addr, width: 8, .. } => {
                        slot = known_address(addr, &addresses)
                            .filter(|slot| image.imports.contains_key(slot))
                            .map(|slot| (dest.index, slot));
                    }
                    value => {
                        address = known_address(value, &addresses).map(|value| (dest.index, value));
                    }
                }
            }
            vlk_ir::ir::visit::for_each_write(stmt, |register| {
                slots.remove(&register);
                addresses.remove(&register);
            });
            if let Some((register, slot)) = slot {
                slots.insert(register, slot);
            }
            if let Some((register, value)) = address {
                addresses.insert(register, value);
            }
        }
        let mut dropped = Vec::new();
        for position in probes {
            dropped.push(position);
            // AArch64 code saves the link register on the stack around the
            // call; the save would read as a store into the frame.
            if image.isa == Isa::AArch64
                && let Some(restore) = link_restore(&block.stmts, position, sp)
                && let Some(save) = link_save(&block.stmts, position, sp)
            {
                dropped.push(restore);
                dropped.push(save);
            }
        }
        dropped.sort_unstable();
        dropped.dedup();
        for position in dropped.into_iter().rev() {
            if image.format == vlk_base::target::Format::Pe {
                // The Windows helper may clobber these scratch registers.
                block.stmts.splice(
                    position..=position,
                    [10, 11].map(|index| Stmt::Assign {
                        dest: vlk_ir::ir::RegRef { index, width: 64 },
                        value: Expr::apply(vlk_ir::ir::Operation::Undefined, Vec::new()),
                        at: None,
                    }),
                );
            } else {
                block.stmts.remove(position);
            }
        }
    }
}

const LINK_REGISTER: u16 = 30;

fn link_restore(stmts: &[Stmt], call: usize, sp: u16) -> Option<usize> {
    let position = call.checked_add(1)?;
    match stmts.get(position)? {
        Stmt::Assign {
            dest,
            value: Expr::Load { addr, width: 8, .. },
            ..
        } if dest.index == LINK_REGISTER
            && matches!(addr.as_ref(), Expr::Reg { index, width: 64 } if *index == sp) =>
        {
            Some(position)
        }
        _ => None,
    }
}

fn link_save(stmts: &[Stmt], call: usize, sp: u16) -> Option<usize> {
    let position = stmts[..call].iter().rposition(|stmt| {
        matches!(stmt, Stmt::Store { value: Expr::Reg { index, width: 64 }, width: 8, .. }
            if *index == LINK_REGISTER)
    })?;
    let Stmt::Store { addr, .. } = &stmts[position] else {
        return None;
    };
    let from_sp = match addr {
        Expr::Reg { index, width: 64 } => *index == sp,
        Expr::Bin { lhs, rhs, .. } => {
            matches!(lhs.as_ref(), Expr::Reg { index, width: 64 } if *index == sp)
                && matches!(rhs.as_ref(), Expr::Const(_))
        }
        _ => false,
    };
    from_sp.then_some(position)
}

fn known_address(expr: &Expr, addresses: &FxHashMap<u16, u64>) -> Option<u64> {
    match expr {
        Expr::Const(value) => Some(*value),
        Expr::Reg { index, width: 64 } => addresses.get(index).copied(),
        Expr::Bin {
            op: vlk_ir::ir::BinOp::Add,
            lhs,
            rhs,
        } => match (known_address(lhs, addresses), known_address(rhs, addresses)) {
            (Some(lhs), Some(rhs)) => Some(lhs.wrapping_add(rhs)),
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod smt_tests;

/// `value`, `width` bits wide, rotated by `amount`, which wraps at the width,
/// towards the low bits or the high ones. Bits above the width are left for
/// the write to clear.
fn rotate(value: Expr, amount: Expr, width: u8, right: bool) -> Expr {
    use vlk_ir::ir::BinOp;
    let bits = u64::from(width);
    let (amount, back) = match amount {
        Expr::Const(amount) => match amount % bits {
            0 => return value,
            amount => (Expr::constant(amount), Expr::constant(bits - amount)),
        },
        amount => {
            let amount = Expr::bin(BinOp::And, amount, Expr::constant(bits - 1));
            // A rotation by zero shifts back by zero too, not by the width.
            let back = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Sub, Expr::constant(bits), amount.clone()),
                Expr::constant(bits - 1),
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
                Expr::bin(
                    BinOp::Shr,
                    value.clone(),
                    Expr::constant(8 * u64::from(byte)),
                ),
                Expr::constant(0xff),
            );
            Expr::bin(BinOp::Shl, field, Expr::constant(8 * u64::from(target)))
        })
        .reduce(|all, field| Expr::bin(BinOp::Or, all, field))
        .unwrap_or(value)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod i386_tests;
