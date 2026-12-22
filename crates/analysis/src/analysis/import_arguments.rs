//! How many arguments an import that nothing declares takes at least, and the float it
//! returns, as the calls of it in the program show. A write of an argument register that only one
//! call can read is there for that call; a register that merely still holds
//! a value says nothing.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Block, Expr, FunctionIr, Stmt};
use vlk_loader::loader::{NameSource, Summary};
use vlk_program::program::Program;
use vlk_types::types::{CallKind, Convention, Precision};

/// Where the value of a register comes from.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    /// The caller of the function, or the result of a call.
    Given,
    /// A call or unknown code left it changed.
    Lost,
    Write(usize, usize),
}

type Sources = Vec<BTreeSet<Source>>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reader {
    Call(usize, usize),
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Register {
    /// Written for this call alone.
    Set,
    /// Written for this call and stored to the frame as well: an argument
    /// kept for later, or a variable whose value the register still holds.
    Kept,
    Held,
    /// Left changed by another call on some path.
    Lost,
}

/// What one call shows: its integer and its floating-point argument
/// registers, in order.
#[derive(Debug, PartialEq, Eq)]
struct Site {
    target: u64,
    integers: Vec<Register>,
    floats: Vec<Register>,
}

/// How many arguments of one kind every call of an import passes: the
/// fewest any call shows, as those of a variadic function differ. Calls
/// that may pass more, in a register they also keep, count only where all of
/// them do. None where no call shows one, or where another call left one of
/// them changed.
fn count<'a>(sites: impl Iterator<Item = &'a [Register]> + Clone) -> Option<usize> {
    let least = |may_pass_more: bool| {
        sites
            .clone()
            .filter_map(|registers| {
                let set = registers
                    .iter()
                    .rposition(|register| *register == Register::Set)?
                    + 1;
                (registers[set..].contains(&Register::Kept) == may_pass_more).then_some(set)
            })
            .min()
    };
    let least = least(false).or_else(|| least(true))?;
    let mut sites = sites;
    sites
        .all(|registers| !registers[..least].contains(&Register::Lost))
        .then_some(least)
}

/// The positions of the floating-point arguments, from the lowest bit, among the fewest
/// any call shows. None where one call sets the integer and one the floating-point
/// register of a position.
fn positions(sites: &[Site], convention: Convention) -> Option<u16> {
    let set = |registers: &[Register]| {
        registers
            .iter()
            .enumerate()
            .filter(|(_, register)| **register == Register::Set)
            .fold(0u16, |found, (position, _)| found | 1 << position)
    };
    let shown: Vec<(u16, u16)> = sites
        .iter()
        .map(|site| {
            let integers = set(&site.integers);
            let floats = set(&site.floats);
            if convention != Convention::Elfv2 {
                return (integers, floats);
            }
            // The floating-point registers are taken in order, whatever their positions.
            let mut left = u16::BITS - floats.leading_zeros();
            let floats = (0..u16::BITS)
                .filter(|position| {
                    let taken = left != 0 && integers >> position & 1 == 0;
                    left -= u32::from(taken);
                    taken
                })
                .fold(0, |found, position| found | 1 << position);
            (integers, floats)
        })
        .filter(|(integers, floats)| integers | floats != 0)
        .collect();
    let least = shown
        .iter()
        .map(|(integers, floats)| (integers | floats).leading_zeros())
        .max()?;
    let (integers, floats) = shown.iter().fold((0, 0), |(a, b), (integers, floats)| {
        (a | integers, b | floats)
    });
    let within = u16::MAX >> least;
    (integers & floats & within == 0).then_some(floats & within)
}

/// `summary`, that of the import at `addr`, with what the calls of it show
/// where nothing declares it.
pub(super) fn shown(program: &Program, addr: u64, summary: Summary) -> Summary {
    if summary.arity.is_some() {
        return summary;
    }
    let calls = program.import_arguments.get_or_init(|| all(program));
    let Some(passed) = calls.get(&addr) else {
        return summary;
    };
    Summary {
        floats: passed.floats,
        further_from: passed.further_from,
        float_positions: passed.float_positions,
        float_return: summary.float_return.max(passed.float_return),
        ..summary
    }
}

/// Which arguments of the import at `addr` go in floating-point registers, where nothing
/// declares it and every call in `ir` passes as many. Each is passed as a `double`, which
/// keeps all the bits of its register.
pub(super) fn floats(
    program: &Program,
    addr: u64,
    ir: &FunctionIr,
) -> Option<(Vec<Option<Precision>>, Option<Precision>)> {
    if !undeclared(&program.image, addr) {
        return None;
    }
    let summary = super::summary::summary(program, addr);
    let floats = summary.floats.filter(|floats| *floats != 0)?;
    let named = usize::from(summary.further_from);
    let count = if summary.float_positions == 0 {
        named + floats
    } else {
        named.max((u16::BITS - summary.float_positions.leading_zeros()) as usize)
    };
    let double = |position: usize| {
        if summary.float_positions == 0 {
            position >= named
        } else {
            summary.float_positions >> position & 1 != 0
        }
    };
    let params = (0..count)
        .map(|position| double(position).then_some(Precision::Double))
        .collect::<Vec<_>>();
    ir.blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .all(|stmt| match stmt {
            Stmt::Call {
                target: Some(target),
                through: None,
                args,
                floats_named,
                ..
            } if *target == addr => {
                *floats_named && args.as_ref().is_some_and(|args| args.len() == params.len())
            }
            _ => true,
        })
        .then_some((params, None))
}

/// Whether the function at `addr` is an import whose arguments nothing tells.
pub(super) fn undeclared(image: &vlk_loader::loader::Image, addr: u64) -> bool {
    image
        .functions
        .get(&addr)
        .is_some_and(|function| function.sources.contains(&NameSource::Plt))
        && super::summary::by_name(image, addr).arity.is_none()
        && !matches!(super::calls::declaration(image, addr), Ok(Some(_)))
}

fn all(program: &Program) -> FxHashMap<u64, Summary> {
    let image = &program.image;
    let imports: Vec<u64> = image
        .functions
        .keys()
        .copied()
        .filter(|addr| undeclared(image, *addr))
        .collect();
    let callers: BTreeSet<u64> = imports
        .iter()
        .flat_map(|addr| super::results::callers(program, *addr))
        .collect();
    let imports: FxHashSet<u64> = imports.into_iter().collect();
    let noreturn = |target| Summary {
        noreturn: super::summary::by_name(image, target).noreturn,
        ..Summary::default()
    };
    let mut sites: FxHashMap<u64, Vec<Site>> = FxHashMap::default();
    let convention = Convention::of(image.isa, image.format, false);
    let together = convention.counts_floats_with_integers();
    let mut results: FxHashMap<u64, BTreeSet<u8>> = FxHashMap::default();
    for caller in callers {
        let size = image.functions[&caller].size.unwrap_or(super::UNKNOWN_SIZE);
        let Ok(blocks) =
            crate::lift::lift_with(program, caller, size, &FxHashSet::default(), &noreturn)
        else {
            continue;
        };
        let convention = crate::lift::convention_of(image, caller);
        if let Some(slot) = super::float_result::float_return_slot(image.isa) {
            for (target, precision) in results_of(&blocks, slot, &imports) {
                results
                    .entry(target)
                    .or_default()
                    .insert(precision.bits() / 8);
            }
        }
        // MIPS calls take the count of a variadic callee from its code alone.
        if matches!(convention, Convention::O32 | Convention::N64) {
            continue;
        }
        for site in sites_of(&blocks, image.isa, convention, &imports) {
            sites.entry(site.target).or_default().push(site);
        }
    }
    let mut found: FxHashMap<u64, Summary> = sites
        .into_iter()
        .map(|(target, sites)| {
            let integers = count(sites.iter().map(|site| site.integers.as_slice()));
            let floats = count(sites.iter().map(|site| site.floats.as_slice()));
            let mut summary = Summary {
                floats,
                further_from: integers.unwrap_or(0) as u8,
                ..Summary::default()
            };
            if together {
                match positions(&sites, convention) {
                    Some(positions) => {
                        summary.floats = Some(positions.count_ones() as usize);
                        summary.float_positions = positions;
                    }
                    None => summary.floats = None,
                }
            }
            (target, summary)
        })
        .collect();
    for (target, bytes) in results {
        // Uses of both precisions say nothing.
        if let (Some(&only), 1) = (bytes.first(), bytes.len())
            && image.float_abi.in_registers(u64::from(only))
        {
            found.entry(target).or_default().float_return = only;
        }
    }
    found
}

/// The calls to `imports` after which their block uses the float return register `slot`
/// as a float before anything writes it. Calls leave it changed, so it holds the result.
fn results_of(blocks: &[Block], slot: u16, imports: &FxHashSet<u64>) -> Vec<(u64, Precision)> {
    let mut found = Vec::new();
    for block in blocks {
        let mut called = None;
        for stmt in &block.stmts {
            if let Stmt::Call {
                kind,
                target,
                through,
                ..
            } = stmt
            {
                called = target.filter(|target| {
                    *kind == CallKind::Invoke && through.is_none() && imports.contains(target)
                });
                continue;
            }
            let Some(target) = called else {
                continue;
            };
            let used = match stmt {
                Stmt::Store { value, width, .. } if is_register(value, slot) => match width {
                    4 => Some(Precision::Single),
                    8 => Some(Precision::Double),
                    _ => None,
                },
                _ => stmt
                    .operands()
                    .into_iter()
                    .find_map(|value| used_as(value, slot)),
            };
            if let Some(precision) = used {
                found.push((target, precision));
                called = None;
            } else if vlk_ir::ir::visit::statement_writes_register(stmt, slot) {
                called = None;
            }
        }
    }
    found
}

fn is_register(value: &Expr, slot: u16) -> bool {
    match value {
        Expr::Reg { index, .. } => *index == slot,
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } => matches!(rhs.as_ref(), Expr::Const(0xffff_ffff)) && is_register(lhs, slot),
        _ => false,
    }
}

/// The precision of the operation in `value` that reads `slot`.
fn used_as(value: &Expr, slot: u16) -> Option<Precision> {
    if let Expr::Apply { op, args } = value
        && args.iter().any(|arg| is_register(arg, slot))
        && let Some(precision) = op.argument_precision()
    {
        return Some(precision);
    }
    vlk_ir::ir::visit::children(value)
        .into_iter()
        .find_map(|child| used_as(child, slot))
}

/// The calls to `imports` in a function's code, as it was lifted.
fn sites_of(
    blocks: &[Block],
    isa: Isa,
    convention: Convention,
    imports: &FxHashSet<u64>,
) -> Vec<Site> {
    let integers = convention.arguments();
    let registers: Vec<u16> = integers
        .iter()
        .chain(convention.float_arguments())
        .copied()
        .collect();
    if blocks.is_empty() || registers.is_empty() {
        return Vec::new();
    }
    let entries = entries(blocks, &registers);
    let frame = frame_registers(blocks, isa);
    let mut kept: FxHashSet<(usize, usize)> = FxHashSet::default();
    let mut readers: FxHashMap<(usize, usize), Reader> = FxHashMap::default();
    let mut calls = Vec::new();
    for (block, entry) in entries.into_iter().enumerate() {
        // Code nothing is seen to reach shows nothing.
        let Some(mut sources) = entry else {
            continue;
        };
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            let call = matches!(stmt, Stmt::Call { .. });
            for (register, sources) in registers.iter().zip(&sources) {
                if !reads(stmt, *register, convention) {
                    continue;
                }
                let reader = if call {
                    Reader::Call(block, position)
                } else {
                    Reader::Other
                };
                if stores_to_frame(stmt, *register, &frame) {
                    kept.extend(sources.iter().filter_map(|source| match source {
                        Source::Write(at, write) => Some((*at, *write)),
                        _ => None,
                    }));
                    continue;
                }
                for source in sources {
                    if let Source::Write(at, write) = source {
                        readers
                            .entry((*at, *write))
                            .and_modify(|known| {
                                if *known != reader {
                                    *known = Reader::Other;
                                }
                            })
                            .or_insert(reader);
                    }
                }
            }
            if let Stmt::Call {
                target: Some(target),
                through: None,
                args: None,
                kind,
                ..
            } = stmt
                && imports.contains(target)
            {
                calls.push((*target, *kind, (block, position), sources.clone()));
            }
            pass(&registers, &mut sources, stmt, (block, position));
        }
    }
    calls
        .into_iter()
        .map(|(target, kind, at, sources)| {
            let mut shown: Vec<Register> = sources
                .iter()
                .map(|sources| {
                    if sources.contains(&Source::Lost) {
                        return Register::Lost;
                    }
                    let alone = sources.iter().all(|source| {
                        matches!(source, Source::Write(block, position)
                            if readers.get(&(*block, *position)) == Some(&Reader::Call(at.0, at.1))
                                && passes_a_value(blocks, (*block, *position), kind, convention))
                    });
                    let stored = sources.iter().any(|source| {
                        matches!(source, Source::Write(block, position)
                            if kept.contains(&(*block, *position)))
                    });
                    match (alone, stored) {
                        (true, false) => Register::Set,
                        (true, true) => Register::Kept,
                        (false, _) => Register::Held,
                    }
                })
                .collect();
            let floats = shown.split_off(integers.len());
            Site {
                target,
                integers: shown,
                floats,
            }
        })
        .collect()
}

/// The stack pointer, and the frame pointer where the function sets it from
/// the stack pointer as it starts.
fn frame_registers(blocks: &[Block], isa: Isa) -> Vec<u16> {
    let sp = vlk_arch::arch::stack_pointer(isa);
    let fp = vlk_arch::arch::frame_pointer(isa);
    let framed = blocks[0].stmts.iter().any(|stmt| {
        matches!(stmt, Stmt::Assign { dest, value, .. }
            if dest.index == fp && based_on(value, &[sp]))
    });
    if framed { vec![sp, fp] } else { vec![sp] }
}

/// Whether `expr` is one of `registers`, or a constant from it.
fn based_on(expr: &Expr, registers: &[u16]) -> bool {
    match expr {
        Expr::Reg { index, .. } => registers.contains(index),
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
        } => matches!(rhs.as_ref(), Expr::Const(_)) && based_on(lhs, registers),
        _ => false,
    }
}

fn stores_to_frame(stmt: &Stmt, register: u16, frame: &[u16]) -> bool {
    let Stmt::Store { addr, value, .. } = stmt else {
        return false;
    };
    // A narrow store takes the low bits of the register.
    let stored = match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(_)) => lhs,
        _ => value,
    };
    matches!(stored, Expr::Reg { index, .. } if *index == register) && based_on(addr, frame)
}

/// Whether `stmt` may read `register`, the registers it reads unnamed too.
fn reads(stmt: &Stmt, register: u16, convention: Convention) -> bool {
    match stmt {
        // Where it goes is not known, nor what the code there reads.
        Stmt::BrIndirect { .. } | Stmt::Unsupported { .. } => true,
        Stmt::Ret { .. } if convention.results().contains(&register) => true,
        _ => vlk_ir::ir::visit::statement_reads_register(stmt, register),
    }
}

fn pass(registers: &[u16], sources: &mut Sources, stmt: &Stmt, at: (usize, usize)) {
    for (register, sources) in registers.iter().zip(sources) {
        let source = match stmt {
            Stmt::Call {
                convention,
                clobbers,
                kind,
                outputs,
                ..
            } => {
                // A second result register is seldom one.
                let result = *kind != CallKind::Syscall
                    && [
                        convention.results().first(),
                        convention.float_arguments().first(),
                    ]
                    .contains(&Some(register))
                    && outputs.iter().any(|output| output.register == *register);
                if result {
                    Source::Given
                } else if convention.clobbers_register(*clobbers, *register) {
                    Source::Lost
                } else {
                    continue;
                }
            }
            Stmt::Unsupported { .. } => Source::Lost,
            _ if vlk_ir::ir::visit::statement_writes_register(stmt, *register) => {
                Source::Write(at.0, at.1)
            }
            _ => continue,
        };
        *sources = BTreeSet::from([source]);
    }
}

/// What each block starts with, or none where no path is seen to reach it.
fn entries(blocks: &[Block], registers: &[u16]) -> Vec<Option<Sources>> {
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    let mut entries: Vec<Option<Sources>> = vec![None; blocks.len()];
    entries[0] = Some(vec![BTreeSet::from([Source::Given]); registers.len()]);
    let mut pending = vec![0];
    while let Some(block) = pending.pop() {
        let Some(mut sources) = entries[block].clone() else {
            continue;
        };
        for (position, stmt) in blocks[block].stmts.iter().enumerate() {
            pass(registers, &mut sources, stmt, (block, position));
        }
        for &next in &successors[block] {
            let changed = match &mut entries[next] {
                None => {
                    entries[next] = Some(sources.clone());
                    true
                }
                Some(known) => known
                    .iter_mut()
                    .zip(&sources)
                    .fold(false, |changed, (a, b)| {
                        let before = a.len();
                        a.extend(b);
                        changed | (a.len() != before)
                    }),
            };
            if changed {
                pending.push(next);
            }
        }
    }
    entries
}

/// Whether the write has no other purpose than its value: the instruction
/// does nothing else, and does not restore or clear the register on the way
/// out of the function.
fn passes_a_value(
    blocks: &[Block],
    (block, position): (usize, usize),
    kind: CallKind,
    convention: Convention,
) -> bool {
    let stmts = &blocks[block].stmts;
    let Stmt::Assign { at, value, dest } = &stmts[position] else {
        return false;
    };
    // An instruction that writes a float clears the rest of its vector register.
    let upper_half = |register: u16| {
        matches!(
            convention,
            Convention::Aapcs64 | Convention::SysV | Convention::Win64
        ) && convention.float_arguments().contains(&dest.index)
            && register == dest.index + 1
    };
    let alone = at.is_some()
        && !stmts.iter().enumerate().any(|(other, stmt)| {
            other != position
                && stmt.origin() == *at
                && (matches!(stmt, Stmt::Store { .. })
                    || vlk_ir::ir::visit::statement_writes(stmt)
                        .iter()
                        .any(|register| *register != dest.index && !upper_half(*register)))
        });
    let leaving = kind == CallKind::Tail
        && match value {
            Expr::Const(value) => *value == 0,
            Expr::Load { addr, .. } => {
                let mut read = FxHashSet::default();
                vlk_ir::ir::visit::collect_reads(addr, &mut read);
                convention
                    .fixed()
                    .iter()
                    .any(|register| read.contains(register))
            }
            _ => false,
        };
    alone && !leaving
}

#[cfg(test)]
mod tests;
