//! How many arguments an import that nothing declares takes at least, as the
//! calls of it in the program show. A write of an argument register that only one
//! call can read is there for that call; a register that merely still holds
//! a value says nothing.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::{Block, Expr, Stmt};
use vlk_loader::loader::{NameSource, Summary};
use vlk_program::program::Program;
use vlk_types::types::{CallKind, Convention};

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
/// fewest any call shows, as those of a variadic function differ. None where
/// no call shows one, or where another call left one of them changed.
fn count<'a>(sites: impl Iterator<Item = &'a [Register]> + Clone) -> Option<usize> {
    let least = sites
        .clone()
        .filter_map(|registers| {
            registers
                .iter()
                .rposition(|register| *register == Register::Set)
                .map(|last| last + 1)
        })
        .min()?;
    let mut sites = sites;
    sites
        .all(|registers| !registers[..least].contains(&Register::Lost))
        .then_some(least)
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
        ..summary
    }
}

fn undeclared(program: &Program, addr: u64) -> bool {
    let image = &program.image;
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
        .filter(|addr| undeclared(program, *addr))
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
    for caller in callers {
        let size = image.functions[&caller].size.unwrap_or(super::UNKNOWN_SIZE);
        let Ok(blocks) =
            crate::lift::lift_with(program, caller, size, &FxHashSet::default(), &noreturn)
        else {
            continue;
        };
        let convention = crate::lift::convention_of(image, caller);
        // MIPS calls take the count of a variadic callee from its code alone.
        if matches!(convention, Convention::O32 | Convention::N64) {
            continue;
        }
        for site in sites_of(&blocks, convention, &imports) {
            sites.entry(site.target).or_default().push(site);
        }
    }
    sites
        .into_iter()
        .map(|(target, sites)| {
            let summary = Summary {
                floats: count(sites.iter().map(|site| site.floats.as_slice())),
                further_from: count(sites.iter().map(|site| site.integers.as_slice())).unwrap_or(0)
                    as u8,
                ..Summary::default()
            };
            (target, summary)
        })
        .collect()
}

/// The calls to `imports` in a function's code, as it was lifted.
fn sites_of(blocks: &[Block], convention: Convention, imports: &FxHashSet<u64>) -> Vec<Site> {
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
                    if alone { Register::Set } else { Register::Held }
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
    let alone = at.is_some()
        && !stmts.iter().enumerate().any(|(other, stmt)| {
            other != position
                && stmt.origin() == *at
                && (matches!(stmt, Stmt::Store { .. })
                    || vlk_ir::ir::visit::statement_writes(stmt)
                        .iter()
                        .any(|register| *register != dest.index))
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
