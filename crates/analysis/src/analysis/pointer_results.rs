//! The values the callee of a call through a pointer returns, from what is read
//! after the call.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{Call, Expr, FunctionIr, ResultRegister, Stmt, StmtKind};
use vlk_types::types::{CType, Precision};

use super::import_arguments::float_read;
use super::results::float_members;

/// The values for each call, by its address and pointer: one that stands for several has no
/// address.
pub type Results = FxHashMap<(Option<u64>, Option<Expr>), Vec<ResultRegister>>;

fn key(call: &Stmt) -> Option<(Option<u64>, Option<Expr>)> {
    Some((call.at, call.call()?.through.clone()))
}

pub fn of<'a>(results: &'a Results, call: &Stmt) -> Option<&'a [ResultRegister]> {
    results.get(&key(call)?).map(Vec::as_slice)
}

/// The values for each call where they are more than one, a float or a vector. A call keeps
/// no value in a result register, so the furthest one used after it tells.
pub fn read(ir: &FunctionIr) -> Results {
    let mut found = Results::default();
    for (stmt, read) in read_after(ir) {
        let Some(call) = stmt.call() else {
            continue;
        };
        let registers = call.convention.integer_results();
        let taken = |register: &u16| {
            let mut outputs = call.outputs.iter();
            let output = outputs.find(|output| output.register == *register)?;
            read.contains(&output.dest.index)
                .then_some(output.dest.index)
        };
        // The values past the first are taken together: one read past a value nothing
        // reads is no result.
        let further = registers
            .iter()
            .skip(1)
            .take_while(|register| call.convention.several_results() && taken(register).is_some())
            .count();
        let vectors = if ir.isa == vlk_base::target::Isa::X86_64 {
            vectors(call, &read)
        } else {
            Vec::new()
        };
        if !vectors.is_empty()
            && let Some(key) = key(stmt)
        {
            let first = usize::from(taken(&registers[0]).is_some());
            let integers = if further > 0 { further + 1 } else { first };
            let mut results = ResultRegister::integers(&registers[..integers]);
            results.extend(vectors);
            let slots = |results: &[ResultRegister]| -> usize {
                results
                    .iter()
                    .map(|result| result.slots(ir.isa).len())
                    .sum()
            };
            let known = found.entry(key).or_default();
            if slots(&results) > slots(known) {
                *known = results;
            }
            continue;
        }
        if !call.convention.several_values() {
            // Of the two registers one holds the result, and only a float is in the second.
            if let Some(&register) = call.convention.float_results().first()
                && let Some(dest) = taken(&register)
                && let Some(key) = key(stmt)
            {
                let precision = if ir.float_abi.in_registers(8) {
                    read_as(ir, dest).unwrap_or(Precision::Double)
                } else {
                    Precision::Single
                };
                let ty = CType::Named(precision.held(ir.isa, ir.float_abi).name().to_owned());
                found.insert(key, vec![ResultRegister { register, ty }]);
            }
            continue;
        }
        // A member of a structure of floats may be read alone.
        let floats: Vec<Option<u16>> = call.convention.float_results().iter().map(taken).collect();
        let last = floats.iter().rposition(Option::is_some);
        let floats: Vec<Option<Precision>> = floats[..last.map_or(0, |last| last + 1)]
            .iter()
            .map(|dest| read_as(ir, (*dest)?))
            .collect();
        let integers = if floats.is_empty() || further > 0 || taken(&registers[0]).is_some() {
            further + 1
        } else {
            0
        };
        if (integers > 1 || !floats.is_empty())
            && let Some(key) = key(stmt)
        {
            let floats = float_members(ir.isa, ir.float_abi, call.convention, &floats);
            let results: Vec<ResultRegister> = ResultRegister::integers(&registers[..integers])
                .into_iter()
                .chain(floats)
                .collect();
            let known = found.entry(key).or_default();
            if results.len() > known.len() {
                *known = results;
            }
        }
    }
    found
}

/// The results `call` returns in x86-64 vector registers, each as wide as `read` tells, where
/// one of them is more than 16 bytes.
fn vectors(call: &Call, read: &FxHashSet<u16>) -> Vec<ResultRegister> {
    use vlk_arch::arch::x86::{vector_part, vector_slot};
    let mut parts = std::collections::BTreeMap::<u16, u16>::new();
    for output in &call.outputs {
        if let Some((number, part)) = vector_part(output.register)
            && read.contains(&output.dest.index)
        {
            let last = parts.entry(number).or_default();
            *last = part.max(*last);
        }
    }
    if parts.values().all(|last| *last < 2) {
        return Vec::new();
    }
    let result = |(number, last): (u16, u16)| {
        let ty = match last {
            0 => CType::Named("double".to_owned()),
            last => CType::vector(u64::from(last + 1).next_power_of_two() * 8),
        };
        let register = vector_slot(number, 0)?;
        Some(ResultRegister { register, ty })
    };
    parts.into_iter().filter_map(result).collect()
}

/// The precision of the float that `ir` reads in the register `index`, where all its uses
/// agree on one.
fn read_as(ir: &FunctionIr, index: u16) -> Option<Precision> {
    let stmts = ir.blocks.iter().flat_map(|block| &block.stmts);
    let mut read = stmts.filter_map(|stmt| float_read(stmt, index));
    let first = read.next()?;
    read.all(|precision| precision == first).then_some(first)
}

/// A later call's arguments count as read only where Go lists the callee's arguments:
/// elsewhere the number is itself an estimate.
fn read_after(ir: &FunctionIr) -> Vec<(&Stmt, FxHashSet<u16>)> {
    let through_pointer = |stmt: &Stmt| {
        matches!(&stmt.kind, StmtKind::Call(Call { target, through, convention, .. })
            if (convention.several_values() || !convention.float_results().is_empty())
                && (through.is_some() || target.is_none()))
    };
    let mut found = Vec::new();
    if !ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(through_pointer)
    {
        return found;
    }
    let step = |stmt: &Stmt, live: &mut FxHashSet<u16>| {
        let (writes, mut reads) = vlk_ir::ir::visit::statement_registers(stmt);
        if let StmtKind::Call(Call {
            target,
            through,
            args,
            ..
        }) = &stmt.kind
        {
            reads.clear();
            if let Some(through) = through {
                vlk_ir::ir::visit::collect_reads(through, &mut reads);
            }
            if through.is_none()
                && target
                    .and_then(|target| ir.callee(target))
                    .is_some_and(|callee| callee.lists_arguments)
            {
                for value in args.iter().flatten() {
                    vlk_ir::ir::visit::collect_reads(value, &mut reads);
                }
            }
        }
        live.retain(|register| writes.binary_search(register).is_err());
        live.extend(reads);
    };
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let leaving = |entering: &[FxHashSet<u16>], index: usize, live: &mut FxHashSet<u16>| {
        for next in &cfg.successors[index] {
            live.extend(&entering[*next]);
        }
    };
    let entering = vlk_ir::ir::cfg::backward(&cfg, &FxHashSet::default(), |index, known, live| {
        leaving(known, index, live);
        for stmt in ir.blocks[index].stmts.iter().rev() {
            step(stmt, live);
        }
    });
    for (index, block) in ir.blocks.iter().enumerate() {
        let mut live = FxHashSet::default();
        leaving(&entering, index, &mut live);
        for stmt in block.stmts.iter().rev() {
            if through_pointer(stmt) {
                found.push((stmt, live.clone()));
            }
            step(stmt, &mut live);
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_types::types::{CallKind, Convention};

    #[test]
    fn calls_without_an_address_are_told_apart_by_their_pointer() {
        let through = |pointer: u16| Stmt {
            at: None,
            kind: StmtKind::Call(Call {
                through: Some(Expr::reg(pointer, 64)),
                outputs: vlk_ir::ir::fallback_call_outputs(Convention::GoAmd64, Isa::X86_64, None),
                ..Call::new(CallKind::Invoke, Convention::GoAmd64)
            }),
        };
        // rax and rbx are the first two result registers.
        let store = |register| Stmt::store(Expr::number(0x5000), Expr::reg(register, 64), 8);
        let (both, first) = (through(12), through(13));
        let ir = FunctionIr::single_block(
            Isa::X86_64,
            vec![
                both.clone(),
                store(0),
                store(3),
                first.clone(),
                store(0),
                Stmt::ret(Expr::number(0)),
            ],
        );
        let results = read(&ir);
        assert_eq!(
            of(&results, &both),
            Some(ResultRegister::integers(&[0, 3]).as_slice())
        );
        assert_eq!(of(&results, &first), None);
    }

    #[test]
    fn a_call_through_a_pointer_returns_the_floats_read_after_it() {
        let results_read = |registers: &[u16], width: u8| {
            let call = Stmt {
                at: None,
                kind: StmtKind::Call(Call {
                    through: Some(Expr::reg(8, 64)),
                    outputs: vlk_ir::ir::fallback_call_outputs(
                        Convention::Aapcs64,
                        Isa::AArch64,
                        None,
                    ),
                    ..Call::new(CallKind::Invoke, Convention::Aapcs64)
                }),
            };
            let stores = registers.iter().map(|&register| {
                Stmt::store(Expr::number(0x5000), Expr::reg(register, width * 8), width)
            });
            let stmts = std::iter::once(call.clone())
                .chain(stores)
                .chain([Stmt::ret(Expr::number(0))]);
            let ir = FunctionIr::single_block(Isa::AArch64, stmts.collect());
            let found = read(&ir);
            let results = of(&found, &call).unwrap_or_default();
            results
                .iter()
                .map(|result| (result.register, result.ty.to_string()))
                .collect::<Vec<_>>()
        };
        let float = |register: u16, ty: &str| (register, ty.to_owned());
        assert_eq!(results_read(&[32], 4), [float(32, "float")]);
        assert_eq!(
            results_read(&[36], 8),
            [32, 34, 36].map(|register| float(register, "double"))
        );
        assert!(results_read(&[0], 8).is_empty());
    }
}
