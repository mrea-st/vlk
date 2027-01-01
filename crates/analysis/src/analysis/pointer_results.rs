//! The values the callee of a call through a pointer returns, from what is read
//! after the call.

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_arch::arch::RegisterIndex;
use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, ResultRegister, Stmt};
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
        let taken = |register: &RegisterIndex| {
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
        let vectors = match ir.isa {
            Isa::X86_64 => vectors(call, &read),
            Isa::AArch64 => vector_members(call, &read),
            _ => Vec::new(),
        };
        if !vectors.is_empty()
            && let Some(key) = key(stmt)
        {
            // An integer and vectors come back together on x86-64 alone.
            let first = usize::from(ir.isa == Isa::X86_64 && taken(&registers[0]).is_some());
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
        let floats: Vec<Option<RegisterIndex>> =
            call.convention.float_results().iter().map(taken).collect();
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
/// one of them is a vector.
fn vectors(call: &Call, read: &FxHashSet<RegisterIndex>) -> Vec<ResultRegister> {
    use vlk_arch::arch::x86::{vector_part, vector_slot};
    let mut parts = std::collections::BTreeMap::<RegisterIndex, RegisterIndex>::new();
    for output in &call.outputs {
        if let Some((number, part)) = vector_part(output.register)
            && read.contains(&output.dest.index)
        {
            let last = parts.entry(number).or_default();
            *last = part.max(*last);
        }
    }
    if parts.values().all(|last| *last == 0) {
        return Vec::new();
    }
    let result = |(number, last): (RegisterIndex, RegisterIndex)| {
        let ty = match last {
            0 => CType::Named("double".to_owned()),
            last => CType::vector(u64::from(last + 1).next_power_of_two() * 8),
        };
        let register = vector_slot(number, 0)?;
        Some(ResultRegister { register, ty })
    };
    parts.into_iter().filter_map(result).collect()
}

/// The `AArch64` vectors `call` returns, up to the last of which `read` has the upper half: a
/// structure of several has members of one type.
fn vector_members(call: &Call, read: &FxHashSet<RegisterIndex>) -> Vec<ResultRegister> {
    let registers = call.convention.float_results();
    let whole = |low: &RegisterIndex| {
        let mut outputs = call.outputs.iter();
        outputs.any(|output| output.register == low + 1 && read.contains(&output.dest.index))
    };
    let count = registers.iter().rposition(whole).map_or(0, |last| last + 1);
    let vector = |register: &RegisterIndex| ResultRegister {
        register: *register,
        ty: CType::vector(16),
    };
    registers[..count].iter().map(vector).collect()
}

/// The precision of the float that `ir` reads in the register `index`, where all its uses
/// agree on one.
fn read_as(ir: &FunctionIr, index: RegisterIndex) -> Option<Precision> {
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let mut read = stmts.filter_map(|stmt| {
        let mut operands = stmt.operands().into_iter();
        if operands.any(|value| shifted(value, index)) {
            return Some(Precision::Double);
        }
        float_read(stmt, index)
    });
    let first = read.next()?;
    read.all(|precision| precision == first).then_some(first)
}

/// Whether `value` takes the second of two singles from the register `index`.
fn shifted(value: &Expr, index: RegisterIndex) -> bool {
    let second = matches!(value, Expr::Bin { op: BinOp::Shr, lhs, rhs, .. }
        if matches!(lhs.as_ref(), Expr::Reg { index: register, .. } if *register == index)
            && matches!(rhs.as_ref(), Expr::Const(32.., _)));
    let mut parts = vlk_ir::ir::visit::children(value).into_iter();
    second || parts.any(|part| shifted(part, index))
}

/// The registers read after each call through a pointer. A later call reads those of its
/// arguments only where the code tells which it passes, or moved them there: what a call left
/// in an argument register may be no argument of the next.
fn read_after(ir: &FunctionIr) -> Vec<(&Stmt, FxHashSet<RegisterIndex>)> {
    let through_pointer = |stmt: &Stmt| {
        matches!(stmt.call(), Some(Call { target, through, convention, .. })
            if (convention.several_values() || !convention.float_results().is_empty())
                && (through.is_some() || target.is_none()))
    };
    let mut found = Vec::new();
    if !ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(through_pointer)
    {
        return found;
    }
    let stmts = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    let outputs = stmts.flat_map(|stmt| stmt.call_outputs());
    let left_in: FxHashMap<RegisterIndex, RegisterIndex> = outputs
        .map(|output| (output.dest.index, output.register))
        .collect();
    let in_place = |call: &Call, position: usize, value: &Expr| {
        let mut reads = FxHashSet::default();
        vlk_ir::ir::visit::collect_reads(value, &mut reads);
        let own = call.convention.arguments().get(position);
        reads
            .iter()
            .filter_map(|read| left_in.get(read))
            .any(|left| own == Some(left) || call.convention.float_arguments().contains(left))
    };
    let step = |stmt: &Stmt, live: &mut FxHashSet<RegisterIndex>| {
        let (writes, mut reads) = vlk_ir::ir::visit::statement_registers(stmt);
        if let Some(call) = stmt.call() {
            reads.clear();
            if let Some(through) = &call.through {
                vlk_ir::ir::visit::collect_reads(through, &mut reads);
            }
            for (position, value) in call.args.iter().flatten().enumerate() {
                if !(call.undecided && in_place(call, position, value)) {
                    vlk_ir::ir::visit::collect_reads(value, &mut reads);
                }
            }
        }
        live.retain(|register| !writes.contains(register));
        live.extend(reads);
    };
    let cfg = vlk_ir::ir::cfg::Cfg::of(ir);
    let leaving = |entering: &[FxHashSet<RegisterIndex>],
                   index: usize,
                   live: &mut FxHashSet<RegisterIndex>| {
        for next in &cfg.successors[index] {
            live.extend(&entering[*next]);
        }
    };
    let entering = vlk_ir::ir::cfg::backward(&cfg, &FxHashSet::default(), |index, known, live| {
        leaving(known, index, live);
        for stmt in ir.code.blocks[index].stmts.iter().rev() {
            step(stmt, live);
        }
    });
    for (index, block) in ir.code.blocks.iter().enumerate() {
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
    use vlk_types::types::{CallKind, Convention};

    #[test]
    fn calls_without_an_address_are_told_apart_by_their_pointer() {
        let through = |pointer: RegisterIndex| {
            Stmt::from(Call {
                through: Some(Expr::reg(pointer, 64)),
                outputs: vlk_ir::ir::fallback_call_outputs(Convention::GoAmd64, Isa::X86_64, None),
                ..Call::new(CallKind::Invoke, Convention::GoAmd64)
            })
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
    fn two_singles_in_one_register_are_returned_whole() {
        let xmm0 = Convention::SysV.float_results()[0];
        let call = Stmt::from(Call {
            through: Some(Expr::reg(8, 64)),
            outputs: vlk_ir::ir::fallback_call_outputs(Convention::SysV, Isa::X86_64, None),
            ..Call::new(CallKind::Invoke, Convention::SysV)
        });
        let store = |value| Stmt::store(Expr::number(0x5000), value, 4);
        let second = Expr::bin(BinOp::Shr, Expr::reg(xmm0, 64), Expr::number(32));
        for (stores, ty) in [
            (vec![store(Expr::reg(xmm0, 64))], "float"),
            (vec![store(Expr::reg(xmm0, 64)), store(second)], "double"),
        ] {
            let stmts = std::iter::once(call.clone())
                .chain(stores)
                .chain([Stmt::ret(Expr::number(0))]);
            let ir = FunctionIr::single_block(Isa::X86_64, stmts.collect());
            let found = read(&ir);
            let results = of(&found, &call).unwrap_or_default();
            let types: Vec<_> = results.iter().map(|result| result.ty.to_string()).collect();
            assert_eq!(types, [ty]);
        }
    }

    #[test]
    fn a_call_through_a_pointer_returns_the_floats_read_after_it() {
        let results_read = |registers: &[RegisterIndex], width: u8| {
            let call = Stmt::from(Call {
                through: Some(Expr::reg(8, 64)),
                outputs: vlk_ir::ir::fallback_call_outputs(Convention::Aapcs64, Isa::AArch64, None),
                ..Call::new(CallKind::Invoke, Convention::Aapcs64)
            });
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
        let float = |register: RegisterIndex, ty: &str| (register, ty.to_owned());
        assert_eq!(results_read(&[32], 4), [float(32, "float")]);
        assert_eq!(
            results_read(&[36], 8),
            [32, 34, 36].map(|register| float(register, "double"))
        );
        assert!(results_read(&[0], 8).is_empty());
    }

    #[test]
    fn a_later_call_reads_what_is_moved_into_its_arguments() {
        // x0 and x1, then d0.
        let passed = |args: &[RegisterIndex], undecided: bool| {
            let convention = Convention::Aapcs64;
            let first = Stmt::from(Call {
                outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::AArch64, None),
                ..Call::through(Expr::reg(8, 64), convention)
            });
            let args = args.iter().map(|register| Expr::reg(*register, 64));
            let second = Stmt::from(Call {
                undecided,
                ..Call::to(0x1000, convention).with_args(args.collect())
            });
            let stmts = vec![first.clone(), second, Stmt::ret(Expr::number(0))];
            let found = read(&FunctionIr::single_block(Isa::AArch64, stmts));
            of(&found, &first).map_or(0, <[_]>::len)
        };
        assert_eq!(passed(&[0, 1], false), 2);
        assert_eq!(passed(&[0, 1], true), 0);
        assert_eq!(passed(&[1], true), 2);
        assert_eq!(passed(&[0, 32], true), 0);
    }

    #[test]
    fn a_message_reads_the_results_it_passes() {
        let convention = Convention::AppleArm64;
        let send = |at: u64, args: Vec<Expr>, undecided: bool| {
            let through = Expr::load(Expr::address(0x4000), 8);
            let call = Call {
                message: Some(vlk_ir::ir::Message {
                    selector: Some(0x3000),
                    returns_in_memory: false,
                }),
                undecided,
                outputs: vlk_ir::ir::fallback_call_outputs(convention, Isa::AArch64, None),
                ..Call::through(through, convention).with_args(args)
            };
            Stmt::from(call).with_origin(Some(at))
        };
        let words = || vec![Expr::reg(19, 64), Expr::reg(20, 64)];
        for undecided in [false, true] {
            let first = send(0x10, words(), false);
            let mut passed = words();
            passed.push(Expr::reg(32, 64));
            let stmts = vec![
                first.clone(),
                send(0x14, passed, undecided),
                Stmt::ret(Expr::number(0)),
            ];
            let found = read(&FunctionIr::single_block(Isa::AArch64, stmts));
            let results = of(&found, &first).unwrap_or_default();
            assert_eq!(results.len(), usize::from(!undecided));
        }
    }
}
