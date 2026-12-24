//! Which result registers a function sets on every path to its returns. A
//! register a call writes holds a result only where the callee returns one
//! there: what a callee that returns nothing leaves is no value.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_arch::arch::RETURN;
use vlk_base::target::Isa;
use vlk_ir::ir::cfg::{Cfg, Forward, Place, backward};
use vlk_ir::ir::visit::{statement_reads_register, statement_writes_register};
use vlk_ir::ir::{Block, Call, Expr, Operation, Stmt, StmtKind};
use vlk_program::program::Program;
use vlk_types::types::{CType, Convention};

/// Whether an assignment gives `register` a value that every path from there returns with
/// and none reads: compilers leave no such value but a result, or what an instruction that
/// writes memory gives besides.
pub(super) fn leaves_unread(blocks: &[Block], register: u16) -> bool {
    let cfg = Cfg::normal(blocks);
    // Whether some path may read the register, or not return with what it holds.
    let before = |stmt: &Stmt, after: bool| match &stmt.kind {
        StmtKind::Ret { .. } => false,
        StmtKind::Call(_) | StmtKind::Unsupported { .. } => true,
        _ => {
            after
                || statement_reads_register(stmt, register)
                || statement_writes_register(stmt, register)
        }
    };
    let accesses =
        |stmt: &Stmt| matches!(stmt.kind, StmtKind::Store { .. } | StmtKind::Machine { .. });
    let out = |block: usize, entries: &[bool]| {
        let successors = &cfg.successors[block];
        successors.is_empty() || successors.iter().any(|next| entries[*next])
    };
    let entries = backward(&cfg, &false, |block, entries, live| {
        let stmts = blocks[block].stmts.iter().rev();
        *live = stmts.fold(out(block, entries), |after, stmt| before(stmt, after));
    });
    blocks.iter().enumerate().any(|(index, block)| {
        let mut after = out(index, &entries);
        block.stmts.iter().rev().any(|stmt| {
            let assigned = !after
                && matches!(&stmt.kind, StmtKind::Assign { dest, .. } if dest.index == register)
                && !block
                    .stmts
                    .iter()
                    .any(|other| other.at == stmt.at && accesses(other));
            after = before(stmt, after);
            assigned
        })
    })
}

/// How many of `registers`, from the first, hold a value on every path to a
/// return: one an assignment gives, one of the first `taken`, which are
/// arguments and set on entry, or a result of a call. `callee` tells how
/// many of the convention's result registers, which `registers` begins, a
/// call returns, or nothing where that is not known: then the
/// call sets every register it writes. A path through a call
/// `never` names does not go on. The constant `leftover` is no value: the
/// prologue computes it (see [`table_distance`]).
pub(crate) fn set_on_every_path(
    blocks: &[Block],
    registers: &[u16],
    taken: usize,
    callee: &mut dyn FnMut(&Stmt) -> Option<usize>,
    never: &mut dyn FnMut(&Stmt) -> bool,
    leftover: Option<u64>,
) -> usize {
    let cfg = Cfg::normal(blocks);
    // Where each block stops: at a return, or at a call that never returns,
    // after which nothing of the block runs and none of its successors.
    let stops: Vec<(Option<usize>, bool)> = blocks
        .iter()
        .map(|block| {
            block
                .stmts
                .iter()
                .enumerate()
                .find_map(|(at, stmt)| match &stmt.kind {
                    StmtKind::Ret { .. } => Some((Some(at), true)),
                    StmtKind::Call(_) if never(stmt) => Some((Some(at), false)),
                    _ => None,
                })
                .unwrap_or((None, true))
        })
        .collect();
    let mut reached = vec![false; blocks.len()];
    let mut work = vec![0];
    while let Some(index) = work.pop() {
        if index >= blocks.len() || std::mem::replace(&mut reached[index], true) {
            continue;
        }
        if stops[index].1 {
            work.extend(&cfg.successors[index]);
        }
    }
    let returns: Vec<(usize, usize)> = blocks
        .iter()
        .enumerate()
        .filter(|(index, block)| {
            reached[*index]
                && stops[*index]
                    .0
                    .is_some_and(|at| matches!(&block.stmts[at].kind, StmtKind::Ret { .. }))
        })
        .filter_map(|(index, _)| stops[index].0.map(|at| (index, at)))
        .collect();
    let mut known: FxHashMap<u64, Option<usize>> = FxHashMap::default();
    let mut sets = |stmt: &Stmt, position: usize| match &stmt.kind {
        StmtKind::Assign {
            value:
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                },
            ..
        } => false,
        StmtKind::Assign {
            value: Expr::Const(value, _),
            ..
        } => Some(*value) != leftover,
        StmtKind::Call(Call {
            target: Some(target),
            convention,
            ..
        }) if !convention.go_write_barrier() => known
            .entry(*target)
            .or_insert_with(|| callee(stmt))
            .is_none_or(|results| position < results),
        StmtKind::Call(Call {
            through: Some(_), ..
        }) => callee(stmt).is_none_or(|results| position < results),
        _ => true,
    };
    (0..registers.len())
        .take_while(|&position| {
            let register = registers[position];
            let mut seen = vec![false; blocks.len()];
            let mut pending = returns.clone();
            while let Some((index, at)) = pending.pop() {
                // A return of a value other than the return register's own
                // gives that result itself.
                if register == RETURN
                    && let Some(Stmt {
                        kind: StmtKind::Ret { value, .. },
                        ..
                    }) = blocks[index].stmts.get(at)
                    && !vlk_ir::ir::visit::reads_register(value, register)
                {
                    continue;
                }
                let written = blocks[index].stmts[..at]
                    .iter()
                    .rev()
                    .find(|stmt| vlk_ir::ir::visit::statement_writes_register(stmt, register));
                if let Some(stmt) = written {
                    if !sets(stmt, position) {
                        return false;
                    }
                    continue;
                }
                if index == 0 && position >= taken {
                    return false;
                }
                for &previous in &cfg.predecessors[index] {
                    if reached[previous]
                        && stops[previous].0.is_none()
                        && !std::mem::replace(&mut seen[previous], true)
                    {
                        pending.push((previous, blocks[previous].stmts.len()));
                    }
                }
            }
            true
        })
        .count()
}

/// Whether a function returns its result in memory: it stores through its first
/// argument, returns that argument on every path, and on some path leaves in `second`,
/// the second result register, no whole value: only its low part, or what it held.
/// `taken` are the argument registers it reads.
pub(crate) fn in_memory(
    isa: Isa,
    convention: Convention,
    blocks: &[Block],
    second: u16,
    taken: &[u16],
) -> bool {
    #[derive(Clone, PartialEq)]
    struct Held {
        /// The registers that hold the first argument.
        address: BTreeSet<u16>,
        second: bool,
    }
    let (None, Some(&first)) = (convention.indirect_result(), convention.arguments().first())
    else {
        return false;
    };
    let width = vlk_arch::arch::pointer_bits(isa);
    let step = |held: &mut Held, _, stmt: &Stmt| {
        let mut copied = None;
        let mut whole = true;
        if let StmtKind::Assign { dest, value, .. } = &stmt.kind {
            copied = matches!(value, Expr::Reg { index, .. } if held.address.contains(index))
                .then_some(dest.index)
                .filter(|_| dest.width >= width);
            whole = match value {
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                } => false,
                value => held.second || super::partial_write(value, second).is_none(),
            };
        }
        vlk_ir::ir::visit::for_each_write(stmt, |register| {
            held.address.remove(&register);
            if register == second {
                held.second = whole;
            }
        });
        held.address.extend(copied);
    };
    let mut analysis = vlk_ir::ir::cfg::analysis(step, |known: &mut Held, other: &Held| {
        let before = known.clone();
        known
            .address
            .retain(|register| other.address.contains(register));
        known.second &= other.second;
        *known != before
    });
    let start = Held {
        address: BTreeSet::from([first]),
        second: taken.contains(&second),
    };
    let cfg = Cfg::normal(blocks);
    let entries = vlk_ir::ir::cfg::forward(&mut analysis, blocks, &cfg, [(0, start)]);
    let mut stores = false;
    let mut leaves_second = true;
    let mut returns = false;
    for (index, entry) in entries.into_iter().enumerate() {
        let Some(mut held) = entry else {
            continue;
        };
        for (position, stmt) in blocks[index].stmts.iter().enumerate() {
            let holds = |value: &Expr| matches!(value, Expr::Reg { index, .. } if held.address.contains(index));
            match &stmt.kind {
                StmtKind::Store { addr, .. } => {
                    stores |= holds(vlk_ir::ir::memory::split_offset(addr).0);
                }
                StmtKind::Ret { value, .. } => {
                    if !holds(value) {
                        return false;
                    }
                    returns = true;
                    leaves_second &= held.second;
                }
                _ => {}
            }
            let at = Place {
                block: index,
                position,
            };
            analysis.step(&mut held, at, stmt);
        }
    }
    returns && stores && !leaves_second
}

/// The distance from the function at `addr` to the global pointer, which a
/// MIPS function that uses its table adds to its own address first.
pub(crate) fn table_distance(program: &Program, addr: u64) -> Option<u64> {
    let image = program.image();
    let global_pointer = image.global_pointer.filter(|_| image.isa.mips())?;
    let bits = u32::from(vlk_arch::arch::pointer_bits(image.isa));
    Some(global_pointer.wrapping_sub(addr) & vlk_ir::ir::semantics::mask(bits))
}

/// Whether `call` never returns.
pub(crate) fn never_returns(program: &Program, call: &Stmt) -> bool {
    crate::lift::called(program.image(), call)
        .is_some_and(|target| crate::analysis::summary::summary(program, target).noreturn)
}

/// The result registers of the function at `addr` that hold integers, in
/// order, and how many of them its arguments fill. Under a platform's
/// convention only the first may be an argument, where it passes the
/// first one.
pub(crate) fn result_registers(
    program: &Program,
    addr: u64,
    convention: Convention,
) -> (Vec<u16>, usize) {
    let registers = convention.integer_results().to_vec();
    let taken = if convention.go_registers() {
        vlk_loader::loader::go::argument_registers(program.image(), addr)
            .or_else(|| {
                let arguments = super::super::summary::summary(program, addr).arguments?;
                Some(arguments.count_in(convention.arguments()))
            })
            .unwrap_or(registers.len())
    } else {
        usize::from(convention.arguments().contains(&RETURN))
    };
    (registers, taken)
}

/// How many integer results `call` leaves in the result
/// registers of its convention: none where it is declared to return nothing
/// or a float, as its declaration, its type's method table or its own code
/// tells. Nothing where none of them does. The second answer is whether
/// the first leaned on a function `active` holds, still being decided.
pub(crate) fn integer_results_of(
    program: &Program,
    call: &Stmt,
    active: &mut FxHashSet<u64>,
) -> (Option<usize>, bool) {
    let image = program.image();
    let target = match &call.kind {
        StmtKind::Call(Call {
            target: Some(target),
            ..
        }) => *target,
        StmtKind::Call(Call {
            through: Some(_), ..
        }) => {
            // Only an import's slot names what the call reaches.
            let results = vlk_prototypes::prototypes::called(image, call).and_then(|prototype| {
                let float_abi =
                    crate::lift::soft_float::imported_float_abi(image, prototype.variadic);
                scalar_results(&prototype.ret, float_abi)
            });
            return (results, false);
        }
        _ => return (None, false),
    };
    let Some(function) = image.functions.get(&target) else {
        return (None, false);
    };
    if let Some(registers) = wide_scalar_results(program, target) {
        return (Some(registers), false);
    }
    let declared = if function.is_import_stub() {
        function
            .name
            .as_deref()
            .and_then(|name| vlk_prototypes::prototypes::for_image(name, image))
            .map(|prototype| (prototype.ret.clone(), prototype.variadic))
    } else {
        if image.go_code(target)
            && let Some(results) = super::stated_results(image, target)
        {
            return (Some(results), false);
        }
        vlk_loader::loader::dwarf::function_types(image, target)
            .and_then(|types| types.ret.clone().map(|ret| (ret, types.variadic)))
            .or_else(|| {
                crate::analysis::runtime::declaration(program, target)
                    .map(|prototype| (prototype.ret.clone(), prototype.variadic))
            })
    };
    match declared {
        Some((ty, variadic)) => {
            let float_abi = crate::lift::soft_float::declared_float_abi(image, target, variadic);
            (scalar_results(&ty, float_abi), false)
        }
        None => own_results(program, target, active),
    }
}

/// The integer result registers of a function declared to pass a scalar in two registers.
fn wide_scalar_results(program: &Program, target: u64) -> Option<usize> {
    use vlk_types::types::{AbiPiece, Passing, RegisterClass};
    let signature = crate::analysis::abi::composite_result(program, target)?;
    let Some(result) = &signature.abi.as_ref().ok()?.result else {
        return Some(0);
    };
    let Passing::Direct(pieces) = &result.passing else {
        return None;
    };
    let integers = |piece: &&AbiPiece| piece.class == Some(RegisterClass::Integer);
    (!result.aggregate).then(|| pieces.iter().filter(integers).count())
}

/// The integer result registers a value of `ty` fills, where it is a
/// scalar or nothing: none for a float the float ABI returns in a float
/// register.
fn scalar_results(ty: &CType, float_abi: vlk_base::target::FloatAbi) -> Option<usize> {
    if *ty == CType::Void {
        Some(0)
    } else if let Some(precision) = ty.precision() {
        float_abi
            .in_registers(u64::from(precision.bits() / 8))
            .then_some(0)
    } else if ty.integer().is_some() || ty.is_pointer() {
        Some(1)
    } else {
        None
    }
}

/// How many result registers the function at `addr` sets on every path to
/// a return, from its own code. A function still being decided, as in a
/// cycle of calls, may set them all; an answer that leaned on one is not
/// kept.
fn own_results(program: &Program, addr: u64, active: &mut FxHashSet<u64>) -> (Option<usize>, bool) {
    program
        .facts()
        .results_set
        .decide(addr, active, None, |active| {
            let mut leaned = false;
            let found = super::body(program, addr).and_then(|blocks| {
                let convention = crate::lift::convention_of(program, addr);
                if convention.results().is_empty() {
                    return None;
                }
                let (registers, taken) = result_registers(program, addr, convention);
                Some(set_on_every_path(
                    &blocks,
                    &registers,
                    taken,
                    &mut |call| {
                        let (results, provisional) = integer_results_of(program, call, active);
                        leaned |= provisional;
                        results
                    },
                    &mut |call| never_returns(program, call),
                    table_distance(program, addr),
                ))
            });
            (found, leaned)
        })
}
