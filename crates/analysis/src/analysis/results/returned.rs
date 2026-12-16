//! Which result registers a function sets on every path to its returns. A
//! register a call writes holds a result only where the callee returns one
//! there: what a callee that returns nothing leaves is no value.

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_arch::arch::RETURN;
use vlk_ir::ir::{Block, Expr, Operation, Stmt};
use vlk_program::program::Program;
use vlk_types::types::{CType, Convention};

/// How many of `registers`, from the first, hold a value on every path to a
/// return: one an assignment gives, one of the first `taken`, which are
/// arguments and set on entry, or a result of a call. `callee` tells how
/// many of the convention's result registers, which `registers` begins, a
/// call to a target returns, or nothing where that is not known: then the
/// call sets every register it writes. A path through a call to a target
/// `never` names does not go on.
pub(crate) fn set_on_every_path(
    blocks: &[Block],
    registers: &[u16],
    taken: usize,
    callee: &mut dyn FnMut(u64) -> Option<usize>,
    never: &mut dyn FnMut(u64) -> bool,
) -> usize {
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    // Where each block stops: at a return, or at a call that never returns,
    // after which nothing of the block runs and none of its successors.
    let stops: Vec<(Option<usize>, bool)> = blocks
        .iter()
        .map(|block| {
            block
                .stmts
                .iter()
                .enumerate()
                .find_map(|(at, stmt)| match stmt {
                    Stmt::Ret { .. } => Some((Some(at), true)),
                    Stmt::Call {
                        target: Some(target),
                        ..
                    } if never(*target) => Some((Some(at), false)),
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
                    .is_some_and(|at| matches!(block.stmts[at], Stmt::Ret { .. }))
        })
        .filter_map(|(index, _)| stops[index].0.map(|at| (index, at)))
        .collect();
    let mut known: FxHashMap<u64, Option<usize>> = FxHashMap::default();
    let mut sets = |stmt: &Stmt, position: usize| match stmt {
        Stmt::Assign {
            value:
                Expr::Apply {
                    op: Operation::Undefined,
                    ..
                },
            ..
        } => false,
        Stmt::Call {
            target: Some(target),
            convention,
            ..
        } if !convention.go_write_barrier() => known
            .entry(*target)
            .or_insert_with(|| callee(*target))
            .is_none_or(|results| position < results),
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
                    && let Some(Stmt::Ret { value, .. }) = blocks[index].stmts.get(at)
                    && !reads_register(value, register)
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

/// Whether a call to `target` never returns.
pub(crate) fn never_returns(program: &Program, target: u64) -> bool {
    crate::analysis::summary::summary(program, target).noreturn
}

fn reads_register(expr: &Expr, register: u16) -> bool {
    let mut read = FxHashSet::default();
    vlk_ir::ir::visit::collect_reads(expr, &mut read);
    read.contains(&register)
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
    let registers: Vec<u16> = convention
        .results()
        .iter()
        .copied()
        .take_while(|register| !convention.float_arguments().contains(register))
        .collect();
    let taken = if convention.go_registers() {
        vlk_loader::loader::go::argument_registers(&program.image, addr)
            .or_else(|| super::super::summary::summary(program, addr).arity)
            .unwrap_or(registers.len())
    } else {
        usize::from(convention.arguments().contains(&RETURN))
    };
    (registers, taken)
}

/// How many integer results a call to `target` leaves in the result
/// registers of its convention: none where it is declared to return nothing
/// or a float, as its declaration, its type's method table or its own code
/// tells. Nothing where none of them does. The second answer is whether
/// the first leaned on a function `active` holds, still being decided.
pub(crate) fn callee_results(
    program: &Program,
    target: u64,
    active: &mut FxHashSet<u64>,
) -> (Option<usize>, bool) {
    let image = &program.image;
    let Some(function) = image.functions.get(&target) else {
        return (None, false);
    };
    let declared = if function
        .sources
        .contains(&vlk_loader::loader::NameSource::Plt)
    {
        function
            .name
            .as_deref()
            .and_then(|name| vlk_prototypes::prototypes::for_image(name, image))
            .map(|prototype| (prototype.ret.clone(), prototype.variadic))
    } else if image.go_code(target) {
        if let Some(results) = super::stated_results(image, target) {
            return (Some(results), false);
        }
        crate::analysis::go_types::runtime(image, target)
            .map(|prototype| (prototype.ret.clone(), prototype.variadic))
    } else {
        vlk_loader::loader::dwarf::function_types(image, target)
            .and_then(|types| types.ret.map(|ret| (ret, types.variadic)))
            .or_else(|| {
                function
                    .name
                    .as_deref()
                    .and_then(vlk_prototypes::prototypes::runtime)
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
    if let Some(known) = program.results_set.lock().expect("result lock").get(&addr) {
        return (*known, false);
    }
    if !active.insert(addr) {
        return (None, true);
    }
    let mut leaned = false;
    let found = super::body(program, addr).and_then(|blocks| {
        let convention = crate::lift::convention_of(&program.image, addr);
        if convention.results().is_empty() {
            return None;
        }
        let (registers, taken) = result_registers(program, addr, convention);
        Some(set_on_every_path(
            &blocks,
            &registers,
            taken,
            &mut |target| {
                let (results, provisional) = callee_results(program, target, active);
                leaned |= provisional;
                results
            },
            &mut |target| never_returns(program, target),
        ))
    });
    active.remove(&addr);
    if !leaned {
        program
            .results_set
            .lock()
            .expect("result lock")
            .insert(addr, found);
    }
    (found, leaned)
}
