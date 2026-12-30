//! The arguments a function returns as it got them, past its first integer result. Its code
//! does not touch their registers, so only its callers tell them from registers it leaves
//! alone.

use std::borrow::Cow;
use std::cell::LazyCell;
use std::collections::BTreeSet;
use std::sync::Arc;
use vlk_arch::arch::{RETURN, RegisterIndex};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::visit::{for_each_read, for_each_write, low_word, statement_writes_register};
use vlk_ir::ir::{Block, Expr, Operation, Stmt, StmtKind, is_temp};
use vlk_loader::loader::Image;
use vlk_program::program::{BodyShown, Program, ResultUse, ReturnedArguments};
use vlk_types::types::{Convention, Registers};

use super::super::body_shown;
use super::super::import_arguments::{
    Passed, frame_registers, passed_in, stores_to_frame, undeclared,
};
use super::super::signature::stored_whole;
use super::registers::{followed_registers, precision_read};
use crate::lift::transfers::callers;

/// The registers that pass arguments or return values, where a function may return an
/// argument as it got it.
fn watched(image: &Image, addr: u64) -> Registers {
    let convention = crate::lift::language_convention(image, addr);
    if convention.go_registers() || !convention.several_values() {
        return Registers::default();
    }
    let results = followed_registers(convention).into_iter();
    results
        .chain(convention.arguments().iter().copied())
        .collect()
}

/// The registers of arguments and results that some return of `blocks`, the code of the
/// function at `addr`, finds as they were on entry, those it moves back among them.
pub(in crate::analysis) fn untouched(image: &Image, addr: u64, blocks: &[Block]) -> Registers {
    let all = watched(image, addr);
    let mut found = Registers::default();
    if all.is_empty() || blocks.is_empty() {
        return found;
    }
    let successors = LazyCell::new(|| vlk_ir::ir::cfg::Cfg::normal(blocks).successors);
    let forget = |pending: &mut Registers, stmt: &Stmt| {
        for_each_write(stmt, |register| pending.remove(register));
    };
    at_returns(blocks, &successors, all, forget, |held| {
        found = found.union(held);
    });
    let results = followed_registers_of(image, addr);
    let mut restored = Registers::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        if let Some((to, _)) = moved(stmt)
            && all.contains(to)
            && results.contains(to)
            && !found.contains(to)
        {
            restored.insert(to);
        }
    }
    for register in restored.iter() {
        let follow = |holders: &mut Registers, stmt: &Stmt| {
            let to = moved(stmt).filter(|(_, from)| holders.contains(*from));
            forget(holders, stmt);
            if let Some((to, _)) = to {
                holders.insert(to);
            }
        };
        at_returns(
            blocks,
            &successors,
            Registers::of(&[register]),
            follow,
            |held| {
                if held.contains(register) {
                    found.insert(register);
                }
            },
        );
    }
    found
}

/// Whether an instruction that does nothing else puts a value in the return register that a
/// return of `blocks` finds there. A constant may only clear it, and a load of several
/// registers may only free their stack.
pub(super) fn sets_result(blocks: &[Block]) -> bool {
    let sets = |block: &Block, stmt: &Stmt| {
        let StmtKind::Assign { dest, value } = &stmt.kind else {
            return false;
        };
        let nothing = matches!(
            low_word(value),
            Expr::Const(..)
                | Expr::Reg { index: RETURN, .. }
                | Expr::Apply {
                    op: Operation::Undefined,
                    ..
                }
        );
        let besides = |other: &Stmt| {
            other.at == stmt.at
                && matches!(&other.kind, StmtKind::Assign { dest, .. }
                    if dest.index != RETURN && !is_temp(dest.index))
        };
        dest.index == RETURN && !nothing && !block.stmts.iter().any(besides)
    };
    // What follows a function up to the next one may be data that reads as code.
    let mut found = false;
    let mut seen = FxHashSet::default();
    let mut work = vec![(0, false)];
    let successors = LazyCell::new(|| vlk_ir::ir::cfg::Cfg::normal(blocks).successors);
    while let Some((index, mut set)) = work.pop() {
        if found || index >= blocks.len() || !seen.insert((index, set)) {
            continue;
        }
        for stmt in &blocks[index].stmts {
            if matches!(stmt.kind, StmtKind::Ret { .. }) {
                found |= set;
            } else if statement_writes_register(stmt, RETURN) {
                set = sets(&blocks[index], stmt);
            }
        }
        work.extend(successors[index].iter().map(|next| (*next, set)));
    }
    found
}

/// The registers `stmt` moves a whole value to and from.
fn moved(stmt: &Stmt) -> Option<(RegisterIndex, RegisterIndex)> {
    match &stmt.kind {
        StmtKind::Assign {
            dest,
            value: Expr::Reg { index, width: 64 },
        } => Some((dest.index, *index)),
        _ => None,
    }
}

/// Gives `see` what is left of `start`, some registers on entry, at the returns of `blocks`,
/// where `step` takes from them what a statement changes. A call leaves none.
fn at_returns(
    blocks: &[Block],
    successors: &vlk_ir::ir::cfg::Lists<usize>,
    start: Registers,
    step: impl Fn(&mut Registers, &Stmt),
    mut see: impl FnMut(Registers),
) {
    let mut reached: FxHashMap<usize, Registers> = FxHashMap::default();
    let mut work = vec![(0, start)];
    while let Some((index, mut pending)) = work.pop() {
        for stmt in &blocks[index].stmts {
            match &stmt.kind {
                StmtKind::Ret { .. } => {
                    see(pending);
                    pending = Registers::default();
                }
                StmtKind::Call(_) | StmtKind::Unsupported { .. } => pending = Registers::default(),
                _ => step(&mut pending, stmt),
            }
            if pending.is_empty() {
                break;
            }
        }
        if pending.is_empty() {
            continue;
        }
        for &next in &successors[index] {
            let seen = reached.entry(next).or_default();
            let fresh = pending.difference(*seen);
            if !fresh.is_empty() {
                *seen = seen.union(fresh);
                work.push((next, fresh));
            }
        }
    }
}

/// The argument registers no result comes back in that `blocks`, the code of the function at
/// `addr`, read after a call before anything else is there, each with the function called.
pub(in crate::analysis) fn read_over_calls(
    image: &Image,
    addr: u64,
    blocks: &[Block],
) -> Box<[(u64, RegisterIndex)]> {
    let mut found = BTreeSet::new();
    let results = followed_registers_of(image, addr);
    let all = watched(image, addr).difference(results);
    if all.is_empty() {
        return Box::default();
    }
    for block in blocks {
        let mut called = 0;
        let mut open = Registers::default();
        for stmt in &block.stmts {
            if let StmtKind::Call(call) = &stmt.kind {
                let target = call.target.filter(|_| call.through.is_none());
                let known = target.filter(|target| image.functions.contains_key(target));
                called = known.unwrap_or(0);
                open = known.map_or_else(Registers::default, |_| all);
                continue;
            }
            if open.is_empty() {
                continue;
            }
            let mut read = false;
            for_each_read(stmt, |register| read |= open.contains(register));
            if read {
                let used = values_used(stmt);
                let used = used.iter().filter(|register| open.contains(**register));
                found.extend(used.map(|register| (called, *register)));
            }
            for_each_write(stmt, |register| open.remove(register));
        }
    }
    found.into_iter().collect()
}

fn followed_registers_of(image: &Image, addr: u64) -> Registers {
    followed_registers(crate::lift::language_convention(image, addr))
        .into_iter()
        .collect()
}

/// The registers whose values `stmt` uses, other than to keep a part of the one it writes.
pub(in crate::analysis) fn values_used(stmt: &Stmt) -> FxHashSet<RegisterIndex> {
    let mut used = FxHashSet::default();
    match &stmt.kind {
        StmtKind::Assign { dest, value } => {
            let source = super::super::signature::assigned_source(value, dest.index);
            super::value_reads(source, &mut used);
        }
        _ => {
            for operand in stmt.operands() {
                super::value_reads(operand, &mut used);
            }
        }
    }
    used
}

/// Whether the compiler of the program keeps a value in a register that passes arguments over
/// a call of a function it knows to leave it alone. What a caller reads after a call is then
/// no sign of a result.
fn values_stay_over_calls(program: &Program) -> bool {
    // One thread looks: it would wait for itself if it took up work that asks for this too.
    *program.facts().values_stay_over_calls.get_or_init(|| {
        program.image().functions.keys().any(|&addr| {
            let shown = body_shown::of_code(program, addr);
            shown.is_some_and(|shown| {
                let mut read = shown.read_over_calls.iter();
                read.any(|(callee, register)| {
                    let callee = body_shown::of_code(program, *callee);
                    callee.is_some_and(|callee| callee.untouched.contains(*register))
                })
            })
        })
    })
}

/// The results past the first integer one in which the function at `addr` returns an argument
/// as it got it: its callers pass something there and use it after the call.
pub(crate) fn returned_arguments(program: &Program, addr: u64) -> ReturnedArguments {
    let image = program.image();
    let convention = crate::lift::language_convention(image, addr);
    if convention.go_registers() || !convention.several_values() {
        return Arc::default();
    }
    program.facts().returned_arguments.get_or(addr, || {
        if undeclared(image, addr) || super::declared(image, addr) {
            return Arc::default();
        }
        let Some(shown) = body_shown::of_code(program, addr) else {
            return Arc::default();
        };
        let mut returned = candidates(convention, &shown);
        returned.retain(|(at, register)| {
            used_by_callers(program, addr, *at)
                && passed_by_callers(program, addr, (*at, *register), &shown)
        });
        let second = convention.integer_results().get(1).copied();
        returned.retain(|(_, register)| {
            Some(*register) != second
                || !shown.written.contains(*register)
                || super::body(program, addr).is_some_and(|blocks| !leaves_used(&blocks, *register))
        });
        if returned.is_empty() || values_stay_over_calls(program) {
            return Arc::default();
        }
        let result = |(_, register): (usize, RegisterIndex)| {
            let float = convention.float_results().contains(&register);
            let read = float.then(|| precision_read(program, addr, register));
            (register, read.flatten())
        };
        returned.into_iter().map(result).collect()
    })
}

/// Whether some return of `blocks` finds in `register` a value that the code has set and then
/// used: what it worked with, and no result.
fn leaves_used(blocks: &[Block], register: RegisterIndex) -> bool {
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum Held {
        Entered,
        Set,
        Used,
    }
    let successors = vlk_ir::ir::cfg::Cfg::normal(blocks).successors;
    let mut seen = FxHashSet::default();
    let mut work = vec![(0, Held::Entered)];
    while let Some((index, mut held)) = work.pop() {
        if !seen.insert((index, held)) {
            continue;
        }
        for stmt in &blocks[index].stmts {
            if matches!(stmt.kind, StmtKind::Ret { .. }) {
                if held == Held::Used {
                    return true;
                }
                break;
            }
            if held == Held::Set && values_used(stmt).contains(&register) {
                held = Held::Used;
            }
            for_each_write(stmt, |written| {
                if written == register {
                    held = Held::Set;
                }
            });
        }
        work.extend(successors[index].iter().map(|next| (*next, held)));
    }
    false
}

/// The registers of [`returned_arguments`].
pub(crate) fn registers(program: &Program, addr: u64) -> Registers {
    let returned = returned_arguments(program, addr);
    returned.iter().map(|(register, _)| *register).collect()
}

/// The registers a function may return an argument in, each with its place among those a
/// [`ResultUse`] tells of. Without a first integer there is no second.
fn candidates(convention: Convention, shown: &BodyShown) -> Vec<(usize, RegisterIndex)> {
    let arguments = convention.arguments();
    let floats = convention.float_arguments();
    let first = arguments.contains(&RETURN) || !shown.untouched.contains(RETURN);
    let second = convention.several_results() && first;
    let registers = followed_registers(convention);
    let further = registers.len() - 1;
    (registers.into_iter().take(further).enumerate())
        .filter(|(_, register)| {
            shown.untouched.contains(*register)
                && (floats.contains(register) || second && arguments.contains(register))
        })
        .collect()
}

/// Whether a caller of the function at `addr`, or of one that returns all that this leaves,
/// reads what it leaves in the register at the place `at` or hands it to a function that does.
/// A float that one uses counts with every float before it.
fn used_by_callers(program: &Program, addr: u64, at: usize) -> bool {
    let image = program.image();
    let convention = crate::lift::language_convention(image, addr);
    let registers = followed_registers(convention);
    let first = registers.len() - 1;
    let float = convention.float_results().contains(&registers[at]);
    let places = if float { at..first } else { at..at + 1 };
    let used = (1u32 << places.end) - (1 << at);
    let mut seen = FxHashSet::from_iter([addr]);
    let mut pending = vec![addr];
    while let Some(callee) = pending.pop() {
        for (caller, uses) in super::uses_by_callers(program, callee) {
            let mut handed = uses.handed.iter();
            if uses.read & used != 0
                && (!float || reads_float(program, caller, callee, &registers[places.clone()]))
                || handed.any(|(to, _, handed)| {
                    let mut places = places.clone();
                    places.any(|at| handed >> at & 1 != 0 && takes(program, *to, registers[at]))
                })
            {
                return true;
            }
            // One that makes the first result itself may leave the others unset.
            if uses.returned & used != 0
                && uses.returned >> first & 1 != 0
                && !super::declared(image, caller)
                && seen.insert(caller)
            {
                pending.push(caller);
            }
        }
    }
    false
}

/// Whether the function at `caller` reads one of the float `registers` after a call of `callee`
/// as a float.
fn reads_float(program: &Program, caller: u64, callee: u64, registers: &[RegisterIndex]) -> bool {
    let image = program.image();
    let Some(blocks) = super::body(program, caller) else {
        return false;
    };
    let blocks = without(&blocks, |stmts, at| stores_whole(stmts, at, registers));
    let successors = vlk_ir::ir::cfg::Cfg::normal(&blocks).successors;
    let mut uses = ResultUse::default();
    for (index, block) in blocks.iter().enumerate() {
        for (at, stmt) in block.stmts.iter().enumerate() {
            if crate::lift::called(image, stmt) == Some(callee) {
                super::follow(
                    image,
                    &blocks,
                    &successors,
                    (index, at + 1),
                    registers,
                    &mut uses,
                );
            }
        }
    }
    uses.read != 0
}

/// Whether the function at `addr` reads `register` as it is on entry, other than to store it in
/// its frame, where a variadic function saves all that may be arguments.
pub(crate) fn takes(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    let shown = body_shown::of_code(program, addr);
    if !shown.is_some_and(|shown| shown.read.contains(register)) {
        return false;
    }
    program.facts().takes.get_or((addr, register), || {
        let image = program.image();
        let Some(blocks) = super::body(program, addr) else {
            return false;
        };
        let frame = frame_registers(&blocks, image.isa);
        let blocks = without(&blocks, |stmts, at| {
            stores_to_frame(&stmts[at], register, &frame) || stores_whole(stmts, at, &[register])
        });
        let successors = vlk_ir::ir::cfg::Cfg::normal(&blocks).successors;
        let mut uses = ResultUse::default();
        super::follow(image, &blocks, &successors, (0, 0), &[register], &mut uses);
        uses.read != 0
    })
}

/// Whether the statement at `at` is of an instruction that stores both halves of one of the
/// vector `registers`: that may be a value the source leaves unset, and a float has one half.
fn stores_whole(stmts: &[Stmt], at: usize, registers: &[RegisterIndex]) -> bool {
    matches!(stmts[at].kind, StmtKind::Store { .. })
        && (registers.iter()).any(|low| stored_whole(stmts, at, &[*low]))
}

/// `blocks` without the statements for which `dropped` holds, by their place in a block.
fn without(blocks: &[Block], dropped: impl Fn(&[Stmt], usize) -> bool) -> Cow<'_, [Block]> {
    let all_kept = |block: &Block| !(0..block.stmts.len()).any(|at| dropped(&block.stmts, at));
    if blocks.iter().all(all_kept) {
        return Cow::Borrowed(blocks);
    }
    let left = |block: &Block| Block {
        start: block.start,
        stmts: (0..block.stmts.len())
            .filter(|at| !dropped(&block.stmts, *at))
            .map(|at| block.stmts[at].clone())
            .collect(),
    };
    Cow::Owned(blocks.iter().map(left).collect())
}

/// Whether the calls of the function at `addr` pass an argument in `register`, at the place
/// `at`. Where one finds there what other calls left, this has to be a result of each; and
/// where the function itself sets the register on some path, each call has to set it.
fn passed_by_callers(
    program: &Program,
    addr: u64,
    (at, register): (usize, RegisterIndex),
    shown: &BodyShown,
) -> bool {
    let results_of_others = |caller| {
        let shown = body_shown::of_code(program, caller);
        let results = shown.iter().flat_map(|shown| shown.further_results.iter());
        let mut left = results
            .filter(|(_, uses)| {
                let mut handed = uses.handed.iter();
                handed.any(|(to, _, handed)| *to == addr && handed >> at & 1 != 0)
            })
            .peekable();
        left.peek().is_some() && left.all(|(callee, _)| may_return(program, *callee, register))
    };
    let itself = shown.callees.itself.then_some(addr);
    let callers = callers(program, addr);
    callers.iter().copied().chain(itself).all(|caller| {
        match passed_in(program, caller, addr, register) {
            Passed::Argument => true,
            Passed::Unknown => !shown.written.contains(register),
            Passed::Left => results_of_others(caller),
            Passed::Nothing => false,
        }
    })
}

/// Whether the function at `addr` may return a value in `register`, past its first result.
fn may_return(program: &Program, addr: u64, register: RegisterIndex) -> bool {
    let image = program.image();
    undeclared(image, addr)
        || body_shown::of_code(program, addr).is_some_and(|shown| {
            let convention = crate::lift::language_convention(image, addr);
            let second = convention.integer_results().get(1) == Some(&register);
            shown.untouched.contains(register)
                || second && shown.leaves_second.contains(&true)
                || !second && shown.floats.registers().next().is_some()
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Isa;
    use vlk_loader::loader::Function;

    /// The registers in which the first function of x86-64 `code`, which has others at
    /// `starts`, returns arguments.
    fn returned(code: &[u8], starts: &[u64]) -> Vec<RegisterIndex> {
        let mut image = Image::from_code(Isa::X86_64, 0, code.to_vec());
        let ends = starts.iter().skip(1).copied().chain([code.len() as u64]);
        for (&addr, end) in starts.iter().zip(ends) {
            let function = Function {
                addr,
                size: Some(end - addr),
                size_estimated: false,
                name: None,
                aliases: Vec::new(),
                library: None,
                sources: Vec::new(),
            };
            image.functions.insert(addr, function);
        }
        let returned = registers(&Program::new(image), 0);
        returned.iter().collect()
    }

    // lea rax, [rdi + rsi]; ret
    const SUM: [u8; 5] = [0x48, 0x8d, 0x04, 0x37, 0xc3];
    // push rax; inc rdx; call 0; add rax, rdx; pop rcx; ret
    const READS: [u8; 14] = [
        0x50, 0x48, 0xff, 0xc2, 0xe8, 0xf2, 0xff, 0xff, 0xff, 0x48, 0x01, 0xd0, 0x59, 0xc3,
    ];

    #[test]
    fn an_argument_the_callers_read_back_is_returned() {
        assert_eq!(returned(&[&SUM[..], &READS].concat(), &[0, 5]), [2]);
        assert!(returned(&SUM, &[0]).is_empty());
        // push rax; inc rdx; call 0; pop rcx; ret: nothing reads it
        let ignores = [&READS[..9], &READS[12..]].concat();
        assert!(returned(&[&SUM[..], &ignores].concat(), &[0, 5]).is_empty());
    }

    #[test]
    fn a_register_another_call_left_is_no_argument() {
        // push rax; call [rdi]; call 0; add rax, rdx; pop rcx; ret
        let after_another = [
            0x50, 0xff, 0x17, 0xe8, 0xf3, 0xff, 0xff, 0xff, 0x48, 0x01, 0xd0, 0x59, 0xc3,
        ];
        assert!(returned(&[&SUM[..], &after_another].concat(), &[0, 5]).is_empty());
    }

    #[test]
    fn a_register_the_code_works_with_on_another_path_is_no_result() {
        // test rdi, rdi; je 13; mov rdx, [rdi]; lea rax, [rdx + 1]; ret; xor eax, eax; ret
        let works = [
            0x48, 0x85, 0xff, 0x74, 8, 0x48, 0x8b, 0x17, 0x48, 0x8d, 0x42, 1, 0xc3, 0x31, 0xc0,
            0xc3,
        ];
        let mut reads = READS;
        reads[5] = 0xe7;
        assert!(returned(&[&works[..], &reads].concat(), &[0, 16]).is_empty());
        // The same with mov eax, 1 in place of the lea: what it loads is for the return alone.
        let mut sets = works.to_vec();
        sets.splice(8..12, [0xb8, 1, 0, 0, 0]);
        sets[4] = 9;
        reads[5] = 0xe6;
        assert_eq!(returned(&[&sets[..], &reads].concat(), &[0, 17]), [2]);
    }

    #[test]
    fn values_kept_over_calls_are_no_results() {
        // push rax; mov ecx, 7; call 0; add rax, rcx; pop rcx; ret
        let keeps = [
            0x50, 0xb9, 7, 0, 0, 0, 0xe8, 0xe2, 0xff, 0xff, 0xff, 0x48, 0x01, 0xc8, 0x59, 0xc3,
        ];
        assert!(returned(&[&SUM[..], &READS, &keeps].concat(), &[0, 5, 19]).is_empty());
    }
}
