//! The code of a function as lifted, with its calls completed by what the analysis knows of the
//! functions they reach.

use std::cell::RefCell;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::Block;
use vlk_program::program::{Answers, Program, Summary};

use super::{composites, word_calls};
use crate::lift::{
    self, Summaries, call_summary, called, clobber_wide_registers, drop_stack_probes,
};

/// `extra_targets` adds block starts the branches alone do not show, such as jump-table
/// cases.
pub fn lift(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
) -> Result<Vec<Block>, LiftError> {
    lift_knowing(program, addr, size, extra_targets, &|target| {
        super::summary(program, target)
    })
}

/// `lift` with what `summaries` tells of the callees.
pub(super) fn lift_knowing(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    lift_shared_with_targets(program, addr, size, extra_targets, summaries)
        .map(Arc::unwrap_or_clone)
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
    let (blocks, answers) = answered(isa, summaries, |summaries| {
        lift_with(program, addr, size, extra_targets, summaries)
    });
    let blocks = blocks.map(|mut blocks| {
        for block in &mut blocks {
            block.stmts.shrink_to_fit();
        }
        blocks.shrink_to_fit();
        Arc::new(blocks)
    });
    let lifts = &program.facts().lifts;
    lifts.record(addr, size, extra_targets, answers, blocks)
}

/// Whether the code of the function at `addr` repeats, by what is known of its callees.
pub fn repeats(program: &Program, addr: u64, size: u64) -> bool {
    program.facts().loops.get_or(addr, || {
        let summaries = |callee| super::summary(program, callee);
        lift_with(program, addr, size, &FxHashSet::default(), &summaries)
            .is_ok_and(|blocks| holds_loop(&blocks))
    })
}

/// Remembers the answer of [`repeats`] from the same lift, made for something else.
pub(super) fn note_repeats(program: &Program, addr: u64, blocks: &[Block]) {
    program.facts().loops.get_or(addr, || holds_loop(blocks));
}

fn holds_loop(blocks: &[Block]) -> bool {
    let cfg = vlk_ir::ir::cfg::Cfg::normal(blocks);
    cfg.loops().iter().any(Option::is_some)
}

/// What `lift` finds with `summaries`, and what each callee answered it.
pub(super) fn answered<T>(
    isa: Isa,
    summaries: Summaries<'_>,
    lift: impl FnOnce(Summaries<'_>) -> T,
) -> (T, Answers) {
    let answers = RefCell::new(FxHashMap::default());
    let found = lift(&|target| {
        let summary = summaries(target);
        let mut answers = answers.borrow_mut();
        answers
            .entry(target)
            .or_insert_with(|| call_summary(isa, summary.clone()));
        summary
    });
    (found, answers.into_inner().into_iter().collect())
}

pub fn lift_with(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    let mut blocks = lift_unpaired(program, addr, size, extra_targets, summaries)?;
    complete_calls(program, addr, &mut blocks, summaries);
    super::stack_protector::forget_compared(program.image(), addr, &mut blocks);
    Ok(blocks)
}

/// The code of a function before its calls are completed. Only where 64-bit values are in pairs
/// of registers do questions begin from it, and share it here; others share the completed code.
pub(super) fn lift_unpaired(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    let isa = program.image().isa;
    let lift = |summaries: Summaries<'_>| {
        lift::lift_unpaired(program, addr, size, extra_targets, summaries)
    };
    if !vlk_arch::arch::register_pairs(isa) {
        return lift(summaries);
    }
    let packed = &program.facts().lifts.packed;
    let unknown = |callee| call_summary(isa, summaries(callee)) == Summary::default();
    if let Some(blocks) = packed.find(addr, size, extra_targets, unknown) {
        return Ok(blocks);
    }
    let (blocks, answers) = answered(isa, summaries, lift);
    if let Ok(blocks) = &blocks {
        packed.keep(addr, size, extra_targets, &answers, blocks);
    }
    blocks
}

/// The code of a function with its calls completed by what is known without looking at the
/// code of other functions, which the words of 64-bit values are not.
pub(super) fn lift_alone(
    program: &Program,
    addr: u64,
    size: u64,
    extra_targets: &FxHashSet<u64>,
    summaries: Summaries<'_>,
) -> Result<Vec<Block>, LiftError> {
    if !vlk_arch::arch::register_pairs(program.image().isa) {
        return lift_with(program, addr, size, extra_targets, summaries);
    }
    let mut blocks = lift_unpaired(program, addr, size, extra_targets, summaries)?;
    drop_stack_probes(&mut blocks, program);
    super::stack_protector::forget_compared(program.image(), addr, &mut blocks);
    Ok(blocks)
}

/// Completes the calls in `blocks`, the code of the function at `addr`, by what is known of
/// the functions they reach.
pub(super) fn complete_calls(
    program: &Program,
    addr: u64,
    blocks: &mut [Block],
    summaries: Summaries<'_>,
) {
    let image = program.image();
    if vlk_arch::arch::register_pairs(image.isa) {
        for block in &mut *blocks {
            block.stmts = std::mem::take(&mut block.stmts)
                .into_iter()
                .flat_map(|stmt| {
                    let target = called(image, &stmt);
                    word_calls::split_call(program, addr, target, stmt)
                })
                .collect();
        }
    } else {
        for stmt in blocks.iter_mut().flat_map(|block| &mut block.stmts) {
            composites::call(program, stmt, summaries);
        }
    }
    drop_stack_probes(blocks, program);
    if image.isa == Isa::X86_64 {
        clobber_wide_registers(blocks);
    }
}
