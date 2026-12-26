//! The code of a function as lifted, with its calls completed by what the analysis knows of the
//! functions they reach.

use std::sync::Arc;

use rustc_hash::FxHashSet;

use vlk_base::error::LiftError;
use vlk_base::target::Isa;
use vlk_ir::ir::Block;
use vlk_program::program::{Program, Summary};

use super::{composites, word_calls};
use crate::lift::{
    Summaries, call_summary, called, clobber_wide_registers, drop_stack_probes, lift_unpaired,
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
    if extra_targets.is_empty() {
        return lift_shared(program, addr, size, summaries).map(Arc::unwrap_or_clone);
    }
    lift_with(program, addr, size, extra_targets, summaries)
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
                        word_calls::split_call(program, addr, target, stmt)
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
            clobber_wide_registers(&mut blocks);
        }
        blocks
    })
}
