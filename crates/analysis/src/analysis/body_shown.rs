//! What the body of each function shows by itself. A body is lifted without what is known of
//! the functions it calls once, all of this is read of it, and the lift need not be kept.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::Arc;

use vlk_ir::ir::visit::{for_each_read, for_each_write};
use vlk_ir::ir::{Block, StmtKind};
use vlk_loader::loader::Image;
use vlk_program::program::{BodyShown, Callees, Program, Summary};
use vlk_types::types::Registers;

pub(super) fn of(program: &Program, addr: u64) -> Option<Arc<BodyShown>> {
    program.facts().bodies.get_or(addr, || {
        let asked = RefCell::new(BTreeSet::new());
        let mut blocks = super::summary::body(program, addr, &|target| {
            asked.borrow_mut().insert(target);
            Summary::default()
        })?;
        let mut shown = shown(program, addr, &blocks);
        super::summary::name_jumps(program, addr, &mut blocks);
        let mut asked = asked.into_inner();
        asked.extend(super::indirect::held_first_by_called(program, &blocks));
        let functions = &program.image().functions;
        asked.retain(|target| {
            *target != addr && functions.contains_key(target) && !shown.callees.contains(*target)
        });
        shown.callees.further = asked.into_iter().collect();
        // Only the body of a function that calls nothing is kept: the others are lifted
        // again once their callees are summarized.
        if shown.callees.itself || !shown.callees.others.is_empty() {
            program.facts().lifts.forget_function(addr);
        }
        Some(Arc::new(shown))
    })
}

/// The same, but none for a linkage stub, whose code tells nothing of the function it leads to.
pub(super) fn of_code(program: &Program, addr: u64) -> Option<Arc<BodyShown>> {
    let function = program.image().functions.get(&addr)?;
    of(program, addr).filter(|_| !function.is_import_stub())
}

/// The same as [`of_code`], of the body as it is before 64-bit values are found in pairs of
/// registers, which asks nothing of the calls of imports.
pub(super) fn of_unpaired_code(program: &Program, addr: u64) -> Option<Arc<BodyShown>> {
    if program.image().functions.get(&addr)?.is_import_stub() {
        return None;
    }
    program.facts().unpaired_bodies.get_or(addr, || {
        let blocks = super::import_arguments::lifted(program, addr)?;
        Some(Arc::new(shown(program, addr, &blocks)))
    })
}

fn shown(program: &Program, addr: u64, blocks: &[Block]) -> BodyShown {
    let image = program.image();
    let mut read = Registers::default();
    let mut written = Registers::default();
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        for_each_read(stmt, |register| read.insert(register));
        for_each_write(stmt, |register| written.insert(register));
    }
    let convention = crate::lift::language_convention(image, addr);
    let returning = super::results::cleared::without_clearing(image, addr, convention, blocks);
    let leaves_second = [false, true].map(|constants| {
        let second = convention.integer_results().get(1);
        second.is_some_and(|second| super::results::leaves(program, &returning, *second, constants))
    });
    let by_blocks = super::results::shown_by(image, blocks);
    BodyShown {
        // Of a zero that may only clear the register, the callers tell.
        returns_value: by_blocks.returns_value
            && !super::results::cleared::clears_first(image, addr, convention, blocks),
        callees: callees(image, addr, blocks),
        read,
        written,
        first: super::results::left_alone::entered_first(image, addr, blocks),
        leaves_second,
        floats: super::results::registers::floats_shown(image, addr, blocks, written),
        untouched: super::results::kept::untouched(image, addr, blocks),
        read_over_calls: super::results::kept::read_over_calls(image, addr, blocks),
        written_for: super::import_arguments::written_for(program, addr, blocks),
        after_calls: super::float_result::after_calls(image, blocks),
        vectors: super::wide_values::uses_vectors(program, blocks),
        ..by_blocks
    }
}

fn callees(image: &Image, addr: u64, blocks: &[Block]) -> Callees {
    let targets = blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Call(call) => call.target,
            _ => None,
        });
    let (mut others, mut interior): (Vec<u64>, Vec<u64>) =
        targets.partition(|target| image.functions.contains_key(target));
    others.sort_unstable();
    others.dedup();
    interior.sort_unstable();
    interior.dedup();
    let itself = others.contains(&addr);
    others.retain(|target| *target != addr);
    Callees {
        others: others.into(),
        itself,
        interior: interior.into(),
        imports: (blocks.iter().flat_map(|block| &block.stmts)).any(|stmt| {
            (stmt.call()).is_some_and(|call| call.target.is_none())
                && crate::lift::called(image, stmt).is_some()
        }),
        further: Box::default(),
    }
}
