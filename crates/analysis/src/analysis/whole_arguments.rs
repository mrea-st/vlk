//! Which calls need the upper half of an argument: those of a function that reads it, or
//! that hands it on to one that does. What a function only returns, and what it passes to
//! code nothing is known of, tells nothing.

use std::sync::Arc;

use rustc_hash::FxHashSet;

use vlk_ir::ir::Stmt;
use vlk_program::program::{Program, WholeArguments};

use super::{calls, summary};

/// Whether the callee of `call` needs more than the low 32 bits of the argument at
/// `position`.
pub(super) fn needed(program: &Program, call: &Stmt, position: usize) -> bool {
    declared(program, call, position).unwrap_or_else(|| {
        let target = call.call().filter(|call| call.through.is_none());
        target
            .and_then(|call| call.target)
            .is_some_and(|target| reads(program, target, position))
    })
}

fn declared(program: &Program, call: &Stmt, position: usize) -> Option<bool> {
    let image = program.image();
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    let prototype = vlk_prototypes::prototypes::called(image, call)?;
    let types = super::typing::passed_types(image, call, prototype);
    let ty = types.get(position)?;
    Some(ty.is_pointer() || ty.integer_in(model).is_some_and(|(bits, _)| bits > 32))
}

fn reads(program: &Program, target: u64, position: usize) -> bool {
    let mut seen = FxHashSet::default();
    let mut pending = vec![(target, position)];
    while let Some((function, position)) = pending.pop() {
        if !seen.insert((function, position)) {
            continue;
        }
        let pointers = summary::parameter_kinds(program, function).pointers;
        if position < 32 && pointers >> position & 1 != 0 {
            return true;
        }
        let summary = summary::summary(program, function);
        if !calls::wide_parameters(program, function, &summary).contains(&position) {
            continue;
        }
        let arguments = program
            .facts()
            .whole_arguments
            .get_or(function, || Arc::new(of(program, function)));
        if arguments.read.contains(&position) {
            return true;
        }
        let handed = arguments.handed.iter();
        pending.extend(
            handed
                .filter(|(from, ..)| *from == position)
                .map(|(_, callee, to)| (*callee, *to)),
        );
    }
    false
}

fn of(program: &Program, addr: u64) -> WholeArguments {
    let lookup = |callee| summary::summary(program, callee);
    let Some(ir) = summary::with_calls(program, addr, &lookup) else {
        return WholeArguments::default();
    };
    // Go stores each value in its own width.
    let spills = !program.image().go_code(addr);
    let declared = |call: &Stmt, position| declared(program, call, position);
    let Some(demands) = crate::ssa::own_demands(ir, spills, &declared) else {
        return WholeArguments::default();
    };
    let registers = crate::lift::convention_of(program, addr).arguments();
    let position = |register| registers.iter().position(|argument| *argument == register);
    WholeArguments {
        read: demands
            .entry
            .iter()
            .filter(|(_, bits)| **bits >> 32 != 0)
            .filter_map(|(register, _)| position(*register))
            .collect(),
        handed: demands
            .handed
            .iter()
            .filter_map(|(register, callee, to)| Some((position(*register)?, *callee, *to)))
            .collect(),
    }
}

#[cfg(test)]
mod tests;
