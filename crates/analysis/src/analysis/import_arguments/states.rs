//! What the calls in a function have in the argument registers. Most functions are asked of one
//! they call alone; those asked of another too are read once more, for all they call.

use std::sync::Arc;

use vlk_ir::ir::Stmt;
use vlk_program::program::{CallState, CallStates, Program};

use super::{
    Register, argument_registers, declared_named, given, lifted, reads_of, register_calls, sites_of,
};

/// That of the function at `caller` for its calls of `callees` at least, or none where it has no
/// body. Pairs of registers are inferred from what this finds without `paired`.
pub(super) fn of(
    program: &Program,
    caller: u64,
    callees: &[u64],
    paired: bool,
) -> Option<Arc<CallStates>> {
    let kept = &program.facts().lifts.call_states;
    let known = kept.get((caller, paired));
    let only = match (known, callees) {
        (Some(None), _) => return None,
        (Some(Some(states)), _) if states.only.is_none_or(|only| *callees == [only]) => {
            return Some(states);
        }
        (None, [callee]) => Some(*callee),
        _ => None,
    };
    let states = found(program, caller, only, paired).map(Arc::new);
    kept.insert((caller, paired), states.clone());
    states
}

fn found(program: &Program, caller: u64, only: Option<u64>, paired: bool) -> Option<CallStates> {
    let image = program.image();
    let blocks = lifted(program, caller)?;
    let convention = crate::lift::convention_of(program, caller);
    let through = register_calls(program, caller, &blocks);
    let called = |target| match only {
        Some(only) => target == only,
        None => image.functions.contains_key(&target) || image.imports.contains_key(&target),
    };
    let leaves = |stmt: &Stmt| given::left(program, stmt);
    let variadic = || declared_named(program, caller).is_some();
    let mut sites = sites_of(
        image, &blocks, convention, &called, &through, &leaves, &variadic,
    );
    if sites.is_empty() {
        return Some(CallStates {
            only,
            ..CallStates::default()
        });
    }
    sites.sort_by_key(|site| site.target);
    let results = given::Results::of(program, convention, &blocks);
    let calls = sites.iter().map(|site| CallState {
        target: site.target,
        results: results.at(site, !paired),
    });
    let calls = calls.collect();
    let states = sites
        .iter()
        .flat_map(|site| site.integers.iter().chain(&site.floats));
    let states: Box<[Register]> = states.copied().collect();
    let parameters = if states.contains(&Register::Entered) {
        let read = reads_of(program, caller, &blocks);
        let registers = argument_registers(image, convention).into_iter();
        registers
            .filter(|register| read.parameters.contains(register))
            .collect()
    } else {
        Default::default()
    };
    Some(CallStates {
        only,
        calls,
        states,
        parameters,
    })
}
