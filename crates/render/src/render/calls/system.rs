//! What an instruction that calls the system leaves in registers, made from what the
//! library function `syscall` returns: -1, with the error in `errno`, where it failed.

use crate::render::support::guarded;
use crate::render::unit::Definition;
use vlk_analysis::analysis::pointer_results;
use vlk_ir::ir::{Call, CallOutput, Stmt, StmtKind};
use vlk_types::types::Convention;

const RESULT: &str = "vlk_syscall_result";
const RESULTS: &str = "vlk_syscall_results";

fn convention(call: &Stmt) -> Option<Convention> {
    match &call.kind {
        StmtKind::Call(Call { convention, .. }) if convention.is_system_call() => Some(*convention),
        _ => None,
    }
}

/// Whether the call says in a register of its own that it failed, and leaves the error
/// number as it is. Elsewhere the result is the error number negated.
pub(super) fn flags_failure(call: &Stmt) -> bool {
    matches!(
        convention(call),
        Some(
            Convention::SyscallMips
                | Convention::SyscallMips64
                | Convention::SyscallPowerPc
                | Convention::SyscallPowerPc64
        )
    )
}

/// The function that gives what the instruction leaves.
pub(super) fn helper(call: &Stmt) -> Option<&'static str> {
    convention(call)?;
    Some(if flags_failure(call) { RESULTS } else { RESULT })
}

/// The member that holds `output` in the structure the call returns.
pub(super) fn position(call: &Stmt, output: &CallOutput) -> Option<usize> {
    if !flags_failure(call) {
        return pointer_results::position(call, output);
    }
    match convention(call)?.results() {
        [value, ..] if *value == output.register => Some(0),
        [.., failed] if *failed == output.register => Some(1),
        _ => None,
    }
}

/// The number of values in the structure that function `name` returns.
pub(in crate::render) fn structure(named: impl Fn(&str) -> bool) -> Option<usize> {
    named(RESULTS).then_some(2)
}

/// The definitions of the functions among these that the output has `named`.
pub(in crate::render) fn definitions(named: impl Fn(&str) -> bool) -> Vec<Definition> {
    let bodies = [
        (
            RESULT,
            "static inline long vlk_syscall_result(long result) {
    return result == -1 ? -(long)errno : result;
}
",
        ),
        (
            RESULTS,
            "static inline struct vlk_results2 vlk_syscall_results(long result) {
    struct vlk_results2 results = { result == -1 ? errno : result, result == -1 };
    return results;
}
",
        ),
    ];
    let mut defined: Vec<Definition> = bodies
        .into_iter()
        .filter(|(name, _)| named(name))
        .map(|(name, body)| Definition::helper(guarded(name, body).trim_end()))
        .collect();
    if !defined.is_empty() {
        defined.push(Definition::include("errno.h"));
    }
    defined
}
