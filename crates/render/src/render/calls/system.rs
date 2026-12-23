//! What an instruction that calls the system leaves in registers, made from what the
//! library function `syscall` returns: -1, with the error in `errno`, where it failed.

use crate::render::support::guarded;
use crate::render::unit::Definition;
use vlk_ir::ir::{Call, ResultRegister, Stmt, StmtKind};
use vlk_types::types::Convention;

const RESULT: &str = "vlk_syscall_result";
pub(in crate::render) const RESULTS: &str = "vlk_syscall_results";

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

/// The value and whether the call failed, where it says that in a register of its own.
pub(super) fn flagged_results(call: &Stmt) -> Option<Vec<ResultRegister>> {
    match convention(call).filter(|_| flags_failure(call))?.results() {
        [value, .., failed] => Some(ResultRegister::integers(&[*value, *failed])),
        _ => None,
    }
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
