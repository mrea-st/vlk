//! Functions that return several values at once, as Go's do: each returns
//! a structure with one member for every value.

use crate::render::interface::Interface;
use crate::render::unit::Definition;
use vlk_ir::ir::{Expr, FunctionIr, Operation, StmtKind};
use vlk_types::types::CType;

/// More than one only when every return holds that many, and only under Go's register
/// convention: callers of its assembly one read results from their own frame.
pub(super) fn count(ir: &FunctionIr, interface: &Interface) -> usize {
    if !ir.convention.several_results()
        || interface.ret_type == CType::Void
        || interface.ret_type.precision().is_some()
        || ir.declared_signature.is_some()
    {
        return 0;
    }
    let mut count = None;
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Ret { value, .. } = &stmt.kind else {
            continue;
        };
        let held = match value {
            Expr::Apply {
                op: Operation::Results,
                args,
            } => args.len(),
            _ => 1,
        };
        if held < 2 || count.replace(held).is_some_and(|previous| previous != held) {
            return 0;
        }
    }
    count.unwrap_or(0)
}

pub(super) fn type_name(count: usize) -> String {
    format!("struct vlk_results{count}")
}

fn definition(count: usize) -> Definition {
    let members: String = (0..count)
        .map(|member| format!(" int64_t r{member};"))
        .collect();
    let name = type_name(count);
    Definition::record(&name, format!("{name} {{{members} }};"), [])
}

/// The definitions of the structures of `own` values, when that is any,
/// of what the callees among `called` return, and of the `others`.
pub(super) fn definitions(
    ir: &FunctionIr,
    own: usize,
    called: impl Fn(u64) -> bool,
    others: impl Iterator<Item = usize>,
) -> Vec<Definition> {
    let mut counts: std::collections::BTreeSet<usize> = ir
        .callees
        .iter()
        .filter(|(address, _)| called(**address))
        .filter_map(|(_, callee)| callee.results)
        .chain(others)
        .collect();
    if own > 0 {
        counts.insert(own);
    }
    counts.into_iter().map(definition).collect()
}
