//! Functions that return several values at once, as Go's do: each returns
//! a structure with one member for every value.

use std::collections::BTreeMap;

use crate::render::interface::Interface;
use crate::render::unit::Definition;
use vlk_ir::ir::{Expr, FunctionIr, Operation, ResultRegister, StmtKind};
use vlk_types::types::CType;

/// The values the function returns where they are more than one: only when every return
/// holds that many, and only under a convention that has places for them.
pub(super) fn own(ir: &FunctionIr, interface: &Interface) -> Vec<ResultRegister> {
    if !(ir.convention.several_values() || ir.convention.go_assembly())
        || interface.ret_type == CType::Void
        || interface.ret_type.precision().is_some()
        || ir.declared_signature.is_some()
    {
        return Vec::new();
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
            return Vec::new();
        }
    }
    let count = count.unwrap_or(0);
    let known = ir.callee(ir.addr).and_then(|own| own.results.as_ref());
    known
        .filter(|results| results.len() == count)
        .cloned()
        .or_else(|| {
            let registers = ir.convention.integer_results().get(..count)?;
            Some(ResultRegister::integers(registers))
        })
        .unwrap_or_default()
}

fn member_type(result: &ResultRegister) -> &'static str {
    match result.ty.precision() {
        Some(precision) => precision.name(),
        None if result.ty == CType::I32 => "int32_t",
        None => "int64_t",
    }
}

/// The type of one value, or the structure of several: named by their number where all are
/// integers, else by their types.
pub(super) fn type_name(results: &[ResultRegister]) -> String {
    if let [result] = results {
        return member_type(result).to_owned();
    }
    if results.iter().all(|result| result.ty == CType::I64) {
        return format!("struct vlk_results{}", results.len());
    }
    let types: Vec<&str> = results
        .iter()
        .map(|result| member_type(result).trim_end_matches("_t"))
        .collect();
    format!("struct vlk_results_{}", types.join("_"))
}

fn definition(results: &[ResultRegister]) -> Definition {
    let members: String = results
        .iter()
        .enumerate()
        .map(|(position, result)| format!(" {} r{position};", member_type(result)))
        .collect();
    let name = type_name(results);
    Definition::record(&name, format!("{name} {{{members} }};"), [])
}

/// The definitions of the structures of the `own` values, when there are any,
/// of what the callees among `called` return, and of the `others`.
pub(super) fn definitions<'a>(
    ir: &'a FunctionIr,
    own: &'a [ResultRegister],
    called: impl Fn(u64) -> bool,
    others: impl Iterator<Item = &'a [ResultRegister]>,
) -> Vec<Definition> {
    let returned: BTreeMap<(usize, String), &[ResultRegister]> = ir
        .callees
        .iter()
        .filter(|(address, _)| called(**address))
        .filter_map(|(_, callee)| callee.results.as_deref())
        .chain(others)
        .chain([own])
        .filter(|results| results.len() > 1)
        .map(|results| ((results.len(), type_name(results)), results))
        .collect();
    returned.into_values().map(definition).collect()
}
