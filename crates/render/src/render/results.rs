//! Functions that return several values at once, as Go's do: each returns
//! a structure with one member for every value.

use std::collections::BTreeMap;

use crate::render::interface::Interface;
use crate::render::unit::Definition;
use vlk_ir::ir::{Expr, FunctionIr, Operation, ResultRegister, StmtKind};
use vlk_types::types::{CType, Convention};

/// The values the function returns where they are more than one: only when every return
/// holds that many, and only under a convention that has places for them.
pub(super) fn own(ir: &FunctionIr, interface: &Interface) -> Vec<ResultRegister> {
    if !(ir.declaration.convention.several_values() || ir.declaration.convention.go_assembly())
        || interface.ret_type == CType::Void
        || interface.ret_type.precision().is_some()
        || (ir.declaration.signature.as_ref())
            .is_some_and(|signature| signature.abi.is_ok() || signature.ret.structure().is_none())
    {
        return Vec::new();
    }
    let mut count = None;
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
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
        .filter(|results| slots(results, ir.isa) == count)
        .cloned()
        .or_else(|| {
            // Under ilp32 two integer registers hold the words of one value.
            if ir.declaration.convention == Convention::Ilp32 {
                return None;
            }
            let registers = ir.declaration.convention.integer_results().get(..count)?;
            Some(ResultRegister::integers(registers))
        })
        .unwrap_or_default()
}

/// How many registers and parts of vector registers hold `results`.
pub(super) fn slots(results: &[ResultRegister], isa: vlk_base::target::Isa) -> usize {
    results.iter().map(|result| result.slots(isa).len()).sum()
}

fn member_type(result: &ResultRegister) -> String {
    match result.ty.precision() {
        Some(precision) => precision.name().to_owned(),
        None if result.ty == CType::I32 || result.ty.vector_bytes().is_some() => {
            result.ty.to_string()
        }
        None => "int64_t".to_owned(),
    }
}

/// The type of one value, or the structure of several: named by their number where all are
/// integers, else by their types.
pub(super) fn type_name(results: &[ResultRegister]) -> String {
    if let [result] = results {
        return member_type(result);
    }
    if results.iter().all(|result| result.ty == CType::I64) {
        return format!("struct vlk_results{}", results.len());
    }
    let types: Vec<String> = results
        .iter()
        .map(|result| {
            let ty = member_type(result);
            ty.trim_start_matches("vlk_")
                .trim_end_matches("_t")
                .to_owned()
        })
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
        .calls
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
