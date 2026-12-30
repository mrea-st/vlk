use std::borrow::Cow;

use super::{Room, scalar_convention, scalar_parameters, stack_use};
use crate::error::Result;
use crate::ir::{Call, FunctionIr};
use crate::project::error;
use crate::project::types::Types;
use crate::render::Symbols;

/// Declares `function` as `text` does where `ir` is it or calls it. The first of the types
/// that it cannot have is told of.
pub(super) fn apply(
    types: &Types,
    text: &str,
    function: u64,
    is_main: bool,
    ir: &mut FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<Option<String>> {
    let mut refused = None;
    let signature = types.signature(text)?;
    if function == ir.addr {
        if ir.declaration.ret_type.is_sse_float()
            || ir.declaration.params.iter().any(|p| p.ty.is_sse_float())
            || !scalar_convention(ir.declaration.convention)
        {
            return Err(error(
                "unsupported_signature",
                "override requires an integer/pointer scalar ABI",
            ));
        }
        let parameters = scalar_parameters(ir)?;
        if signature.params.len() != parameters.len()
            || ir.declaration.variadic
            || ir
                .declaration
                .signature
                .as_ref()
                .is_some_and(|sig| match &sig.abi {
                    Ok(abi) => abi
                        .arguments
                        .iter()
                        .chain(&abi.result)
                        .any(|arg| arg.aggregate),
                    Err(_) => true,
                })
        {
            return Err(error(
                "unsupported_signature",
                "override requires the existing nonvariadic parameter count and scalar ABI",
            ));
        }
        let room = |on_stack| Room {
            pointer: crate::arch::pointer_bytes(ir.isa),
            is_main,
            on_stack,
        };
        let stack = ir.declaration.stack_params.iter();
        let used: Vec<_> = stack
            .map(|param| (param.position, stack_use(ir, param)))
            .collect();
        let mut registers = ir.declaration.params.iter_mut();
        for (position, (name, ty)) in signature.params.iter().enumerate() {
            if let Some(param) = ir
                .declaration
                .stack_params
                .iter_mut()
                .find(|param| param.position == position)
            {
                param.name = name.clone();
                let used = used.iter().find(|(at, _)| *at == position);
                let given =
                    room(used.map(|(_, bytes)| *bytes)).retype(ty.clone(), name, &mut param.ty);
                refused = refused.or(given.err());
            } else if let Some(param) = registers.next() {
                param.name = name.clone();
                let symbols = symbols.to_mut();
                let register = (ir.addr, param.index);
                symbols.variable_names.insert(register, name.clone());
                match room(None).retype(ty.clone(), name, &mut param.ty) {
                    Ok(held) => symbols.held.extend(held.map(|held| (register, held))),
                    Err(reason) => refused = refused.or(Some(reason)),
                }
            }
        }
        let result = &mut ir.declaration.ret_type;
        let given = room(None).retype(signature.ret.clone(), "the result", result);
        refused = refused.or(given.err());
        ir.declaration.signature = None;
    }
    let statements = ir.code.blocks.iter().flat_map(|block| &block.stmts);
    for stmt in statements {
        if let Some(Call {
            target: Some(target),
            through: None,
            args,
            convention,
            ..
        }) = stmt.call()
            && *target == function
            && (args
                .as_ref()
                .is_none_or(|args| args.len() != signature.params.len())
                || *convention != ir.declaration.convention)
        {
            return Err(error(
                "unsupported_signature",
                format!("call to 0x{function:x} does not match the override's scalar ABI"),
            ));
        }
    }
    ir.callee_mut(function).signature = Some(signature);
    Ok(refused)
}
