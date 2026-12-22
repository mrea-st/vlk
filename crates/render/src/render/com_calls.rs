use vlk_analysis::passes::call_targets::{com_method, receiver_type, same_pointer, slot};
use vlk_base::target::Format;
use vlk_ir::ir::{Expr, Stmt};
use vlk_types::types::CType;

use super::expr::Ctx;

pub(super) fn expression(call: &Stmt, ctx: &Ctx<'_>) -> Option<String> {
    if !matches!(ctx.symbols.target_format, Some(Format::Pe | Format::Coff)) {
        return None;
    }
    let Stmt::Call {
        target: None,
        through: Some(through),
        args: Some(args),
        convention,
        ..
    } = call
    else {
        return None;
    };
    let width = vlk_arch::arch::pointer_bytes(ctx.isa);
    let Some((
        Expr::Load {
            addr: receiver,
            width: loaded,
            ..
        },
        offset,
    )) = slot(through, width)
    else {
        return None;
    };
    if *loaded != width
        || !args
            .first()
            .is_some_and(|first| same_pointer(first, receiver, width))
    {
        return None;
    }
    let Some(method) = com_method(ctx.ir, receiver, offset) else {
        return None;
    };
    let CType::Pointer(function) = &method.ty else {
        return None;
    };
    let CType::Function {
        params,
        ret,
        variadic: false,
        convention: declared,
    } = function.as_ref()
    else {
        return None;
    };
    if declared != convention
        || params.len() != args.len()
        || params
            .iter()
            .any(|ty| !ty.is_pointer() && ty.integer().is_none())
    {
        return None;
    }
    let Some((bits, _)) = ret.integer().filter(|(bits, _)| *bits <= 32) else {
        return None;
    };
    for output in call.call_outputs() {
        if !ctx.call_outputs.used(call, output) {
            continue;
        }
        if output.register != vlk_arch::arch::RETURN
            || !ctx
                .declared
                .get(&output.dest.index)
                .is_some_and(|ty| ty.integer && ty.bits <= bits)
        {
            return None;
        }
    }
    let mut arguments = Vec::new();
    for (arg, ty) in args.iter().zip(params) {
        let text = super::expr::print_value_at(arg, ctx, 64, false);
        let pointer = ty.is_pointer().then(|| ty.to_string());
        arguments.push(super::conformed(arg, text, pointer.as_deref(), ctx));
    }
    let Some(receiver_ty) = receiver_type(ctx.ir, receiver, 8) else {
        return None;
    };
    let pointer = receiver_ty.to_string();
    let receiver = super::conformed(
        receiver,
        super::expr::print_value_at(receiver, ctx, 64, false),
        Some(&pointer),
        ctx,
    );
    let receiver = if receiver.starts_with(['(', '*', '&']) {
        format!("({receiver})")
    } else {
        receiver
    };
    Some(format!(
        "{receiver}->lpVtbl->{}({})",
        method.name,
        arguments.join(", ")
    ))
}

#[cfg(test)]
mod tests;
