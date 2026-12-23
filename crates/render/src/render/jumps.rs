use super::expr::{Ctx, bits_to_float, print_value_at};
use super::int::Printed;
use vlk_ir::ir::Expr;

pub(super) fn branch(target: u64, ctx: &Ctx<'_>) -> String {
    if ctx.block_addresses.contains(&target) {
        format!("goto L_{target:x};")
    } else {
        indirect(&Expr::address(target), ctx)
    }
}

pub(super) fn indirect(target: &Expr, ctx: &Ctx<'_>) -> String {
    // The adapter executes the destination in the target's machine context,
    // without assuming a C prototype for an unresolved jump.
    let target = print_value_at(target, ctx, 64, true).text;
    let provider = &ctx.jump_provider;
    let call = format!("{provider}({target})");
    if ctx.void_return {
        format!("{call}; return;")
    } else if let Some(precision) = ctx.float_return {
        let value = bits_to_float(Printed::word(call), precision).text;
        format!("return {value};")
    } else if !ctx.results.is_empty() {
        let results = super::results::type_name(&ctx.results);
        format!("return (({results} (*)(uint64_t)){provider})({target});")
    } else if let Some(ty) = &ctx.return_pointer_type {
        format!("return ({ty})(uintptr_t){call};")
    } else {
        format!("return {call};")
    }
}
