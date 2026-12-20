use super::{
    conformed, stored_value, update_of_same_location, value_precision, without_update_mask,
};
use crate::render::{
    Ctx, expr, globals, member_access, naming, render_at, render_expr, slot_access, type_of,
};
use vlk_ir::ir::{BinOp, Expr};

pub(super) fn render(addr: &Expr, value: &Expr, width: &u8, ctx: &Ctx<'_>) -> String {
    let unmasked = expr::unmasked_object_address(addr, ctx);
    let addr = unmasked.as_ref();
    let stored_bits = u32::from(*width) * 8;
    let member = member_access(addr, *width, ctx);
    let precision = value_precision(value, ctx);
    if naming::object_access(addr, *width, ctx)
        .is_none_or(|member| member.precision().is_some() && member.precision() != precision)
        && let Some(address) = expr::copy_address(addr, *width, ctx)
    {
        let ty = type_of(*width, false);
        let value = conformed(value, integer_value(value, stored_bits, ctx), None, ctx);
        return format!("__builtin_memcpy({address}, &({ty}){{{value}}}, {width});");
    }
    let view = precision
        .filter(|precision| u32::from(precision.bits()) == stored_bits)
        .map_or(globals::View::Unsigned(*width), globals::View::Float);
    // An integer member names the place as a load of it does.
    let integer_member = precision.is_none()
        && member
            .as_ref()
            .is_some_and(|member| member.integer().is_some() && member.precision().is_none());
    if let Some(target) = (!integer_member)
        .then(|| naming::global_access_as(addr, view, ctx))
        .flatten()
        .or_else(|| naming::array_access_as(addr, *width, view, ctx))
        .or_else(|| naming::flat_array_access_as(addr, *width, view, ctx))
    {
        if let Some(precision) = precision
            && u32::from(precision.bits()) == stored_bits
        {
            return format!(
                "{target} = {};",
                expr::float_assignment(value, precision, ctx)
            );
        }
        return match update_of_same_location(addr, value, *width, ctx) {
            Some((op, rhs)) if precision.is_none() => {
                format!("{target} {op}= {};", render_at(rhs, ctx, stored_bits))
            }
            _ => {
                // An object a header declares as a pointer takes one.
                let pointer = match addr {
                    Expr::Const(address) => ctx
                        .globals
                        .header_object(*address, *width)
                        .filter(|(_, ty)| ty.is_pointer())
                        .map(|(_, ty)| ty.to_string()),
                    _ => None,
                };
                let printed = if pointer.is_some() {
                    stored_value(value, stored_bits, ctx)
                } else {
                    integer_value(value, stored_bits, ctx)
                };
                format!(
                    "{target} = {};",
                    conformed(value, printed, pointer.as_deref(), ctx)
                )
            }
        };
    }
    if let Some(member) = member {
        if let Some(precision) = precision
            && member.precision() == Some(precision)
        {
            return format!(
                "{} = {};",
                member.text,
                expr::float_assignment(value, precision, ctx)
            );
        }
        if member.precision().is_none() {
            return match update_of_same_location(addr, value, *width, ctx)
                .filter(|_| precision.is_none() && member.integer().is_some())
            {
                Some((op, rhs)) => {
                    format!(
                        "{} {op}= {};",
                        member.text,
                        render_at(rhs, ctx, stored_bits)
                    )
                }
                None => {
                    let pointer = member.ty.is_pointer().then(|| member.ty.to_string());
                    let printed = if pointer.is_some() {
                        stored_value(value, stored_bits, ctx)
                    } else {
                        integer_value(value, stored_bits, ctx)
                    };
                    format!(
                        "{} = {};",
                        member.text,
                        conformed(value, printed, pointer.as_deref(), ctx)
                    )
                }
            };
        }
    }
    let address = render_expr(addr, ctx);
    match ctx.slots.get(&address) {
        Some(name) => {
            let mut target = slot_access(name, *width, false, ctx);
            if ctx
                .local_floats
                .get(name)
                .is_some_and(|local| precision.is_some_and(|source| source != *local))
            {
                target = format!("*({} *)&{name}", type_of(*width, false));
            }
            if let Some(precision) = ctx.local_floats.get(name)
                && target == *name
            {
                return format!(
                    "{target} = {};",
                    expr::float_assignment(value, *precision, ctx)
                );
            }
            match update_of_same_location(addr, value, *width, ctx).filter(|_| precision.is_none())
            {
                Some((op, rhs)) => {
                    format!("{} {}= {};", target, op, render_at(rhs, ctx, stored_bits))
                }
                None => {
                    let pointer = (target == *name)
                        .then(|| ctx.local_pointer_types.get(name))
                        .flatten()
                        .map(String::as_str);
                    let printed = if pointer.is_some() {
                        stored_value(value, stored_bits, ctx)
                    } else {
                        integer_value(value, stored_bits, ctx)
                    };
                    if pointer.is_none()
                        && target == *name
                        && let Expr::Bin { op, lhs, .. } = without_update_mask(value, stored_bits)
                        && let Expr::Load {
                            addr: read,
                            width: read_width,
                            ..
                        } = without_update_mask(lhs, stored_bits)
                        && expr::unmasked_object_address(read, ctx).as_ref() == addr
                        && read_width == width
                        && let Some(symbol) = match op {
                            BinOp::Shl => Some("<<"),
                            BinOp::Shr | BinOp::Sar => Some(">>"),
                            _ => None,
                        }
                        && printed.precedence == 9
                        && let Some(rhs) = printed.text.strip_prefix(&format!("{target} {symbol} "))
                    {
                        return format!("{target} {symbol}= {rhs};");
                    }
                    format!("{target} = {};", conformed(value, printed, pointer, ctx))
                }
            }
        }
        None => {
            let ty = type_of(*width, false);
            let target = match expr::local_plus_offset(addr, ctx) {
                Some(bytes) => format!("*({ty} *)({bytes})"),
                None => expr::dereferenced(ty, addr, ctx),
            };
            format!(
                "{target} = {};",
                conformed(value, integer_value(value, stored_bits, ctx), None, ctx)
            )
        }
    }
}

/// The value stored into an integer object of `bits` bits, which converts
/// it as an outer cast to at least as many bits would. A byte may be a
/// `_Bool`, whose conversion tests the whole value instead.
fn integer_value(value: &Expr, bits: u32, ctx: &Ctx<'_>) -> crate::render::int::Printed {
    let printed = stored_value(value, bits, ctx);
    if bits > 8 {
        printed.assigned(bits)
    } else {
        printed
    }
}
