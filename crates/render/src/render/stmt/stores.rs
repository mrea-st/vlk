use super::{Assignment, conformed, stored_value, value_precision};
use crate::render::int::{Form, Printed};
use crate::render::lines::Code;
use crate::render::naming::pointer_target;
use crate::render::{Ctx, expr, type_of};
use vlk_ir::ir::Expr;
use vlk_types::types::CType;

pub(super) fn render(addr: &Expr, value: &Expr, width: u8, ctx: &Ctx<'_>) -> Code {
    if let Some(assignment) = assignment(addr, value, width, ctx) {
        return assignment.into();
    }
    let address = expr::copy_address(addr, width, ctx).expect("a store of bytes has an address");
    let ty = type_of(width, false);
    let value = conformed(
        value,
        integer_value(value, u32::from(width) * 8, ctx),
        None,
        ctx,
    )
    .text;
    format!("__builtin_memcpy({address}, &({ty}){{{value}}}, {width});").into()
}

/// The store as an assignment, `None` where it copies the bytes of a place no
/// lvalue of its width names.
pub(super) fn assignment(
    addr: &Expr,
    value: &Expr,
    width: u8,
    ctx: &Ctx<'_>,
) -> Option<Assignment> {
    let bits = u32::from(width) * 8;
    let precision = value_precision(value, ctx);
    let integer = CType::int(width, false);
    let wanted = match precision {
        Some(precision) if precision.bits() / 8 == width => CType::Named(precision.name().into()),
        _ => integer.clone(),
    };
    let mut place = expr::lvalue(addr, &wanted, ctx)?;
    if pointer_target(addr, ctx).is_some_and(|target| target.is_const()) {
        place = place.seen_as(&wanted, addr, ctx);
    }
    if let Some(held) = place.ty.precision() {
        // A variable takes the float an integer holds the bits of.
        if precision == Some(held) || precision.is_none() && place.variable {
            let value = expr::float_assignment(value, held, ctx);
            return Some(Assignment::plain(place.text, value));
        }
        place = place.seen_as(&integer, addr, ctx);
    }
    let pointer = place.ty.is_pointer();
    let printed = if pointer {
        stored_value(value, bits, ctx)
    } else {
        integer_value(value, bits, ctx)
    };
    let mut printed = conformed(value, printed, pointer.then_some(&place.ty), ctx);
    let sp = vlk_arch::arch::stack_pointer(ctx.isa);
    let local = *vlk_ir::ir::memory::split_offset(value).0 == Expr::reg(sp, 64)
        || expr::object_address(value, ctx);
    if (matches!(value, Expr::Const(..)) || local) && !printed.is_literal() {
        printed.form = Form::Address;
    }
    Some(Assignment::of(place.text, printed, bits, || false))
}

/// The value stored into an integer object of `bits` bits, which converts
/// it as an outer cast to at least as many bits would. A byte may be a
/// `_Bool`, whose conversion tests the whole value instead.
fn integer_value(value: &Expr, bits: u32, ctx: &Ctx<'_>) -> Printed {
    let printed = stored_value(value, bits, ctx);
    if bits > 8 {
        printed.assigned(bits)
    } else {
        printed
    }
}
