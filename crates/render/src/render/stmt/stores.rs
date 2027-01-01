use super::{Assignment, conformed, stored_value, value_precision};
use crate::render::int::{Form, Printed};
use crate::render::lines::Code;
use crate::render::naming::pointer_target;
use crate::render::{Ctx, expr, type_of};
use vlk_ir::ir::Expr;
use vlk_ir::ir::visit::low_word;
use vlk_types::types::CType;

/// The address, the value and the bytes of a store.
type Store<'e> = (&'e Expr, &'e Expr, u8);

pub(super) fn render(at: Option<u64>, store: Store<'_>, ctx: &Ctx<'_>) -> Code {
    let (addr, value, width) = store;
    if let Some(assignment) = assignment(at, store, ctx) {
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
    at: Option<u64>,
    (addr, value, width): Store<'_>,
    ctx: &Ctx<'_>,
) -> Option<Assignment> {
    let bits = u32::from(width) * 8;
    let value = if width == 4 { low_word(value) } else { value };
    let precision = value_precision(value, ctx).or_else(|| match value {
        Expr::Reg { index, .. } => Some(ctx.known(*index).constant.as_ref()?.1),
        _ => None,
    });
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
        // A variable takes the float an integer holds the bits of, and a constant is one.
        // What is copied from a float in memory is one too.
        let taken = match value {
            Expr::Const(..) => true,
            Expr::Load {
                addr, width: read, ..
            } if *read == width => {
                let from = expr::lvalue(addr, &CType::Named(held.name().into()), ctx);
                place.variable || from.is_some_and(|from| from.ty.precision() == Some(held))
            }
            _ => place.variable,
        };
        if precision == Some(held) || precision.is_none() && taken {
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
    Some(Assignment::of(place.text, printed, bits, || {
        let sp = vlk_arch::arch::stack_pointer(ctx.isa);
        let slot = vlk_ir::ir::frame::frame_slot(addr, 0, sp);
        (at.zip(slot)).is_some_and(|(at, slot)| ctx.slot_steps().contains_key(&(at, slot, bits)))
    }))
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
