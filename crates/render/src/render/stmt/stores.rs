use super::{Assignment, conformed, stored_value, value_precision};
use crate::render::int::Printed;
use crate::render::lines::Code;
use crate::render::{Ctx, expr, globals, member_access, naming, type_of};
use vlk_ir::ir::Expr;
use vlk_types::types::{CType, Precision};

/// The object a store writes, and what C converts the value to.
struct Place {
    text: String,
    holds: Holds,
}

enum Holds {
    Integer,
    Pointer(CType),
    Float(Precision),
}

pub(super) fn render(addr: &Expr, value: &Expr, width: u8, ctx: &Ctx<'_>) -> Code {
    if let Some(assignment) = assignment(addr, value, width, ctx) {
        return assignment.into();
    }
    let addr = expr::unmasked_object_address(addr, ctx);
    let address = expr::copy_address(&addr, width, ctx).expect("a store of bytes has an address");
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
    let addr = expr::unmasked_object_address(addr, ctx);
    let bits = u32::from(width) * 8;
    let Place { text, holds } = place(&addr, width, value_precision(value, ctx), ctx)?;
    let printed = match &holds {
        Holds::Float(precision) => {
            let value = expr::float_assignment(value, *precision, ctx);
            return Some(Assignment::plain(text, value));
        }
        Holds::Pointer(_) => stored_value(value, bits, ctx),
        Holds::Integer => integer_value(value, bits, ctx),
    };
    let pointer = match &holds {
        Holds::Pointer(ty) => Some(ty),
        _ => None,
    };
    Some(Assignment::of(
        text,
        conformed(value, printed, pointer, ctx),
        bits,
    ))
}

fn place(addr: &Expr, width: u8, precision: Option<Precision>, ctx: &Ctx<'_>) -> Option<Place> {
    if naming::object_access(addr, width, ctx)
        .is_none_or(|member| member.precision().is_some() && member.precision() != precision)
        && expr::copy_address(addr, width, ctx).is_some()
    {
        return None;
    }
    let member = member_access(addr, width, ctx);
    let whole = precision.filter(|precision| precision.bits() / 8 == width);
    let view = whole.map_or(globals::View::Unsigned(width), globals::View::Float);
    // An integer member names the place as a load of it does.
    let integer_member = precision.is_none()
        && member
            .as_ref()
            .is_some_and(|member| member.integer().is_some() && member.precision().is_none());
    if let Some(text) = (!integer_member)
        .then(|| naming::global_access_as(addr, view, ctx))
        .flatten()
        .or_else(|| Some(naming::array_access(addr, view, ctx)?.text))
    {
        // An object a header declares as a pointer takes one.
        let pointer = match addr {
            Expr::Const(address, _) => ctx
                .globals
                .header_object(*address, width)
                .filter(|(_, ty)| ty.is_pointer())
                .map(|(_, ty)| ty),
            _ => None,
        };
        return Some(Place {
            text,
            holds: match (whole, pointer) {
                (Some(precision), _) => Holds::Float(precision),
                (None, Some(ty)) => Holds::Pointer(ty),
                (None, None) => Holds::Integer,
            },
        });
    }
    if let Some(member) = member {
        match member.precision() {
            Some(held) if precision == Some(held) => {
                return Some(Place {
                    text: member.text,
                    holds: Holds::Float(held),
                });
            }
            Some(_) => {}
            None => {
                let holds = if member.ty.is_pointer() {
                    Holds::Pointer(member.ty)
                } else {
                    Holds::Integer
                };
                return Some(Place {
                    text: member.text,
                    holds,
                });
            }
        }
    }
    if let Some(variable) = ctx.variable_at(addr) {
        // The member the value is assigned to as it is.
        let member = variable.member(width).filter(|member| {
            member
                .precision()
                .is_none_or(|held| precision.is_none_or(|source| source == held))
        });
        return Some(match member {
            Some(member) => Place {
                text: member.name.clone(),
                holds: if let Some(precision) = member.precision() {
                    Holds::Float(precision)
                } else if member.ty.is_pointer() {
                    Holds::Pointer(member.ty.clone())
                } else {
                    Holds::Integer
                },
            },
            None => Place {
                text: expr::reinterpreted(variable, width, false),
                holds: Holds::Integer,
            },
        });
    }
    let ty = type_of(width, false);
    Some(Place {
        text: match expr::local_plus_offset(addr, ctx) {
            Some(bytes) => format!("*({ty} *)({bytes})"),
            None => expr::dereferenced(ty, addr, ctx),
        },
        holds: Holds::Integer,
    })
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
