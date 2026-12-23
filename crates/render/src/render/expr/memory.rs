use super::{ConstantUse, Ctx, print, print_in, render_expr, type_of};
use crate::render::globals::View;
use crate::render::int::{ALL, Form, Int, Printed, Range};
use crate::render::naming::{array_access, global_access, member_access};
use crate::render::places::Variable;
use vlk_ir::ir::{BinOp, Expr};
use vlk_types::types::CType;

/// A pointer whose arithmetic C scales, cast to count bytes.
pub(in crate::render) fn byte_pointer(expr: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    match expr {
        Expr::Reg { index, width } if ctx.whole_address(*width) && ctx.scaled.contains(index) => {
            Some(format!("(uint8_t *){}", ctx.register(*index, 64)))
        }
        Expr::Load { .. }
            if let Some((name, element)) = crate::render::naming::element_pointer(expr, ctx)
                && element != 1 =>
        {
            Some(format!("(uint8_t *){name}"))
        }
        Expr::Load { addr, width: 8, .. }
            if let Some(variable) = ctx.variable_at(addr)
                && crate::render::function::scales(&variable.ty) =>
        {
            Some(format!("(uint8_t *){}", variable.name))
        }
        Expr::Load { width: 8, .. }
            if let Some(target) = crate::render::naming::pointer_target(expr, ctx)
                && CType::pointer_to(target).pointee_size() != Some(1) =>
        {
            Some(format!(
                "(uint8_t *){}",
                print(expr, ctx, 64).within(12, false).text
            ))
        }
        _ => None,
    }
}

/// A sum through such a pointer, nested inside it, that is no whole number
/// of its elements, as bytes from the pointer: C would scale the part that
/// is, `a0 + a1` in `(a0 + a1 * 0x10) + 0xc`.
pub(super) fn byte_sum(value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let Expr::Bin {
        op: BinOp::Add | BinOp::Sub,
        lhs,
        rhs,
        ..
    } = value
    else {
        return None;
    };
    let mut terms = Vec::new();
    vlk_ir::ir::visit::sum_terms(value, false, &mut terms);
    let Some(at) = terms
        .iter()
        .position(|(term, negative)| !negative && byte_pointer(term, ctx).is_some())
    else {
        return None;
    };
    if terms
        .iter()
        .enumerate()
        .any(|(index, (term, _))| index != at && print(term, ctx, 64).is_pointer())
    {
        return None;
    }
    // On either side, the pointer is cast where it stands.
    if std::ptr::eq(terms[at].0, lhs.as_ref()) || std::ptr::eq(terms[at].0, rhs.as_ref()) {
        return None;
    }
    let Some(mut text) = byte_pointer(terms[at].0, ctx) else {
        return None;
    };
    for (term, negative) in terms
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != at)
        .map(|(_, term)| term)
    {
        text.push_str(&match (term, negative) {
            (Expr::Const(value, _), true) => format!(" - 0x{value:x}"),
            (Expr::Const(value, _), false) if *value >= 1 << 63 => {
                format!(" - 0x{:x}", value.wrapping_neg())
            }
            _ => format!(
                " + {}",
                print_in(term, ctx, 64, ConstantUse::Hex)
                    .within(10, true)
                    .text
            ),
        });
    }
    Some(text)
}

fn object_address(addr: &Expr, ctx: &Ctx<'_>) -> bool {
    address_base(addr, ctx).is_some_and(|base| {
        ctx.abi
            .is_some_and(|abi| abi.pointers.iter().any(|binding| binding.register == base))
    })
}

/// The register `p` of an address `p` or `p + k` that reads all of an address.
fn address_base(addr: &Expr, ctx: &Ctx<'_>) -> Option<u16> {
    let base = match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::Const(..)) => lhs.as_ref(),
        base => base,
    };
    match base {
        Expr::Reg { index, width } if ctx.whole_address(*width) => Some(*index),
        _ => None,
    }
}

/// An object's address on a 32-bit target, without the masks that cut it to
/// 32 bits: C pointer arithmetic there wraps the same way.
pub(in crate::render) fn unmasked_object_address<'a>(
    addr: &'a Expr,
    ctx: &Ctx<'_>,
) -> std::borrow::Cow<'a, Expr> {
    fn cut<'e>(expr: &'e Expr, ctx: &Ctx<'_>) -> Option<&'e Expr> {
        match expr {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
                && (object_address(lhs, ctx)
                    || address_base(lhs, ctx)
                        .is_some_and(|base| ctx.pointer_types.contains_key(&base))) =>
            {
                Some(lhs)
            }
            _ => None,
        }
    }
    if vlk_arch::arch::pointer_bytes(ctx.isa) != 4 {
        return std::borrow::Cow::Borrowed(addr);
    }
    if let Some(inner) = cut(addr, ctx) {
        return std::borrow::Cow::Borrowed(inner);
    }
    if let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = addr
        && let Expr::Const(rest, _) = rhs.as_ref()
        && let Some(inner) = cut(lhs, ctx)
    {
        let (base, start) = match inner {
            Expr::Bin { lhs, rhs, .. } => match (lhs.as_ref(), rhs.as_ref()) {
                (base, Expr::Const(start, _)) => (base.clone(), *start),
                _ => return std::borrow::Cow::Borrowed(addr),
            },
            base => (base.clone(), 0),
        };
        return std::borrow::Cow::Owned(match start.wrapping_add(*rest) {
            0 => base,
            offset => Expr::bin(BinOp::Add, base, Expr::number(offset)),
        });
    }
    std::borrow::Cow::Borrowed(addr)
}

pub(in crate::render) fn copy_address(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<String> {
    ctx.parameter_part(addr, width)
        .map(|part| part.address.clone())
        .or_else(|| object_address(addr, ctx).then(|| render_expr(addr, ctx)))
}

pub(super) fn copied_load(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<String> {
    let Some(address) = copy_address(addr, width, ctx) else {
        return None;
    };
    let ty = type_of(width, false);
    Some(format!(
        "*({ty} *)__builtin_memcpy(({ty}[1]){{0}}, {address}, {width})"
    ))
}

pub(super) fn load(addr: &Expr, width: u8, signed: bool, ctx: &Ctx<'_>) -> Printed {
    let unmasked = unmasked_object_address(addr, ctx);
    let addr = unmasked.as_ref();
    if let Some(read) = ctx
        .parameter_part(addr, width)
        .and_then(|part| part.read.as_ref())
    {
        let bits = u32::from(width) * 8;
        let mut value = Printed::new(
            read.name.clone(),
            Int::promoted(u32::from(read.size) * 8, read.signed),
            ALL,
            13,
        )
        .ranging(if read.signed {
            Range::Signed(u32::from(read.size) * 8)
        } else {
            Range::Unsigned(u32::from(read.size) * 8)
        });
        // Convert before shifting so a signed argument shifts without its sign.
        if read.shift != 0 {
            value = value.cast(u32::from(read.size) * 8, false, ALL);
            value = Printed::new(
                format!("{} >> {}", value.within(9, false).text, read.shift),
                value.ty,
                ALL,
                9,
            );
        }
        return value.cast(bits, signed, if signed { 64 } else { ALL });
    }
    if crate::render::naming::object_access(addr, width, ctx).is_none()
        && let Some(indexed) = array_access(addr, View::Unsigned(width), ctx)
    {
        return extended(indexed, width, signed);
    }
    let member = member_access(addr, width, ctx)
        .filter(|member| member.integer().is_some() || member.ty.is_pointer());
    if crate::render::naming::object_access(addr, width, ctx)
        .is_none_or(|member| member.precision().is_some())
        && let Some(text) = copied_load(addr, width, ctx)
    {
        return extended(View::Unsigned(width).printed(text, 12), width, signed);
    }
    let mut plain_char = false;
    let mut memory = None;
    let (text, declared_signed) = if let Some(member) = member {
        let strength = if member.text.starts_with('*') { 12 } else { 13 };
        if let CType::Pointer(target) = member.ty {
            return Printed::pointer(member.text, strength, Some(*target));
        }
        plain_char = member.plain_char();
        let (_, declared_signed) = member.integer().expect("an integer member");
        (member.text, declared_signed)
    } else if let Some(indexed) = array_access(addr, View::Unsigned(width), ctx) {
        return extended(indexed, width, signed);
    } else {
        match ctx.variable_at(addr) {
            Some(variable) => match variable.member(width) {
                Some(member)
                    if let Some(target) = member.target()
                        && width == vlk_arch::arch::pointer_bytes(ctx.isa) =>
                {
                    return Printed::pointer(member.name.clone(), 13, Some(target.clone()));
                }
                Some(member) if member.precision().is_none() => {
                    (member.name.clone(), member.signed())
                }
                _ => (reinterpreted(variable, width, signed), signed),
            },
            None => match global_access(addr, width, ctx) {
                Some(name) => {
                    return extended(View::Unsigned(width).printed(name, 12), width, signed);
                }
                None => {
                    let ty = type_of(width, signed);
                    // Already a byte pointer.
                    if ty == "uint8_t"
                        && local_offset_integer(addr, ctx).is_none()
                        && let Some(bytes) = local_plus_offset(addr, ctx)
                    {
                        (format!("*({bytes})"), signed)
                    } else {
                        let operand = match local_offset_integer(addr, ctx)
                            .or_else(|| local_plus_offset(addr, ctx))
                        {
                            Some(address) => format!("({address})"),
                            None => super::cast_operand(addr, ctx),
                        };
                        let text = format!("*({ty} *){operand}");
                        memory = Some(operand);
                        (text, signed)
                    }
                }
            },
        }
    };
    let bits = u32::from(width) * 8;
    // A `char` extends with a sign on some platforms and not on others:
    // only its own bits are known.
    if width == 1 && (plain_char || crate::render::naming::plain_char_access(addr, ctx)) {
        return Printed::new(text, Int::INT, bits, 13).ranging(Range::Signed(bits + 1));
    }
    let exact = match (declared_signed, signed) {
        (true, true) => 64,
        (false, false) => ALL,
        _ => bits,
    };
    Printed {
        form: memory.map_or(Form::Plain, Form::Memory),
        ..Printed::new(text, Int::promoted(bits, declared_signed), exact, 13)
    }
    .ranging(if declared_signed {
        Range::Signed(bits)
    } else {
        Range::Unsigned(bits)
    })
}

/// An unsigned load as the machine extends it.
fn extended(value: Printed, width: u8, signed: bool) -> Printed {
    if signed {
        value.cast(u32::from(width) * 8, true, 64)
    } else {
        value
    }
}

/// `value` as a pointer takes it: without the mask to 32 bits where that is all a pointer
/// holds.
pub(in crate::render) fn as_pointer<'a>(value: &'a Expr, ctx: &Ctx<'_>) -> &'a Expr {
    if vlk_arch::arch::pointer_bytes(ctx.isa) == 4 {
        vlk_ir::ir::visit::low_word(value)
    } else {
        value
    }
}

/// `(uint8_t *)&local + offset` for a sum of the stack pointer, constants
/// and other terms whose stack part addresses a local.
pub(crate) fn local_plus_offset(value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let value = as_pointer(value, ctx);
    if let Some(part) = ctx.address_in_object(value) {
        return Some(part.clone());
    }
    local_offset_integer(value, ctx).map(|address| format!("(uint8_t *)({address})"))
}

pub(in crate::render) fn local_offset_integer(value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let Some((slot, rest)) =
        crate::render::locals::offset_local(value, vlk_arch::arch::stack_pointer(ctx.isa))
    else {
        return None;
    };
    let place = ctx.place(&slot)?;
    let address = place.address.clone().or_else(|| {
        let variable = place.variable.as_ref()?;
        Some(format!("(uint8_t *)&{}", variable.name))
    })?;
    let rest = rest
        .into_iter()
        .reduce(|sum, term| Expr::bin(BinOp::Add, sum, term))?;
    Some(format!(
        "(uintptr_t)({address}) + {}",
        print_in(&rest, ctx, 64, ConstantUse::Hex)
            .address_integer()
            .within(super::binding(BinOp::Add), true)
            .text
    ))
}

/// The first `width` bytes of a variable as an integer of that width.
pub(in crate::render) fn reinterpreted(variable: &Variable, width: u8, signed: bool) -> String {
    format!("*({} *)&{}", type_of(width, signed), variable.name)
}
