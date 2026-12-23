use super::{ConstantUse, Ctx, pointer_cast, print, print_address, print_in, type_of};
use crate::render::globals::View;
use crate::render::int::{ALL, Form, Int, Printed, Range};
use crate::render::naming::{array_access, global_access, member_access, object_access};
use vlk_ir::ir::{BinOp, Expr};
use vlk_types::types::CType;

/// A pointer whose arithmetic C scales, cast to count bytes.
pub(in crate::render) fn byte_pointer(expr: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    match expr {
        Expr::Reg { index, width } if ctx.whole_address(*width) && ctx.known(*index).scaled => {
            Some(format!("(uint8_t *){}", ctx.register(*index, 64)))
        }
        Expr::Load { .. }
            if let Some((name, element)) = crate::render::naming::element_pointer(expr, ctx)
                && element != 1 =>
        {
            Some(format!("(uint8_t *){name}"))
        }
        Expr::Load { addr, width, .. }
            if ctx.whole_address(width.saturating_mul(8))
                && let Some(variable) = ctx.variable_at(addr)
                && crate::render::function::scales(&variable.ty) =>
        {
            Some(format!("(uint8_t *){}", variable.name))
        }
        Expr::Load { width, .. }
            if ctx.whole_address(width.saturating_mul(8))
                && let Some(target) = crate::render::naming::pointer_target(expr, ctx)
                && target.size(8) != Some(1) =>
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
    let at = terms
        .iter()
        .position(|(term, negative)| !negative && byte_pointer(term, ctx).is_some())?;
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
    let mut text = byte_pointer(terms[at].0, ctx)?;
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
                        .is_some_and(|base| ctx.known(base).pointer.is_some())) =>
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
    if let Some(part) = ctx.parameter_part(addr, width) {
        return Some(part.address.clone());
    }
    let addr = unmasked_object_address(addr, ctx);
    object_address(&addr, ctx).then(|| {
        let printed = print_address(&addr, ctx);
        if printed.is_pointer() {
            printed.text
        } else {
            pointer_cast("void", &addr, ctx)
        }
    })
}

pub(super) fn copied_load(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<String> {
    let address = copy_address(addr, width, ctx)?;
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
    let bits = u32::from(width) * 8;
    let printed = |text: String, strength: u8, declared_signed: bool, form: Form| {
        let exact = match (declared_signed, signed) {
            (true, true) => 64,
            (false, false) => ALL,
            _ => bits,
        };
        Printed {
            form,
            ..Printed::new(text, Int::promoted(bits, declared_signed), exact, strength)
        }
        .ranging(if declared_signed {
            Range::Signed(bits)
        } else {
            Range::Unsigned(bits)
        })
    };
    let wanted = CType::int(width, signed);
    let Some(place) = lvalue(addr, &wanted, ctx) else {
        let bytes = copied_load(addr, width, ctx).expect("a load of bytes has an address");
        return printed(bytes, 12, false, Form::Plain);
    };
    let strength = place.strength;
    match &place.ty {
        CType::Pointer(target) => {
            Printed::pointer(place.text, strength, Some(target.as_ref().clone()))
        }
        ty if width == 1
            && (ty.is_plain_char() || crate::render::naming::plain_char_access(addr, ctx)) =>
        {
            // A `char` extends with a sign on some platforms and not on others: only its
            // own bits are known.
            Printed::new(place.text, Int::INT, bits, strength).ranging(Range::Signed(bits + 1))
        }
        ty if ty.precision().is_some() => {
            let seen = place.seen_as(&wanted, addr, ctx);
            let seen_signed = seen.ty.integer().is_some_and(|(_, signed)| signed);
            printed(seen.text, 12, seen_signed, Form::Plain)
        }
        ty => {
            let declared_signed = ty.integer().is_some_and(|(_, signed)| signed);
            let form = place.pointer.map_or(Form::Plain, Form::Memory);
            printed(place.text, strength, declared_signed, form)
        }
    }
}

/// What C names the memory of an access by.
pub(in crate::render) struct Lvalue {
    pub(in crate::render) text: String,
    pub(in crate::render) ty: CType,
    pub(super) strength: u8,
    /// Whether it is a variable of the function or part of one.
    pub(in crate::render) variable: bool,
    /// The pointer it is read through, where nothing names it.
    pointer: Option<String>,
}

impl Lvalue {
    fn new(text: String, ty: CType, strength: u8) -> Self {
        Self {
            strength,
            text,
            ty,
            variable: false,
            pointer: None,
        }
    }

    fn of(place: crate::render::naming::Place) -> Self {
        Self::new(place.text, place.ty, place.strength)
    }

    /// The memory, which is at `addr`, as an object of type `ty`.
    pub(in crate::render) fn seen_as(&self, ty: &CType, addr: &Expr, ctx: &Ctx<'_>) -> Self {
        if self.variable {
            let qualifier = if self.ty.is_volatile() {
                "volatile "
            } else {
                ""
            };
            Self::new(
                format!("*({qualifier}{ty} *)&{}", self.text),
                ty.clone(),
                12,
            )
        } else {
            global(addr, ty, ctx).unwrap_or_else(|| through(addr, ty, ctx))
        }
    }
}

/// What the memory at `addr` is named by, for an access of type `wanted`: an object
/// declared there, of whatever type, or else memory of that type. `None` where C has only
/// the address of the bytes, to copy them.
pub(in crate::render) fn lvalue(addr: &Expr, wanted: &CType, ctx: &Ctx<'_>) -> Option<Lvalue> {
    let precision = wanted.precision();
    let width = view(wanted).0.width() as u8;
    let object = object_access(addr, width, ctx).filter(|object| {
        object
            .precision()
            .is_none_or(|held| precision == Some(held))
    });
    if let Some(object) = object {
        return Some(Lvalue::of(object));
    }
    if copy_address(addr, width, ctx).is_some() {
        return None;
    }
    let (view, seen) = view(wanted);
    if let Some(element) = array_access(addr, view, ctx) {
        return Some(Lvalue::new(element.text, seen, element.precedence));
    }
    let member = member_access(addr, width, ctx).filter(|member| {
        member.ty.is_pointer() || member.integer().is_some() || member.precision().is_some()
    });
    if let Some(member) = member {
        let held = member.ty.precision();
        return Some(
            if precision.is_none() || held == precision || member.strength == 13 {
                Lvalue::of(member)
            } else {
                through(addr, wanted, ctx)
            },
        );
    }
    if let Some(variable) = ctx.variable_at(addr) {
        return Some(match variable.member(width) {
            Some(member) => Lvalue {
                variable: true,
                ..Lvalue::new(member.name.clone(), member.ty.clone(), 13)
            },
            None => Lvalue::new(
                format!("*({wanted} *)&{}", variable.name),
                wanted.clone(),
                12,
            ),
        });
    }
    Some(global(addr, wanted, ctx).unwrap_or_else(|| through(addr, wanted, ctx)))
}

/// How a global or an array is seen for an access of type `wanted`.
fn view(wanted: &CType) -> (View, CType) {
    match (wanted.precision(), wanted.integer()) {
        (Some(precision), _) => (View::Float(precision), wanted.clone()),
        (None, integer) => {
            let width = integer.map_or(8, |(bits, _)| (bits / 8) as u8);
            (View::Unsigned(width), CType::int(width, false))
        }
    }
}

/// The memory at `addr` as a view of the global it is in.
fn global(addr: &Expr, wanted: &CType, ctx: &Ctx<'_>) -> Option<Lvalue> {
    let (view, ty) = view(wanted);
    let text = global_access(addr, view, ctx)?;
    Some(Lvalue::new(text, ty, 12))
}

/// The memory of type `ty` at `addr`, which nothing names.
fn through(addr: &Expr, ty: &CType, ctx: &Ctx<'_>) -> Lvalue {
    let offset = local_offset_integer(addr, ctx);
    let bytes = local_plus_offset(addr, ctx);
    let volatile = ctx.is_volatile(addr);
    // Already a byte pointer.
    if *ty == CType::int(1, false)
        && !volatile
        && offset.is_none()
        && let Some(bytes) = &bytes
    {
        return Lvalue::new(format!("*({bytes})"), ty.clone(), 12);
    }
    let operand = match offset.or(bytes) {
        Some(address) => format!("({address})"),
        None => super::cast_operand(addr, ctx),
    };
    if volatile {
        return Lvalue::new(format!("*(volatile {ty} *){operand}"), ty.clone(), 12);
    }
    Lvalue {
        pointer: Some(operand.clone()),
        ..Lvalue::new(format!("*({ty} *){operand}"), ty.clone(), 12)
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
