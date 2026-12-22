pub(super) mod roles;

use crate::render::expr::Ctx;
use crate::render::expr::render_expr;
use crate::render::globals::View;
use vlk_ir::ir::visit::sum_terms;
use vlk_ir::ir::{BinOp, Expr};
use vlk_types::types::{CType, Precision};

/// `*(T *)(base + i * sizeof T)` indexes the table at `base`.
pub(crate) fn array_access(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<String> {
    array_access_as(addr, width, View::Unsigned(width), ctx)
}

pub(super) fn array_access_as(addr: &Expr, width: u8, view: View, ctx: &Ctx<'_>) -> Option<String> {
    let span = u64::from(width);
    let Expr::Bin {
        op: BinOp::Add,
        lhs,
        rhs,
    } = addr
    else {
        return None;
    };
    let (base, index) = match (lhs.as_ref(), rhs.as_ref()) {
        (Expr::Const(base), scaled) => (*base, scaled),
        (scaled, Expr::Const(base)) => (*base, scaled),
        _ => return None,
    };
    let index = match index {
        Expr::Bin {
            op: BinOp::Shl,
            lhs,
            rhs,
        } => match rhs.as_ref() {
            Expr::Const(shift) if (1u64 << (shift & 63)) == span => lhs.as_ref(),
            _ => return None,
        },
        Expr::Bin {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Const(step), index) | (index, Expr::Const(step)) if *step == span => index,
            _ => return None,
        },
        other if span == 1 => other,
        _ => return None,
    };
    let Some(_) = global_pointer(&Expr::Const(base), view, ctx) else {
        return None;
    };
    let name = ctx.globals.array_pointer(base, view);
    Some(format!(
        "{}[{}]",
        name,
        crate::render::expr::print(index, ctx, 64)
            .address_integer()
            .text
    ))
}

/// `*(T *)(base + a * k1 + b * k2)`, with each scale a multiple of the
/// element size, indexes the table at `base` by `a * (k1 / size) + ...`:
/// a two-dimensional array read as one row after another.
pub(crate) fn flat_array_access(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<String> {
    flat_array_access_as(addr, width, View::Unsigned(width), ctx)
}

pub(super) fn flat_array_access_as(
    addr: &Expr,
    width: u8,
    view: View,
    ctx: &Ctx<'_>,
) -> Option<String> {
    let size = u64::from(width);
    let mut terms = Vec::new();
    let mut base = None;
    let mut work = vec![addr];
    while let Some(expr) = work.pop() {
        match expr {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
            } => work.extend([lhs.as_ref(), rhs.as_ref()]),
            Expr::Const(value)
                if base.is_none()
                    && ctx.data_ranges.iter().any(|(start, size)| {
                        *value >= *start && *value < start.saturating_add(*size)
                    }) =>
            {
                base = Some(*value)
            }
            other => terms.push(other),
        }
    }
    let Some(base) = base else {
        return None;
    };
    if terms.is_empty() {
        return None;
    }
    let in_data = |address: u64| {
        ctx.data_ranges
            .iter()
            .any(|(start, size)| address >= *start && address < start.saturating_add(*size))
    };
    // A constant that is the offset of a member of the structure another
    // term points at reaches that member, however it falls in the image. A
    // recovered structure shows it is one only by a field no data address
    // reaches, since its fields come from accesses such as this one.
    let member = |structure: String| {
        i64::try_from(base)
            .is_ok_and(|offset| ctx.members.contains_key(&(structure.clone(), offset)))
            && ctx
                .ir
                .structures
                .iter()
                .find(|recovered| recovered.name == structure)
                .is_none_or(|recovered| recovered.fields.iter().any(|(at, _)| !in_data(*at)))
    };
    if ctx.globals.containing(base).is_some()
        || terms
            .iter()
            .any(|term| pointee_of(term, ctx).is_some_and(member))
    {
        return None;
    }
    let Some(_) = global_pointer(&Expr::Const(base), view, ctx) else {
        return None;
    };
    let name = ctx.globals.array_pointer(base, view);
    // Each term as an index and how many elements one step of it moves; a
    // 32-bit mask on a term that fits changes nothing.
    let scaled = |term: &Expr| -> Option<(Expr, u64)> {
        let term = match term {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
                && crate::render::expr::fits(lhs, 32, ctx) =>
            {
                lhs.as_ref()
            }
            other => other,
        };
        let (index, scale) = match term {
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            } => match rhs.as_ref() {
                Expr::Const(shift) if *shift < 32 => (lhs.as_ref().clone(), 1u64 << shift),
                _ => return None,
            },
            Expr::Bin {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Const(step), index) | (index, Expr::Const(step)) => (index.clone(), *step),
                _ => return None,
            },
            _ if size == 1 => (term.clone(), 1),
            _ => return None,
        };
        (scale % size == 0).then_some((index, scale / size))
    };
    let parts: Vec<(Expr, u64)> = match terms.iter().copied().map(scaled).collect::<Option<_>>() {
        Some(value) => value,
        None => {
            let Some(offset) = terms
                .into_iter()
                .cloned()
                .reduce(|sum, term| Expr::bin(BinOp::Add, sum, term))
            else {
                return None;
            };
            let address = format!("(uintptr_t){name}");
            return Some(format!(
                "*({} *)({address} + {})",
                view.ty(),
                crate::render::expr::integer_sum(&offset, ctx)
                    .address_integer()
                    .within(10, true)
                    .text
            ));
        }
    };
    let Some(index) = parts
        .iter()
        .rev()
        .map(|(index, step)| match step {
            1 => index.clone(),
            step => Expr::bin(BinOp::Mul, index.clone(), Expr::Const(*step)),
        })
        .reduce(|sum, term| Expr::bin(BinOp::Add, sum, term))
    else {
        return None;
    };
    Some(format!(
        "{}[{}]",
        name,
        crate::render::expr::integer_sum(&index, ctx).text
    ))
}

pub(super) fn global_access(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<String> {
    global_access_as(addr, View::Unsigned(width), ctx)
}

pub(super) fn global_access_as(addr: &Expr, view: View, ctx: &Ctx<'_>) -> Option<String> {
    global_pointer(addr, view, ctx).map(|name| format!("*{name}"))
}

pub(super) fn global_pointer(addr: &Expr, view: View, ctx: &Ctx<'_>) -> Option<String> {
    let Expr::Const(address) = addr else {
        return None;
    };
    if !ctx
        .data_ranges
        .iter()
        .any(|(start, size)| *address >= *start && *address < start.saturating_add(*size))
    {
        return None;
    }
    Some(ctx.globals.pointer(*address, view))
}

/// `p`, `p + k` or `p - k` as a register index and byte offset.
fn member_address(addr: &Expr, ctx: &Ctx<'_>) -> Option<(u16, i64)> {
    let base = |expr: &Expr| match expr {
        Expr::Reg { index, width } if ctx.whole_address(*width) => Some(*index),
        _ => None,
    };
    match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (pointer, Expr::Const(delta)) | (Expr::Const(delta), pointer) => {
                Some((base(pointer)?, *delta as i64))
            }
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (pointer, Expr::Const(delta)) => Some((base(pointer)?, -(*delta as i64))),
            _ => None,
        },
        pointer => Some((base(pointer)?, 0)),
    }
}

/// A pointer a frame slot holds, loaded whole, plus a constant.
fn held_member_address(addr: &Expr) -> Option<(&Expr, i64)> {
    let (base, offset) = match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (base, Expr::Const(delta)) | (Expr::Const(delta), base) => (base, *delta as i64),
            _ => return None,
        },
        base => (base, 0),
    };
    matches!(base, Expr::Load { width: 8, .. }).then_some((base, offset))
}

pub struct Layout {
    pub(crate) size: u64,
}

#[derive(Clone)]
pub(crate) struct Place {
    pub(crate) text: String,
    pub(crate) ty: CType,
}

impl Place {
    pub(crate) fn integer(&self) -> Option<(u32, bool)> {
        if let CType::Named(name) = &self.ty
            && name
                .split_whitespace()
                .any(|word| matches!(word, "bool" | "_Bool"))
        {
            return None;
        }
        self.ty.integer()
    }

    pub(crate) fn precision(&self) -> Option<Precision> {
        self.ty.precision()
    }

    pub(crate) fn plain_char(&self) -> bool {
        matches!(&self.ty, CType::Named(name) if name.split_whitespace()
            .filter(|word| !matches!(*word, "const" | "volatile"))
            .eq(["char"]))
    }

    fn scalar(self, width: u64) -> Option<Self> {
        let bits = width * 8;
        (self
            .integer()
            .is_some_and(|(declared, _)| u64::from(declared) == bits)
            || (self.ty.is_pointer() && width == 8)
            || self
                .precision()
                .is_some_and(|precision| u64::from(precision.bits()) == bits))
        .then_some(self)
    }
}

pub(super) fn object_access(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<Place> {
    if let Some((base, offset)) = member_address(addr, ctx)
        && let Some(abi) = ctx.abi
        && let Some(binding) = abi.pointers.iter().find(|binding| binding.register == base)
        && let Some(offset) = i64::try_from(binding.offset)
            .ok()
            .and_then(|start| start.checked_add(offset))
    {
        let ty = abi
            .params
            .iter()
            .find(|(name, _)| *name == binding.object)
            .map(|(_, ty)| ty)
            .or_else(|| {
                abi.result
                    .as_ref()
                    .filter(|result| result.name == binding.object)
                    .map(|result| &result.ty)
            });
        if let Some(ty) = ty
            && offset == 0
            && let Some(place) = (Place {
                text: binding.object.clone(),
                ty: ty.clone(),
            })
            .scalar(u64::from(width))
        {
            return Some(place);
        }
        if let Some(CType::Named(ty)) = ty
            && let Some(structure) = ty.strip_prefix("struct ")
            && let Some(member) = field_of(structure, offset, u64::from(width), ctx)
        {
            return Place {
                text: format!("{}.{}", binding.object, member.name),
                ty: member.ty.clone(),
            }
            .scalar(u64::from(width));
        }
    }
    None
}

/// Renders a member access when the field table has that offset at the
/// access's own width.
pub(crate) fn member_access(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<Place> {
    ctx.memo
        .place(addr, width, || member_access_anew(addr, width, ctx))
}

fn member_access_anew(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<Place> {
    if let Expr::Const(address) = addr
        && let Some((text, ty)) = ctx.globals.header_object(*address, width)
    {
        return Some(Place { text, ty });
    }
    if let Some(member) = object_access(addr, width, ctx) {
        return Some(member);
    }
    if crate::render::locals::offset_local(addr, vlk_arch::arch::stack_pointer(ctx.isa)).is_some()
        && let Some(address) = ctx
            .local_parts
            .get(&render_expr(addr, ctx))
            .cloned()
            .or_else(|| super::expr::local_offset_integer(addr, ctx))
    {
        let ty = CType::int(width, false);
        return Some(Place {
            text: format!("*({ty} *)({address})"),
            ty,
        });
    }
    if width == 1
        && let Some(part) = ctx.local_parts.get(&render_expr(addr, ctx))
        && !part.contains('&')
    {
        return Some(Place {
            text: format!("*({part})"),
            ty: CType::int(1, false),
        });
    }
    if let Some((name, element, index)) = element_index(addr, ctx)
        && element == u64::from(width)
    {
        let Some((_, _, _, _, base)) = element_terms(addr, ctx) else {
            return None;
        };
        let Some(ty) = pointer_target(base, ctx) else {
            return None;
        };
        let text = match index {
            Expr::Const(0) => match name
                .strip_prefix("(&")
                .and_then(|name| name.strip_suffix(')'))
            {
                Some(name) => name.to_owned(),
                None => format!("*{name}"),
            },
            index => format!(
                "{name}[{}]",
                crate::render::expr::integer_sum(&index, ctx).text
            ),
        };
        return Place { text, ty }.scalar(u64::from(width));
    }
    if let Some((place, field)) = array_field(addr, ctx)
        && field == u64::from(width)
    {
        return place.scalar(u64::from(width));
    }
    if let Some(place) = array_member(addr, width, ctx) {
        return Some(place);
    }
    if let Some((base, offset)) = member_address(addr, ctx)
        && let Some(pointee) = pointee_of(&Expr::reg(base, 64), ctx)
        && !ctx.arrays.contains_key(&pointee)
        && let Some(member) = field_of(&pointee, offset, u64::from(width), ctx)
    {
        return Place {
            text: arrow(&ctx.register(base, 64), &member.name, ctx),
            ty: member.ty.clone(),
        }
        .scalar(u64::from(width));
    }
    if let Some((base, offset)) = held_member_address(addr)
        && let Expr::Load { addr: slot, .. } = base
        && let Some(name) = ctx.slots.get(&render_expr(slot, ctx))
        && let Some(pointee) = pointee_of(base, ctx)
        && !ctx.arrays.contains_key(&pointee)
        && let Some(member) = field_of(&pointee, offset, u64::from(width), ctx)
    {
        return Place {
            text: arrow(name, &member.name, ctx),
            ty: member.ty.clone(),
        }
        .scalar(u64::from(width));
    }
    if let Some(ty) = pointer_target(addr, ctx)
        && matches!(ty, CType::Int { bytes, .. } if bytes == width)
    {
        let address = super::expr::print(addr, ctx, 64);
        if address.is_pointer() {
            return Some(Place {
                text: format!("*{}", address.within(12, false).text),
                ty,
            });
        }
    }
    None
}

/// An access to an element of an array inside a structure, at the structure's pointer
/// plus a constant and an index a multiple of the element size: `p->f_94[i]`, or
/// `p->f_94[i].f_2` for an element of several fields; or at a constant inside the
/// first element, `p->f_94[0]`.
fn array_member(addr: &Expr, width: u8, ctx: &Ctx<'_>) -> Option<Place> {
    if ctx.array_members.is_empty() {
        return None;
    }
    let mut terms = Vec::new();
    sum_terms(addr, false, &mut terms);
    let mut base: Option<(&Expr, String)> = None;
    let mut constant: i64 = 0;
    let mut indexes: Vec<(Expr, u64)> = Vec::new();
    for (term, negative) in terms {
        if let Expr::Const(value) = term {
            constant = if negative {
                constant.wrapping_sub(*value as i64)
            } else {
                constant.wrapping_add(*value as i64)
            };
            continue;
        }
        if negative {
            return None;
        }
        if base.is_none()
            && let Some(structure) = pointee_of(term, ctx)
            && ctx.array_members.contains_key(&structure)
        {
            base = Some((term, structure));
            continue;
        }
        let (value, scale) = match term {
            Expr::Bin {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => match (lhs.as_ref(), rhs.as_ref()) {
                (value, Expr::Const(scale)) | (Expr::Const(scale), value) => (value, *scale),
                _ => (term, 1),
            },
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            } => match rhs.as_ref() {
                Expr::Const(shift) if *shift < 32 => (lhs.as_ref(), 1 << shift),
                _ => (term, 1),
            },
            _ => (term, 1),
        };
        // (i + c) * scale reaches c * scale past i * scale.
        let (value, inner) = match value {
            Expr::Reg { index, width }
                if ctx.whole_address(*width) && ctx.index_constants.contains_key(index) =>
            {
                let inner = ctx.index_constants[index];
                (
                    Expr::bin(BinOp::Sub, value.clone(), Expr::Const(inner)),
                    inner as i64,
                )
            }
            value => without_constant(value)?,
        };
        constant = constant.wrapping_add(inner.wrapping_mul(scale as i64));
        indexes.push((value, scale));
    }
    let (base, structure) = base?;
    let (start, element) = ctx.array_members[&structure]
        .iter()
        .filter(|(start, _)| *start <= constant)
        .max_by_key(|(start, _)| *start)?;
    let stride = match element {
        CType::Named(name) => ctx.arrays.get(name.strip_prefix("struct ")?)?.size,
        other => u64::from(other.integer()?.0 / 8),
    };
    let size = i64::try_from(stride).ok().filter(|size| *size > 0)?;
    // An access at a fixed offset past the first element is a member of its own.
    if indexes.is_empty() && constant - start >= size {
        return None;
    }
    let mut index: Option<Expr> = None;
    for (value, scale) in indexes {
        if !scale.is_multiple_of(stride) {
            return None;
        }
        let term = match scale / stride {
            1 => value,
            step => Expr::bin(BinOp::Mul, value, Expr::Const(step)),
        };
        index = Some(match index {
            Some(sum) => Expr::bin(BinOp::Add, sum, term),
            None => term,
        });
    }
    let steps = (constant - start).div_euclid(size);
    let phase = (constant - start).rem_euclid(size);
    let index = match (index, steps) {
        (None, steps) => Expr::Const(steps as u64),
        (Some(index), 0) => index,
        (Some(index), steps) if steps < 0 => {
            Expr::bin(BinOp::Sub, index, Expr::Const(steps.unsigned_abs()))
        }
        (Some(index), steps) => Expr::bin(BinOp::Add, index, Expr::Const(steps as u64)),
    };
    let pointer = match base {
        Expr::Reg { index, .. } => ctx.register(*index, 64),
        Expr::Load { addr, .. } => match ctx.slots.get(&render_expr(addr, ctx)) {
            Some(name) => name.clone(),
            None => {
                let text = member_access(addr, 8, ctx)?.text;
                if text.starts_with('*') {
                    format!("({text})")
                } else {
                    text
                }
            }
        },
        _ => return None,
    };
    let array = format!(
        "{pointer}->f_{start:x}[{}]",
        crate::render::expr::integer_sum(&index, ctx).text
    );
    let place = match element {
        CType::Named(name) => {
            let member = field_of(name.strip_prefix("struct ")?, phase, u64::from(width), ctx)?;
            Place {
                text: format!("{array}.{}", member.name),
                ty: member.ty.clone(),
            }
        }
        element if phase == 0 => Place {
            text: array,
            ty: element.clone(),
        },
        _ => return None,
    };
    place.scalar(u64::from(width))
}

/// The sum `expr` without its constant terms, and their total; None when nothing else
/// is left.
fn without_constant(expr: &Expr) -> Option<(Expr, i64)> {
    let mut terms = Vec::new();
    sum_terms(expr, false, &mut terms);
    let mut constant: i64 = 0;
    let mut rest: Option<Expr> = None;
    for (term, negative) in terms {
        if let Expr::Const(value) = term {
            constant = if negative {
                constant.wrapping_sub(*value as i64)
            } else {
                constant.wrapping_add(*value as i64)
            };
            continue;
        }
        rest = Some(match (rest, negative) {
            (None, false) => term.clone(),
            (None, true) => Expr::bin(BinOp::Sub, Expr::Const(0), term.clone()),
            (Some(sum), false) => Expr::bin(BinOp::Add, sum, term.clone()),
            (Some(sum), true) => Expr::bin(BinOp::Sub, sum, term.clone()),
        });
    }
    if constant == 0 {
        return Some((expr.clone(), 0));
    }
    Some((rest?, constant))
}

/// The field of `structure` at `offset` read `width` bytes wide: the field
/// there, or the union member of that width where fields share a cell.
fn field_of<'c>(
    structure: &str,
    offset: i64,
    width: u64,
    ctx: &'c Ctx<'_>,
) -> Option<&'c vlk_types::types::Member> {
    let key = (structure.to_owned(), offset);
    if let Some(member) = ctx.members.get(&key)
        && member.width == width
    {
        return Some(member);
    }
    ctx.member_views
        .get(&key)
        .and_then(|views| views.iter().find(|view| view.width == width))
}

/// An address inside an element of an array of structures, as the field
/// there, `p[i].f_8` or `p->f_8`, and the field's width.
fn array_field(addr: &Expr, ctx: &Ctx<'_>) -> Option<(Place, u64)> {
    let Some((name, _, index, offset, base)) = element_terms(addr, ctx) else {
        return None;
    };
    let Some(structure) = pointee_of(base, ctx) else {
        return None;
    };
    if !ctx.arrays.contains_key(&structure) {
        return None;
    }
    let Some(member) = ctx
        .members
        .get(&(structure.clone(), offset as i64))
        .or_else(|| {
            ctx.member_views
                .get(&(structure, offset as i64))
                .and_then(|views| views.first())
        })
    else {
        return None;
    };
    Some((
        Place {
            text: match index {
                Expr::Const(0) => arrow(&name, &member.name, ctx),
                index => format!(
                    "{name}[{}].{}",
                    crate::render::expr::integer_sum(&index, ctx).text,
                    member.name
                ),
            },
            ty: member.ty.clone(),
        },
        member.width,
    ))
}

/// A pointer to a member of the structure a pointer points at, as the text,
/// the type it points to and the member's size: the member's address,
/// `&p->strm`, or an array, `p->codes`, which C takes as a pointer to its
/// first element. At offset 0 the address is the pointer's own, and a member
/// of unknown type has no type for its address.
pub(crate) fn member_pointer(addr: &Expr, ctx: &Ctx<'_>) -> Option<(Place, u64)> {
    let (pointer, base, offset) = if let Some((base, offset)) = member_address(addr, ctx) {
        (ctx.register(base, 64), Expr::reg(base, 64), offset)
    } else {
        let (base, offset) = held_member_address(addr)?;
        let Expr::Load { addr: slot, .. } = base else {
            return None;
        };
        (
            ctx.slots.get(&render_expr(slot, ctx))?.clone(),
            base.clone(),
            offset,
        )
    };
    if offset == 0 {
        return None;
    }
    let structure = pointee_of(&base, ctx)?;
    if ctx.arrays.contains_key(&structure) {
        return None;
    }
    if let Some(member) = ctx
        .ir
        .embedded_members
        .iter()
        .find(|member| member.structure == structure && member.offset == offset)
    {
        let place = Place {
            text: format!("&{}", arrow(&pointer, &member.name, ctx)),
            ty: member.ty.clone(),
        };
        return Some((place, member.width));
    }
    let member = ctx.members.get(&(structure, offset))?;
    let text = arrow(&pointer, &member.name, ctx);
    let place = match &member.ty {
        CType::Array(element) => Place {
            text,
            ty: element.as_ref().clone(),
        },
        CType::Void => return None,
        ty => Place {
            text: format!("&{text}"),
            ty: ty.clone(),
        },
    };
    Some((place, member.width))
}

/// The address of a field inside an element of an array of structures,
/// `&p[i].f_8`; the start of an element reads as `p + i`.
pub(crate) fn field_address(addr: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    if element_index(addr, ctx).is_some() {
        return None;
    }
    let Some((field, _)) = array_field(addr, ctx) else {
        return None;
    };
    Some(format!("&{}", field.text))
}

/// The structure the pointer `expr` points at: a register's, or a local's
/// the frame holds it in.
fn pointee_of(expr: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let Some(target) = pointer_target(expr, ctx) else {
        return None;
    };
    let CType::Named(name) = target else {
        return None;
    };
    name.strip_prefix("struct ").map(str::to_owned)
}

pub(super) fn pointer_target(expr: &Expr, ctx: &Ctx<'_>) -> Option<CType> {
    ctx.memo.target(expr, || pointer_target_anew(expr, ctx))
}

fn pointer_target_anew(expr: &Expr, ctx: &Ctx<'_>) -> Option<CType> {
    match expr {
        Expr::Const(address) => {
            let Some((base, _)) = ctx.globals.containing(*address) else {
                return None;
            };
            ctx.globals.target(base)
        }
        Expr::Select { then, els, .. } => {
            let target = match (then.as_ref(), els.as_ref()) {
                (Expr::Const(0), other) | (other, Expr::Const(0)) => {
                    return pointer_target(other, ctx);
                }
                _ => pointer_target(then, ctx),
            };
            if target == pointer_target(els, ctx) {
                target
            } else {
                None
            }
        }
        Expr::Reg { index, width } if ctx.whole_address(*width) => {
            ctx.element_types.get(index).cloned()
        }
        Expr::Load { addr, width, .. } if ctx.whole_address(width.saturating_mul(8)) => {
            if let Expr::Const(address) = addr.as_ref()
                && let Some((_, CType::Pointer(target))) =
                    ctx.globals.header_object(*address, *width)
            {
                return Some(*target);
            }
            if let Some(ty) = ctx
                .slots
                .get(&render_expr(addr, ctx))
                .and_then(|name| ctx.local_element_types.get(name))
            {
                return Some(ty.clone());
            }
            let Some(member) = member_access(addr, *width, ctx) else {
                return None;
            };
            let CType::Pointer(target) = member.ty else {
                return None;
            };
            Some(*target)
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            ..
        } => {
            let key = render_expr(expr, ctx);
            if ctx
                .local_parts
                .get(&key)
                .is_some_and(|part| !part.contains('&') || part.starts_with("(uint8_t *)&"))
            {
                return Some(CType::int(1, false));
            }
            if let Some(name) = ctx.slots.get(&key) {
                if let Some(target) = ctx.local_element_types.get(name) {
                    return Some(CType::pointer_to(target.clone()));
                }
                if let Some(precision) = ctx.local_floats.get(name) {
                    return Some(CType::Named(
                        match precision {
                            vlk_types::types::Precision::Single => "float",
                            vlk_types::types::Precision::Double => "double",
                        }
                        .into(),
                    ));
                }
                if let Some(width) = ctx.local_widths.get(name) {
                    return Some(CType::int(*width, ctx.signed_locals.contains(name)));
                }
            }
            // Indexed frame addresses are printed as offsets into byte arrays.
            if super::expr::local_plus_offset(expr, ctx).is_some() {
                return Some(CType::int(1, false));
            }
            if let Some((_, _, _, offset, base)) = element_terms(expr, ctx)
                && offset == 0
            {
                return pointer_target(base, ctx);
            }
            if let Some((member, _)) = member_pointer(expr, ctx) {
                return Some(member.ty);
            }
            if !ctx.arrays.is_empty()
                && let Some((field, _)) = array_field(expr, ctx)
            {
                return Some(field.ty);
            }
            let byte_target = |pointer: &Expr| {
                pointer_target(pointer, ctx)
                    .filter(|target| CType::pointer_to(target.clone()).pointee_size() == Some(1))
            };
            if let Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
            } = expr
                && !matches!(rhs.as_ref(), Expr::Const(_))
            {
                // A pointer less a pointer is a count, however little is known of either.
                return byte_target(lhs)
                    .filter(|_| !super::expr::print_value_at(rhs, ctx, 64, false).is_pointer());
            }
            let mut terms = Vec::new();
            sum_terms(expr, false, &mut terms);
            let mut bases = terms.iter().filter_map(|(term, negative)| {
                if super::expr::byte_pointer(term, ctx).is_some() {
                    Some((*term, *negative, 0))
                } else if let Some((_, size)) = element_pointer(term, ctx) {
                    Some((*term, *negative, size))
                } else {
                    // A register pointing to bytes, which C adds to unscaled.
                    matches!(term, Expr::Reg { .. })
                        .then(|| byte_target(term))
                        .flatten()
                        .map(|_| (*term, *negative, 1))
                }
            });
            let Some((base, false, size)) = bases.next() else {
                return None;
            };
            if bases.next().is_some() {
                return None;
            }
            if size == 1 {
                pointer_target(base, ctx)
            } else {
                Some(CType::int(1, false))
            }
        }
        _ => None,
    }
}

fn size_of(ty: &CType, ctx: &Ctx<'_>) -> Option<u64> {
    match ty {
        CType::Pointer(_) => Some(8),
        CType::Named(name) if name.starts_with("struct ") => {
            let Some(type_name) = name.strip_prefix("struct ") else {
                return None;
            };
            ctx.arrays.get(type_name).map(|layout| layout.size)
        }
        _ => CType::pointer_to(ty.clone()).pointee_size().map(u64::from),
    }
}

pub(crate) fn element_pointer(expr: &Expr, ctx: &Ctx<'_>) -> Option<(String, u64)> {
    match expr {
        Expr::Const(address) => {
            let Some((base, _)) = ctx.globals.containing(*address) else {
                return None;
            };
            let Some(target) = ctx.globals.target(base) else {
                return None;
            };
            let Some(size) = size_of(&target, ctx) else {
                return None;
            };
            let Some(name) = ctx.globals.object_pointer(base) else {
                return None;
            };
            Some((name, size))
        }
        Expr::Reg { index, width } if ctx.whole_address(*width) => {
            let name = ctx.register(*index, 64);
            let Some(target) = pointer_target(expr, ctx) else {
                return None;
            };
            let Some(size) = size_of(&target, ctx) else {
                return None;
            };
            Some((name, size))
        }
        Expr::Load { addr, width: 8, .. } => {
            let Some(target) = pointer_target(expr, ctx) else {
                return None;
            };
            let Some(size) = size_of(&target, ctx) else {
                return None;
            };
            if let Some(name) = ctx.slots.get(&render_expr(addr, ctx)) {
                return Some((name.clone(), size));
            }
            let Some(place) = member_access(addr, 8, ctx) else {
                return None;
            };
            let text = place.text;
            let text = if text.starts_with('*') {
                format!("({text})")
            } else {
                text
            };
            Some((text, size))
        }
        _ => None,
    }
}

/// An address through a pointer to elements, `p + i * size + k * size`, as
/// the pointer, the size of its elements, and the element index `i + k`,
/// which C scales by itself.
pub(crate) fn element_index(addr: &Expr, ctx: &Ctx<'_>) -> Option<(String, u64, Expr)> {
    let Some(terms) = element_terms(addr, ctx) else {
        return None;
    };
    match terms {
        (name, size, index, 0, _) => Some((name, size, index)),
        _ => None,
    }
}

pub(crate) fn plain_char_access(addr: &Expr, ctx: &Ctx<'_>) -> bool {
    element_terms(addr, ctx).is_some_and(|(name, size, _, offset, _)| {
        size == 1 && offset == 0 && ctx.plain_chars.contains(&name)
    })
}

/// An address through a pointer to elements, `p + i * size + c`, as the
/// pointer, the size of its elements, the element index `i + c / size`,
/// the byte offset `c % size` within that element, and the pointer's term.
fn element_terms<'e>(addr: &'e Expr, ctx: &Ctx<'_>) -> Option<(String, u64, Expr, u64, &'e Expr)> {
    let mut found = Vec::new();
    sum_terms(addr, false, &mut found);
    let mut bases = found
        .iter()
        .enumerate()
        .filter(|(_, (_, negative))| !negative)
        .filter_map(|(at, (term, _))| {
            let Some(pointer) = element_pointer(term, ctx) else {
                return None;
            };
            Some((at, pointer))
        });
    let Some((base_at, (base, size))) = bases.next() else {
        return None;
    };
    if bases.next().is_some() {
        return None;
    }
    let mut constant: u64 = match found[base_at].0 {
        Expr::Const(address) => ctx
            .globals
            .containing(*address)
            .map_or(0, |(_, offset)| offset),
        _ => 0,
    };
    let mut index: Option<Expr> = None;
    let mut add = |term: Expr| {
        index = Some(match index.take() {
            Some(sum) => Expr::bin(BinOp::Add, sum, term),
            None => term,
        });
    };
    for (at, (term, negative)) in found.iter().enumerate() {
        match term {
            _ if at == base_at => {}
            Expr::Const(value) if *negative => constant = constant.wrapping_sub(*value),
            Expr::Const(value) => constant = constant.wrapping_add(*value),
            _ if *negative => return None,
            other => {
                let (value, scale) = match other {
                    Expr::Bin {
                        op: BinOp::Mul,
                        lhs,
                        rhs,
                    } => match (lhs.as_ref(), rhs.as_ref()) {
                        (value, Expr::Const(scale)) | (Expr::Const(scale), value) => {
                            (value, *scale)
                        }
                        _ => (*other, 1),
                    },
                    Expr::Bin {
                        op: BinOp::Shl,
                        lhs,
                        rhs,
                    } => match rhs.as_ref() {
                        Expr::Const(shift) if *shift < 64 => (lhs.as_ref(), 1u64 << shift),
                        _ => (*other, 1),
                    },
                    _ => (*other, 1),
                };
                if scale % size != 0 {
                    if let Expr::Reg { index, width } = other
                        && ctx.whole_address(*width)
                        && ctx
                            .scaled_offsets
                            .get(index)
                            .is_some_and(|scale| scale.is_multiple_of(size))
                    {
                        add(Expr::bin(BinOp::DivS, (*other).clone(), Expr::Const(size)));
                        continue;
                    }
                    return None;
                }
                add(match scale / size {
                    1 => value.clone(),
                    step => Expr::bin(BinOp::Mul, value.clone(), Expr::Const(step)),
                });
            }
        }
    }
    let Some(size_signed) = i64::try_from(size).ok() else {
        return None;
    };
    let offset = (constant as i64).rem_euclid(size_signed) as u64;
    let steps = (constant as i64).div_euclid(size_signed);
    let index = match (index, steps) {
        (None, steps) if steps < 0 => Expr::Bin {
            op: BinOp::Sub,
            lhs: Box::new(Expr::Const(0)),
            rhs: Box::new(Expr::Const(steps.unsigned_abs())),
        },
        (None, steps) => Expr::Const(steps as u64),
        (Some(index), 0) => index,
        (Some(index), steps) if steps < 0 => {
            Expr::bin(BinOp::Sub, index, Expr::Const(steps.unsigned_abs()))
        }
        (Some(index), steps) => Expr::bin(BinOp::Add, index, Expr::Const(steps as u64)),
    };
    Some((base, size, index, offset, found[base_at].0))
}

#[cfg(test)]
mod tests;

/// A member through a pointer: one written as the address of an object,
/// `(&object)`, is the object's own member.
fn arrow(pointer: &str, member: &str, ctx: &Ctx<'_>) -> String {
    match object(pointer, ctx) {
        Some(object) => format!("{object}.{member}"),
        None => format!("{pointer}->{member}"),
    }
}

/// A whole expression, such as an argument: the address of an object,
/// `(&object)`, needs no parentheses there.
pub(super) fn whole(text: String, ctx: &Ctx<'_>) -> String {
    match object(&text, ctx) {
        Some(object) => format!("&{object}"),
        None => text,
    }
}

/// The object a pointer written `(&object)` points to, unless the name is
/// a view of a global, whose printed form stays for its declaration to
/// replace.
fn object<'t>(pointer: &'t str, ctx: &Ctx<'_>) -> Option<&'t str> {
    pointer
        .strip_prefix("(&")
        .and_then(|object| object.strip_suffix(')'))
        .filter(|object| {
            object
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
                && !ctx.globals.is_view(object)
        })
}
