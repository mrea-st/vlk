pub(super) mod roles;

use crate::render::expr::Ctx;
use crate::render::globals::View;
use crate::render::int::Printed;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::visit::{scaled, sum_terms};
use vlk_ir::ir::{BinOp, Expr};
use vlk_types::types::{CType, Precision};

/// `*(T *)(base + a * k1 + b * k2)`, with each scale a multiple of the
/// element size, indexes the table at `base` by `a * (k1 / size) + ...`:
/// a two-dimensional array reads as one row after another.
pub(crate) fn array_access(addr: &Expr, view: View, ctx: &Ctx<'_>) -> Option<Printed> {
    let size = view.width();
    let mut terms = Vec::new();
    let mut base = None;
    let mut work = vec![addr];
    while let Some(expr) = work.pop() {
        match crate::render::expr::as_pointer(expr, ctx) {
            Expr::Bin {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } => work.extend([lhs.as_ref(), rhs.as_ref()]),
            constant @ Expr::Const(..)
                if base.is_none()
                    && let Some(place) = constant.place().filter(|at| ctx.is_data(*at, 1)) =>
            {
                base = Some(place)
            }
            other => terms.push(other),
        }
    }
    let base = base?;
    if terms.is_empty() {
        return None;
    }
    let in_data = |address: u64| ctx.is_data(address, 1);
    // A constant that is the offset of a member of the structure another
    // term points at reaches that member, however it falls in the image. A
    // recovered structure shows it is one only by a field no data address
    // reaches, since its fields come from accesses such as this one.
    let member = |structure: String| {
        i64::try_from(base)
            .is_ok_and(|offset| ctx.members.contains_key(&(structure.clone(), offset)))
            && ctx
                .ir
                .types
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
    global_pointer(&Expr::address(base), view, ctx)?;
    let name = ctx.globals.array_pointer(base, view, 0);
    // Each term as an index and how many elements one step of it moves; a
    // 32-bit mask on a term that fits changes nothing.
    let steps = |term: &Expr| {
        let term = match term {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), Expr::Const(0xffff_ffff, _))
                && crate::render::expr::fits(lhs, 32, ctx) =>
            {
                lhs.as_ref()
            }
            other => other,
        };
        let (index, scale) = scaled(term);
        scale
            .is_multiple_of(size)
            .then(|| (index.clone(), scale / size))
    };
    let parts: Vec<(Expr, u64)> = match terms.iter().copied().map(steps).collect::<Option<_>>() {
        Some(value) => value,
        None => {
            let offset = terms
                .into_iter()
                .cloned()
                .reduce(|sum, term| Expr::bin(BinOp::Add, sum, term))?;
            let address = format!("(uintptr_t){}", whole(name));
            let text = format!(
                "*({} *)({address} + {})",
                view.ty(),
                crate::render::expr::integer_sum(&offset, ctx)
                    .address_integer()
                    .within(10, true)
                    .text
            );
            return Some(view.printed(text, 12));
        }
    };
    let index = parts
        .iter()
        .rev()
        .map(|(index, step)| match step {
            1 => index.clone(),
            step => Expr::bin(BinOp::Mul, index.clone(), Expr::number(*step)),
        })
        .reduce(|sum, term| Expr::bin(BinOp::Add, sum, term))?;
    let index = crate::render::expr::integer_sum(&index, ctx).address_integer();
    Some(view.printed(format!("{name}[{}]", index.text), 13))
}

pub(super) fn global_access(addr: &Expr, view: View, ctx: &Ctx<'_>) -> Option<String> {
    global_pointer(addr, view, ctx).map(|pointer| dereferenced(&pointer))
}

pub(super) fn global_pointer(addr: &Expr, view: View, ctx: &Ctx<'_>) -> Option<String> {
    let Expr::Const(address, _) = addr else {
        return None;
    };
    if !ctx.is_data(*address, 1) {
        return None;
    }
    Some(ctx.globals.pointer(*address, view))
}

/// `p`, `p + k` or `p - k` as a register index and byte offset.
fn member_address(addr: &Expr, ctx: &Ctx<'_>) -> Option<(RegisterIndex, i64)> {
    let base = |expr: &Expr| match expr {
        Expr::Reg { index, width } if ctx.whole_address(*width) => Some(*index),
        _ => None,
    };
    match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (pointer, Expr::Const(delta, _)) | (Expr::Const(delta, _), pointer) => {
                Some((base(pointer)?, *delta as i64))
            }
            _ => None,
        },
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (pointer, Expr::Const(delta, _)) => Some((base(pointer)?, -(*delta as i64))),
            _ => None,
        },
        pointer => Some((base(pointer)?, 0)),
    }
}

/// A pointer a frame slot holds, loaded whole, plus a constant.
fn held_member_address<'e>(addr: &'e Expr, ctx: &Ctx<'_>) -> Option<(&'e Expr, i64)> {
    let (base, offset) = match addr {
        Expr::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => match (lhs.as_ref(), rhs.as_ref()) {
            (base, Expr::Const(delta, _)) | (Expr::Const(delta, _), base) => (base, *delta as i64),
            _ => return None,
        },
        base => (base, 0),
    };
    matches!(base, Expr::Load { width, .. } if ctx.whole_address(width.saturating_mul(8)))
        .then_some((base, offset))
}

pub struct Layout {
    pub(crate) size: u64,
}

#[derive(Clone)]
pub(crate) struct Place {
    pub(crate) text: String,
    pub(crate) ty: CType,
    /// How tightly the text binds, as [`Printed::precedence`].
    pub(crate) strength: u8,
}

impl Place {
    /// A variable, a member or an element.
    pub(crate) fn named(text: String, ty: CType) -> Self {
        Self {
            text,
            ty,
            strength: 13,
        }
    }

    /// The address of `object`, which has the type.
    fn address(object: &str, ty: CType) -> Self {
        Self {
            text: format!("&{object}"),
            ty,
            strength: 12,
        }
    }

    /// What `pointer` points to.
    fn behind(pointer: &str, ty: CType) -> Self {
        Self {
            text: dereferenced(pointer),
            ty,
            strength: if object(pointer).is_some() { 13 } else { 12 },
        }
    }

    /// The place as the operand of `->` or `[]`.
    fn operand(self) -> String {
        if self.strength < 13 {
            format!("({})", self.text)
        } else {
            self.text
        }
    }

    pub(crate) fn integer(&self) -> Option<(u32, bool)> {
        self.ty.integer().filter(|_| !self.ty.is_bool())
    }

    pub(crate) fn precision(&self) -> Option<Precision> {
        self.ty.precision()
    }

    pub(crate) fn plain_char(&self) -> bool {
        self.ty.is_plain_char()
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
            && let Some(place) =
                Place::named(binding.object.clone(), ty.clone()).scalar(u64::from(width))
        {
            return Some(place);
        }
        if let Some(structure) = ty.as_ref().and_then(|ty| ty.structure())
            && let Some(member) = field_of(structure, offset, u64::from(width), ctx)
        {
            return Place::named(
                format!("{}.{}", binding.object, member.name),
                member.ty.clone(),
            )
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
    if let Expr::Const(address, _) = addr
        && let Some((pointer, ty)) = ctx.globals.whole_object(*address, width)
    {
        return Some(Place::behind(&pointer, ty));
    }
    if let Some(member) = object_access(addr, width, ctx) {
        return Some(member);
    }
    if crate::render::locals::offset_local(addr, vlk_arch::arch::stack_pointer(ctx.isa)).is_some()
        && let Some(address) = ctx
            .address_in_object(addr)
            .cloned()
            .or_else(|| super::expr::local_offset_integer(addr, ctx))
    {
        let ty = CType::int(width, false);
        return Some(Place::behind(&format!("({ty} *)({address})"), ty));
    }
    if width == 1
        && let Some(part) = ctx.address_in_object(addr)
        && !part.contains('&')
    {
        return Some(Place::behind(&format!("({part})"), CType::int(1, false)));
    }
    if let Some((name, element, index)) = element_index(addr, ctx)
        && element == u64::from(width)
    {
        let (_, _, _, _, base) = element_terms(addr, ctx)?;
        let ty = pointer_target(base, ctx)?;
        let place = match index {
            Expr::Const(0, _) => Place::behind(&name, ty),
            index => {
                let index = crate::render::expr::integer_sum(&index, ctx).text;
                Place::named(format!("{name}[{index}]"), ty)
            }
        };
        if let Some(place) = place.scalar(u64::from(width)) {
            return Some(place);
        }
    }
    if let Some((place, field)) = array_field(addr, ctx)
        && field == u64::from(width)
    {
        return place.scalar(u64::from(width));
    }
    if let Some(place) = array_member(addr, width, ctx) {
        return Some(place);
    }
    if let Some((start, offset, structure)) = data_structure(addr, ctx)
        && !ctx.arrays.contains_key(&structure)
        && let Some(member) = field_of(&structure, offset as i64, u64::from(width), ctx)
        && let Some(pointer) = ctx.globals.object_pointer(start)
    {
        return Place::named(arrow(&pointer, member, ctx), member.ty.clone())
            .scalar(u64::from(width));
    }
    if let Some((base, offset)) = member_address(addr, ctx)
        && let Some(pointee) = pointee_of(&Expr::reg(base, 64), ctx)
        && !ctx.arrays.contains_key(&pointee)
        && let Some(member) = field_of(&pointee, offset, u64::from(width), ctx)
    {
        return Place::named(
            arrow(&ctx.register(base, 64), member, ctx),
            member.ty.clone(),
        )
        .scalar(u64::from(width));
    }
    if let Some((base, offset)) = held_member_address(addr, ctx)
        && let Expr::Load { addr: slot, .. } = base
        && let Some(name) = ctx.named_at(slot)
        && let Some(pointee) = pointee_of(base, ctx)
        && !ctx.arrays.contains_key(&pointee)
        && let Some(member) = field_of(&pointee, offset, u64::from(width), ctx)
    {
        return Place::named(arrow(name, member, ctx), member.ty.clone()).scalar(u64::from(width));
    }
    if let Some(ty) = pointer_target(addr, ctx)
        && matches!(ty, CType::Int { bytes, .. } if bytes == width)
    {
        let address = super::expr::print(addr, ctx, 64);
        if address.is_pointer() {
            return Some(Place::behind(&address.within(12, false).text, ty));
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
    let is_whole = terms.len() == 1;
    let mut base: Option<(&Expr, String)> = None;
    let mut constant: i64 = 0;
    let mut indexes: Vec<(Expr, u64)> = Vec::new();
    for (term, negative) in terms {
        if base.is_none()
            && !negative
            && (is_whole || term.place().is_some())
            && let Some((_, offset, structure)) = data_structure(term, ctx)
            && ctx.array_members.contains_key(&structure)
        {
            constant = constant.wrapping_add(offset as i64);
            base = Some((term, structure));
            continue;
        }
        if let Expr::Const(value, _) = term {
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
        let (value, scale) = scaled(term);
        // (i + c) * scale reaches c * scale past i * scale.
        let (value, inner) = match value {
            Expr::Reg { index, width }
                if ctx.whole_address(*width)
                    && let Some(inner) = ctx.known(*index).index_constant =>
            {
                (
                    Expr::bin(BinOp::Sub, value.clone(), Expr::number(inner)),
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
    let stride = match element.structure() {
        Some(name) => ctx.arrays.get(name)?.size,
        None => u64::from(element.integer()?.0 / 8),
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
            step => Expr::bin(BinOp::Mul, value, Expr::number(step)),
        };
        index = Some(match index {
            Some(sum) => Expr::bin(BinOp::Add, sum, term),
            None => term,
        });
    }
    let steps = (constant - start).div_euclid(size);
    let phase = (constant - start).rem_euclid(size);
    let index = match (index, steps) {
        (None, steps) => Expr::number(steps as u64),
        (Some(index), 0) => index,
        (Some(index), steps) if steps < 0 => {
            Expr::bin(BinOp::Sub, index, Expr::number(steps.unsigned_abs()))
        }
        (Some(index), steps) => Expr::bin(BinOp::Add, index, Expr::number(steps as u64)),
    };
    let pointer = match base {
        Expr::Reg { index, .. } => ctx.register(*index, 64),
        Expr::Load { addr, .. } => match ctx.named_at(addr) {
            Some(name) => name.clone(),
            None => member_access(addr, 8, ctx)?.operand(),
        },
        _ => {
            let (start, ..) = data_structure(base, ctx)?;
            ctx.globals.object_pointer(start)?
        }
    };
    let member = match object(&pointer) {
        Some(object) => format!("{object}.f_{start:x}"),
        None => format!("{pointer}->f_{start:x}"),
    };
    let array = format!(
        "{member}[{}]",
        crate::render::expr::integer_sum(&index, ctx).text
    );
    let place = match element.structure() {
        Some(name) => {
            let member = field_of(name, phase, u64::from(width), ctx)?;
            Place::named(format!("{array}.{}", member.name), member.ty.clone())
        }
        None if phase == 0 => Place::named(array, element.clone()),
        None => return None,
    };
    place.scalar(u64::from(width))
}

/// The datum the constant address `expr` is in where that is a structure or an array of them:
/// its start, how far into it the address is, and the structure. A number the code computed is
/// an address where memory is accessed there, but one term of a sum may be a distance.
pub(super) fn data_structure(expr: &Expr, ctx: &Ctx<'_>) -> Option<(u64, u64, String)> {
    let Expr::Const(address, _) = expr else {
        return None;
    };
    let (start, offset) = ctx.globals.containing(*address)?;
    let target = ctx.globals.target(start)?;
    Some((start, offset, target.structure()?.to_owned()))
}

/// The sum `expr` without its constant terms, and their total; None when nothing else
/// is left.
fn without_constant(expr: &Expr) -> Option<(Expr, i64)> {
    let mut terms = Vec::new();
    sum_terms(expr, false, &mut terms);
    let mut constant: i64 = 0;
    let mut rest: Option<Expr> = None;
    for (term, negative) in terms {
        if let Expr::Const(value, _) = term {
            constant = if negative {
                constant.wrapping_sub(*value as i64)
            } else {
                constant.wrapping_add(*value as i64)
            };
            continue;
        }
        rest = Some(match (rest, negative) {
            (None, false) => term.clone(),
            (None, true) => Expr::bin(BinOp::Sub, Expr::number(0), term.clone()),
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

/// A field that a byte is part of.
pub(crate) struct Around {
    pub(crate) addr: Expr,
    pub(crate) width: u8,
    /// How far the byte is from the start of the field.
    pub(crate) byte: u8,
}

/// The integer field of a structure that the byte at `addr` is part of, where nothing
/// names the byte itself.
pub(crate) fn field_around(addr: &Expr, ctx: &Ctx<'_>) -> Option<Around> {
    if member_access(addr, 1, ctx).is_some_and(|byte| byte.strength == 13)
        || ctx.variable_at(addr).is_some()
        || ctx.is_volatile(addr)
    {
        return None;
    }
    let (base, structure, offset) =
        if let Some((start, offset, structure)) = data_structure(addr, ctx) {
            (Expr::address(start), structure, offset as i64)
        } else if let Some((base, offset)) = member_address(addr, ctx) {
            let base = Expr::reg(base, 64);
            let structure = pointee_of(&base, ctx)?;
            (base, structure, offset)
        } else {
            let (base, offset) = held_member_address(addr, ctx)?;
            (base.clone(), pointee_of(base, ctx)?, offset)
        };
    let fields = [2u8, 4, 8].into_iter();
    fields
        .flat_map(|width| (0..width).map(move |byte| (width, byte)))
        .find_map(|(width, byte)| {
            let start = offset - i64::from(byte);
            field_of(&structure, start, width.into(), ctx)?;
            let addr = match &base {
                Expr::Const(address, _) => Expr::address(address.wrapping_add_signed(start)),
                base if start == 0 => base.clone(),
                base => Expr::bin(BinOp::Add, base.clone(), Expr::number(start as u64)),
            };
            let place = member_access(&addr, width, ctx)?;
            (place.integer().is_some() && !place.ty.is_volatile()).then_some(Around {
                addr,
                width,
                byte,
            })
        })
}

/// An address inside an element of an array of structures, as the field
/// there, `p[i].f_8` or `p->f_8`, and the field's width.
pub(crate) fn array_field(addr: &Expr, ctx: &Ctx<'_>) -> Option<(Place, u64)> {
    let (name, _, index, offset, base) = element_terms(addr, ctx)?;
    let structure = pointee_of(base, ctx)?;
    if !ctx.arrays.contains_key(&structure) {
        return None;
    }
    let member = ctx
        .members
        .get(&(structure.clone(), offset as i64))
        .or_else(|| {
            ctx.member_views
                .get(&(structure, offset as i64))
                .and_then(|views| views.first())
        })?;
    Some((
        Place::named(
            match index {
                Expr::Const(0, _)
                    if data_structure(base, ctx).is_none() || object(&name).is_some() =>
                {
                    arrow(&name, member, ctx)
                }
                index => format!(
                    "{name}[{}].{}",
                    crate::render::expr::integer_sum(&index, ctx).text,
                    member.name
                ),
            },
            member.ty.clone(),
        ),
        member.width,
    ))
}

/// A pointer to a member of the structure a pointer points at, as the text,
/// the type it points to and the member's size: the member's address,
/// `&p->strm`, or an array, `p->codes`, which C takes as a pointer to its
/// first element. At offset 0 the address is the pointer's own, and a member
/// of unknown type has no type for its address.
pub(crate) fn member_pointer(addr: &Expr, ctx: &Ctx<'_>) -> Option<(Place, u64)> {
    let (pointer, base, offset) = if let Some((start, offset, _)) = data_structure(addr, ctx) {
        let pointer = ctx.globals.object_pointer(start)?;
        (pointer, Expr::address(start), offset as i64)
    } else if let Some((base, offset)) = member_address(addr, ctx) {
        (ctx.register(base, 64), Expr::reg(base, 64), offset)
    } else {
        let (base, offset) = held_member_address(addr, ctx)?;
        let Expr::Load { addr: slot, .. } = base else {
            return None;
        };
        (ctx.named_at(slot)?.clone(), base.clone(), offset)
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
        .types
        .embedded_members
        .iter()
        .find(|member| member.structure == structure && member.offset == offset)
    {
        let place = Place::address(&arrow(&pointer, member, ctx), member.ty.clone());
        return Some((place, member.width));
    }
    let member = ctx.members.get(&(structure, offset))?;
    let text = arrow(&pointer, member, ctx);
    let place = match &member.ty {
        CType::Array(element) => Place::named(text, element.as_ref().clone()),
        CType::Void => return None,
        ty => Place::address(&text, ty.clone()),
    };
    Some((place, member.width))
}

/// The address of a field inside an element of an array of structures,
/// `&p[i].f_8`; the start of an element reads as `p + i`.
pub(crate) fn field_address(addr: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    if let Some((name, _, index, 0, base)) = element_terms(addr, ctx) {
        // The name of an array is no pointer to add to where numbers are.
        data_structure(base, ctx)?;
        let index = crate::render::expr::integer_sum(&index, ctx).text;
        return Some(format!("&{name}[{index}]"));
    }
    let (field, _) = array_field(addr, ctx)?;
    Some(format!("&{}", field.text))
}

/// The structure the pointer `expr` points at: a register's, or a local's
/// the frame holds it in.
pub(super) fn pointee_of(expr: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    pointer_target(expr, ctx)?.structure().map(str::to_owned)
}

pub(super) fn pointer_target(expr: &Expr, ctx: &Ctx<'_>) -> Option<CType> {
    ctx.memo.target(expr, || pointer_target_anew(expr, ctx))
}

fn pointer_target_anew(expr: &Expr, ctx: &Ctx<'_>) -> Option<CType> {
    match expr {
        Expr::Const(address, _) => {
            let (base, _) = ctx.globals.containing(*address)?;
            ctx.globals.target(base)
        }
        Expr::Select(select) => {
            let target = match (&select.then, &select.els) {
                (Expr::Const(0, _), other) | (other, Expr::Const(0, _)) => {
                    return pointer_target(other, ctx);
                }
                _ => pointer_target(&select.then, ctx),
            };
            if target == pointer_target(&select.els, ctx) {
                target
            } else {
                None
            }
        }
        Expr::Reg { index, width } if ctx.whole_address(*width) => {
            ctx.known(*index).element.clone()
        }
        Expr::Load { addr, width, .. } if ctx.whole_address(width.saturating_mul(8)) => {
            if let Expr::Const(address, _) = addr.as_ref()
                && let Some((_, CType::Pointer(target))) =
                    ctx.globals.whole_object(*address, *width)
            {
                return Some(*target);
            }
            if let Some(ty) = ctx.variable_at(addr).and_then(|variable| variable.target()) {
                return Some(ty.clone());
            }
            let member = member_access(addr, *width, ctx)?;
            let CType::Pointer(target) = member.ty else {
                return None;
            };
            Some(*target)
        }
        // The address of a local, masked to the bits of a pointer.
        Expr::Bin { op: BinOp::And, .. } if super::expr::local_plus_offset(expr, ctx).is_some() => {
            pointer_target(super::expr::as_pointer(expr, ctx), ctx)
        }
        Expr::Bin {
            op: BinOp::Add | BinOp::Sub,
            ..
        } => {
            if let Some(target) = ctx.place(expr).and_then(|place| place.target.as_ref()) {
                return Some(target.clone());
            }
            if ctx
                .address_in_object(expr)
                .is_some_and(|part| !part.contains('&') || part.starts_with("(uint8_t *)&"))
            {
                return Some(CType::int(1, false));
            }
            if let Some(variable) = ctx.variable_at(expr) {
                if variable.ty.is_pointer() {
                    return Some(variable.ty.clone());
                }
                if let Some(precision) = variable.precision() {
                    return Some(CType::Named(precision.name().into()));
                }
                return Some(CType::int(variable.width, variable.signed()));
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
                pointer_target(pointer, ctx).filter(|target| target.size(8) == Some(1))
            };
            if let Expr::Bin {
                op: BinOp::Sub,
                lhs,
                rhs,
                ..
            } = expr
                && !matches!(rhs.as_ref(), Expr::Const(..))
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
    let pointer = vlk_arch::arch::pointer_bytes(ctx.isa);
    if ty.is_pointer() {
        return (pointer == 8).then_some(8);
    }
    match ty.structure() {
        Some(name) => ctx.arrays.get(name).map(|layout| layout.size),
        None => CType::pointer_to(ty.clone())
            .pointee_size(pointer)
            .map(u64::from),
    }
}

pub(crate) fn element_pointer(expr: &Expr, ctx: &Ctx<'_>) -> Option<(String, u64)> {
    match expr {
        Expr::Const(address, _) => {
            let (base, _) = ctx.globals.containing(*address)?;
            let target = ctx.globals.target(base)?;
            let size = size_of(&target, ctx)?;
            let name = ctx.globals.object_pointer(base)?;
            Some((name, size))
        }
        Expr::Reg { index, width } if ctx.whole_address(*width) => {
            let name = ctx.register(*index, 64);
            let target = pointer_target(expr, ctx)?;
            let size = size_of(&target, ctx)?;
            Some((name, size))
        }
        Expr::Load { addr, width, .. } if ctx.whole_address(width.saturating_mul(8)) => {
            let target = pointer_target(expr, ctx)?;
            let size = size_of(&target, ctx)?;
            if let Some(name) = ctx.named_at(addr) {
                return Some((name.clone(), size));
            }
            let place = member_access(addr, *width, ctx)?;
            Some((place.operand(), size))
        }
        _ => None,
    }
}

/// An address through a pointer to elements, `p + i * size + k * size`, as
/// the pointer, the size of its elements, and the element index `i + k`,
/// which C scales by itself.
pub(crate) fn element_index(addr: &Expr, ctx: &Ctx<'_>) -> Option<(String, u64, Expr)> {
    let terms = element_terms(addr, ctx)?;
    match terms {
        (name, size, index, 0, _) => Some((name, size, index)),
        _ => None,
    }
}

pub(crate) fn plain_char_access(addr: &Expr, ctx: &Ctx<'_>) -> bool {
    element_terms(addr, ctx).is_some_and(|(_, size, _, offset, pointer)| {
        size == 1
            && offset == 0
            && pointer_target(pointer, ctx).is_some_and(|target| target.is_plain_char())
    })
}

/// An address through a pointer to elements, `p + i * size + c`, as the
/// pointer, the size of its elements, the element index `i + c / size`,
/// the byte offset `c % size` within that element, and the pointer's term. Where a
/// pointer has 32 bits, C wraps the index as the masks to them do.
fn element_terms<'e>(addr: &'e Expr, ctx: &Ctx<'_>) -> Option<(String, u64, Expr, u64, &'e Expr)> {
    let mut found = Vec::new();
    let mut work = vec![(addr, false)];
    while let Some((term, negative)) = work.pop() {
        let sum = crate::render::expr::as_pointer(term, ctx);
        let mut terms = Vec::new();
        sum_terms(sum, negative, &mut terms);
        match terms.as_slice() {
            [_] => found.push((sum, negative)),
            _ => work.extend(terms.into_iter().rev()),
        }
    }
    let mut bases = found
        .iter()
        .enumerate()
        .filter(|(_, (_, negative))| !negative)
        .filter_map(|(at, (term, _))| {
            let pointer = element_pointer(term, ctx)?;
            Some((at, pointer))
        });
    let (base_at, (base, size)) = bases.next()?;
    if bases.next().is_some() {
        return None;
    }
    let mut constant: u64 = match found[base_at].0 {
        Expr::Const(address, _) => ctx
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
            Expr::Const(value, _) if *negative => constant = constant.wrapping_sub(*value),
            Expr::Const(value, _) => constant = constant.wrapping_add(*value),
            _ if *negative => return None,
            other => {
                let (value, scale) = scaled(other);
                if scale % size != 0 {
                    if let Expr::Reg { index, width } = other
                        && ctx.whole_address(*width)
                        && ctx
                            .scales
                            .of(*index)
                            .is_some_and(|scale| scale.is_multiple_of(size))
                    {
                        add(Expr::op(
                            BinOp::DivS,
                            *width,
                            (*other).clone(),
                            Expr::number(size),
                        ));
                        continue;
                    }
                    return None;
                }
                add(match scale / size {
                    1 => value.clone(),
                    step => Expr::bin(BinOp::Mul, value.clone(), Expr::number(step)),
                });
            }
        }
    }
    let size_signed = i64::try_from(size).ok()?;
    let offset = (constant as i64).rem_euclid(size_signed) as u64;
    let steps = (constant as i64).div_euclid(size_signed);
    let index = match (index, steps) {
        (None, steps) => Expr::number(steps as u64),
        (Some(index), 0) => index,
        (Some(index), steps) if steps < 0 => {
            Expr::bin(BinOp::Sub, index, Expr::number(steps.unsigned_abs()))
        }
        (Some(index), steps) => Expr::bin(BinOp::Add, index, Expr::number(steps as u64)),
    };
    Some((base, size, index, offset, found[base_at].0))
}

/// A member through a pointer: one written as the address of an object,
/// `(&object)`, is the object's own member.
fn arrow(pointer: &str, member: &vlk_types::types::Member, ctx: &Ctx<'_>) -> String {
    ctx.members_printed
        .borrow_mut()
        .insert((member.structure.clone(), member.name.clone()));
    match object(pointer) {
        Some(object) => format!("{object}.{}", member.name),
        None => format!("{pointer}->{}", member.name),
    }
}

/// A whole expression, such as an argument: the address of an object,
/// `(&object)`, needs no parentheses there.
pub(super) fn whole(text: String) -> String {
    match object(&text) {
        Some(object) => format!("&{object}"),
        None => text,
    }
}

/// What `pointer` points to: the object itself for the address of one.
fn dereferenced(pointer: &str) -> String {
    match object(pointer) {
        Some(object) => object.to_owned(),
        None => format!("*{pointer}"),
    }
}

/// The object a pointer written `(&object)` or `&object` points to.
pub(super) fn object(pointer: &str) -> Option<&str> {
    pointer
        .strip_prefix("(&")
        .and_then(|object| object.strip_suffix(')'))
        .or_else(|| pointer.strip_prefix('&'))
        .filter(|object| {
            object
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
}

#[cfg(test)]
mod tests;
