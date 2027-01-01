//! Unions for bytes read and written at more than one width: the cell the
//! accesses share and the members that name each of them. Stack regions and
//! recovered structures declare their overlapping accesses this way.

use std::borrow::Cow;
use std::cmp::Reverse;

use super::CType;

/// The size of the aligned cell of one, two, four or eight bytes that the
/// overlapping accesses `group` (offset from the object's start, width)
/// fill, each a whole number of its widths into the object.
pub fn cell(group: &[(i64, u8)]) -> Option<u8> {
    let is_naturally_aligned =
        |offset: i64, width: u8| matches!(width, 1 | 2 | 4 | 8) && offset % i64::from(width) == 0;
    let start = group.iter().map(|(offset, _)| *offset).min()?;
    let stop = group
        .iter()
        .map(|(offset, width)| offset.saturating_add(i64::from(*width)))
        .max()?;
    let Ok(size) = u8::try_from(stop - start) else {
        return None;
    };
    (is_naturally_aligned(start, size)
        && group
            .iter()
            .all(|(offset, width)| is_naturally_aligned(*offset, *width)))
    .then_some(size)
}

#[derive(Clone, Copy)]
pub enum MemberIndex {
    Array,
    Scalar,
}

/// The member of a cell's union that names an access to a number of type `ty` at
/// `offset` into the cell: `as_u32` or `as_f64`, or `as_u32[1]` where accesses of that
/// width are read past the cell's start.
pub fn member(ty: &CType, offset: i64, indexed: MemberIndex) -> String {
    let (kind, bits) = match ty.integer() {
        Some((bits, true)) => ('i', bits),
        Some((bits, false)) => ('u', bits),
        None => ('f', 8 * bytes(ty)),
    };
    match indexed {
        MemberIndex::Array => format!("as_{kind}{bits}[{}]", offset / i64::from(bits / 8)),
        MemberIndex::Scalar => format!("as_{kind}{bits}"),
    }
}

/// The size of a number.
fn bytes(ty: &CType) -> u32 {
    ty.size(8).map_or(8, u32::from)
}

/// The declarations of a union's members, widest first, for the accesses
/// `views` (offset into a cell of `size` bytes, type) make.
pub fn members(size: u8, views: &[(i64, CType)]) -> Vec<String> {
    let mut members: Vec<(u32, String)> = Vec::new();
    for (_, ty) in views {
        let width = bytes(ty);
        let name = member(ty, 0, MemberIndex::Scalar);
        let declared = if is_indexed(views, ty) {
            format!("{ty} {name}[{}];", u32::from(size) / width)
        } else {
            format!("{ty} {name};")
        };
        if !members.iter().any(|(_, known)| *known == declared) {
            members.push((width, declared));
        }
    }
    members.sort_by_key(|(width, _)| std::cmp::Reverse(*width));
    members.into_iter().map(|(_, member)| member).collect()
}

/// Whether some view as wide as `ty` is past the start of its cell.
#[must_use]
pub fn is_indexed(views: &[(i64, CType)], ty: &CType) -> bool {
    let wide = |(offset, other): &(i64, CType)| *offset != 0 && bytes(other) == bytes(ty);
    views.iter().any(wide)
}

type Fields = Vec<(u64, CType)>;

/// The fields of a structure by the cells they share: those that overlap have one.
pub struct Cells<'f> {
    /// By offset, the widest first.
    fields: Cow<'f, [(u64, CType)]>,
    pointer: u8,
}

impl<'f> Cells<'f> {
    #[must_use]
    pub fn of(fields: &'f [(u64, CType)], pointer: u8) -> Self {
        let place = |(offset, ty): &(u64, CType)| (*offset, Reverse(width(ty, pointer)));
        let mut fields = Cow::Borrowed(fields);
        if !fields.is_sorted_by_key(place) {
            fields.to_mut().sort_by_key(place);
        }
        Self { fields, pointer }
    }

    /// Where each begins, its bytes and its fields.
    pub fn iter(&self) -> impl Iterator<Item = (u64, u64, &[(u64, CType)])> {
        let mut left = &*self.fields;
        std::iter::from_fn(move || {
            let (start, ty) = left.first()?;
            let bytes = |(offset, ty): &(u64, CType)| {
                let end = offset.saturating_add(width(ty, self.pointer));
                end.saturating_sub(*start)
            };
            let mut size = width(ty, self.pointer).min(u64::MAX - start);
            let mut count = 1;
            while let Some(field) = left.get(count)
                && field.0 < start.saturating_add(size)
            {
                size = size.max(bytes(field));
                count += 1;
            }
            let (cell, rest) = left.split_at(count);
            left = rest;
            Some((*start, size, cell))
        })
    }
}

fn width(ty: &CType, pointer: u8) -> u64 {
    ty.size(pointer).map_or(0, u64::from)
}

pub fn cells(fields: &[(u64, CType)], pointer: u8) -> Vec<(u64, u64, Fields)> {
    (Cells::of(fields, pointer).iter())
        .map(|(start, size, fields)| (start, size, fields.to_vec()))
        .collect()
}
