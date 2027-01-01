//! Arrays inside a recovered structure: accesses at a fixed offset plus a scaled index
//! reach the elements of an array member, whose element size the scale gives.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use vlk_types::types::unions::{Cells, cell};
use vlk_types::types::{CType, Structure};

use super::Shown;

/// An access through the structure's pointer at `constant` plus an index scaled by
/// `stride`, or by an unknown multiple when `stride` is 0.
pub(in crate::analysis) struct Indexed {
    pub(in crate::analysis) constant: u64,
    pub(in crate::analysis) width: u8,
    pub(in crate::analysis) stride: u64,
    pub(in crate::analysis) shown: Shown,
}

/// An array inside a structure: where it starts, the size of its elements, the fields
/// read in them and how many elements the constant parts of the accesses reach. An
/// index says nothing of how many there are: the array extends to the next member.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ArrayMember {
    pub offset: u64,
    pub stride: u64,
    pub fields: Vec<(u64, CType)>,
    pub reach: u64,
}

impl ArrayMember {
    /// Where the elements the accesses reach end.
    pub(crate) fn end(&self) -> u64 {
        self.offset
            .saturating_add(self.stride.saturating_mul(self.reach))
    }
}

/// How many elements of `stride` bytes the array at `offset` in `structure` declares:
/// those that fit before the next member or the end of a structure of known size, or
/// None for a flexible array member.
pub fn extent(structure: &Structure, offset: u64, stride: u64) -> Option<u64> {
    let bound = structure
        .fields
        .iter()
        .map(|(start, _)| *start)
        .filter(|start| *start > offset)
        .min()
        .or(structure.size)?;
    Some(bound.saturating_sub(offset) / stride.max(1))
}

/// A structure's layout: its fields at fixed offsets and the arrays inside it.
#[derive(Debug, Clone, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub struct Layout {
    pub fields: Vec<(u64, CType)>,
    pub arrays: Vec<ArrayMember>,
    /// The offsets, ascending, of the bytes among the fields of which the code only tests
    /// bits. Each may be a byte of a wider integer.
    pub(in crate::analysis) tested: Vec<u64>,
}

impl Layout {
    pub(crate) fn scalars(fields: Vec<(u64, CType)>) -> Self {
        Layout {
            fields,
            ..Layout::default()
        }
    }

    /// The same with those of `tested` that are the offset of a field of one byte.
    pub(in crate::analysis) fn with_tested(mut self, tested: Vec<u64>) -> Self {
        self.tested = tested;
        let bytes = |offset| (self.fields.iter()).any(|(at, ty)| *at == offset && is_byte(ty));
        self.tested.retain(|offset| bytes(*offset));
        self
    }

    /// Whether the code only tests bits of the field `ty` at `offset`.
    fn only_tests(&self, offset: u64, ty: &CType) -> bool {
        is_byte(ty) && self.tested.binary_search(&offset).is_ok()
    }

    /// Whether one of its fields is a wider integer that the byte at `offset` is in.
    fn has_around(&self, offset: u64) -> bool {
        self.fields.iter().any(|field| is_around(field, offset))
    }

    /// The structure `name` declares for this layout, and before it those of the
    /// elements of its arrays that hold more than one scalar.
    pub fn declare(
        &self,
        name: &str,
        size: Option<u64>,
        elements: Vec<RegisterIndex>,
    ) -> (Structure, Vec<Structure>) {
        let mut fields = self.fields.clone();
        let mut inner = Vec::new();
        for array in &self.arrays {
            let element = match array.fields.as_slice() {
                [(0, number)] if number_bytes(number).map(u64::from) == Some(array.stride) => {
                    number.clone()
                }
                _ => {
                    let element = element_name(name, array.offset);
                    inner.push(Structure {
                        name: element.clone(),
                        fields: array.fields.clone(),
                        size: Some(array.stride),
                        elements: Vec::new(),
                        names: Default::default(),
                    });
                    CType::Named(format!("struct {element}"))
                }
            };
            fields.push((array.offset, CType::Array(Box::new(element))));
        }
        fields.sort_by_key(|(offset, _)| *offset);
        (
            Structure {
                name: name.to_owned(),
                fields,
                size,
                elements,
                names: Default::default(),
            },
            inner,
        )
    }

    /// The layout `structure` declares, with the elements of its arrays from `known`.
    pub fn of(structure: &Structure, known: &[Structure]) -> Option<Self> {
        let mut layout = Layout::default();
        for (offset, ty) in &structure.fields {
            let CType::Array(element) = ty else {
                layout.fields.push((*offset, ty.clone()));
                continue;
            };
            let (stride, fields) = match element.as_ref() {
                number if let Some(bytes) = number_bytes(number) => {
                    (u64::from(bytes), vec![(0, number.clone())])
                }
                CType::Named(name) => {
                    let name = name.strip_prefix("struct ")?;
                    let element = known.iter().find(|known| known.name == name)?;
                    (element.size?, element.fields.clone())
                }
                _ => return None,
            };
            layout.arrays.push(ArrayMember {
                offset: *offset,
                stride,
                fields,
                reach: extent(structure, *offset, stride).unwrap_or(1),
            });
        }
        Some(layout)
    }

    /// Whether both declare the same members, whatever elements their accesses reach.
    pub(crate) fn declares_as(&self, other: &Layout) -> bool {
        self.fields == other.fields
            && self.arrays.len() == other.arrays.len()
            && self.arrays.iter().zip(&other.arrays).all(|(ours, theirs)| {
                (ours.offset, ours.stride, &ours.fields)
                    == (theirs.offset, theirs.stride, &theirs.fields)
            })
    }

    /// Whether all it has are values of so many `bytes` at whole multiples of that.
    pub(crate) fn is_array_of(&self, bytes: u64, pointer: u8) -> bool {
        let mut fields = self.fields.iter();
        fields.all(|(offset, ty)| offset % bytes == 0 && width_or_zero(ty, pointer) == bytes)
            && self.arrays.iter().all(|array| array.stride == bytes)
    }

    /// Whether it has a value of so many `bytes` at `offset`.
    pub(crate) fn has(&self, offset: u64, bytes: u64, pointer: u8) -> bool {
        let mut fields = self.fields.iter();
        fields.any(|(start, ty)| *start == offset && width_or_zero(ty, pointer) == bytes)
    }

    /// Where the last of its members ends.
    pub(crate) fn end(&self, pointer: u8) -> u64 {
        let fields = self.fields.iter();
        let fields = fields.map(|(offset, ty)| offset.saturating_add(width_or_zero(ty, pointer)));
        fields
            .chain(self.arrays.iter().map(ArrayMember::end))
            .max()
            .unwrap_or(0)
    }

    /// How many members the structure declares.
    pub(crate) fn members(&self, pointer: u8) -> usize {
        Cells::of(&self.fields, pointer).iter().count() + self.arrays.len()
    }
}

/// The tag of the element structure of the array at `offset` in structure `name`.
pub fn element_name(name: &str, offset: u64) -> String {
    format!("{name}_e{offset:x}")
}

/// Places the indexed accesses as arrays, each starting at its lowest access. Fixed
/// fields inside the first element of one are fields of its elements, while one in a
/// later element the accesses reach contradicts the array. An access that fits no array
/// is left out.
pub(in crate::analysis) fn place(
    indexed: &[Indexed],
    fields: &mut BTreeMap<(u64, u8), Shown>,
) -> Vec<ArrayMember> {
    // A byte read at an index scaled elsewhere is an element of a byte array.
    let mut strides: BTreeMap<u64, Vec<&Indexed>> = BTreeMap::new();
    for access in indexed {
        let stride = match access.stride {
            0 if access.width == 1 => 1,
            0 => continue,
            stride => stride,
        };
        if access.constant >= 1 << 31 || u64::from(access.width) > stride {
            continue;
        }
        strides.entry(stride).or_default().push(access);
    }
    let mut arrays: Vec<ArrayMember> = Vec::new();
    let mut groups: Vec<(u64, u64, Vec<&Indexed>)> = strides
        .into_iter()
        .filter_map(|(stride, accesses)| {
            let start = accesses.iter().map(|access| access.constant).min()?;
            Some((start, stride, accesses))
        })
        .collect();
    groups.sort_by_key(|(start, stride, _)| (*start, *stride));
    for (start, stride, accesses) in groups {
        let mut element: BTreeMap<(u64, u8), Shown> = BTreeMap::new();
        for access in &accesses {
            let phase = (access.constant - start) % stride;
            let known = element.entry((phase, access.width)).or_default();
            *known = access.shown.max(*known);
        }
        let first: Vec<(u64, u8)> = fields
            .range((start, 0)..(start.saturating_add(stride), 0))
            .map(|(key, _)| *key)
            .collect();
        for (offset, width) in &first {
            let known = element.entry((offset - start, *width)).or_default();
            *known = fields[&(*offset, *width)].max(*known);
        }
        let reach = accesses
            .iter()
            .map(|access| (access.constant - start) / stride + 1)
            .max()
            .unwrap_or(1);
        let end = start.saturating_add(stride.saturating_mul(reach));
        let crossed = fields
            .range((start.saturating_add(stride), 0)..(end, 0))
            .next()
            .is_some();
        let previous_end = arrays.last().map_or(0, ArrayMember::end);
        let Some(settled) = super::settle(&element).filter(|settled| {
            // The fields of an element sit where C would place them.
            !crossed
                && start >= previous_end
                && alignment(settled, &[], Some(stride), 0)
                    .is_some_and(|alignment| start.is_multiple_of(alignment))
        }) else {
            continue;
        };
        for key in first {
            fields.remove(&key);
        }
        arrays.push(ArrayMember {
            offset: start,
            stride,
            fields: settled,
            reach,
        });
    }
    arrays
}

/// Adds a field to the evidence of the others: a field read at the same width is
/// signed when one of them extends its sign and a float when one computes with it, and
/// one read as a pointer elsewhere is that pointer when it is as wide as `pointer`, the
/// target's pointer, while a different width there conflicts.
fn view(fields: &mut Vec<(u64, CType)>, offset: u64, ty: &CType, pointer: u8) -> bool {
    match fields.binary_search_by_key(&offset, |(known, _)| *known) {
        Ok(at) => view_as(&mut fields[at].1, ty, pointer),
        Err(at) => {
            fields.insert(at, (offset, ty.clone()));
            true
        }
    }
}

fn view_as(known: &mut CType, ty: &CType, pointer: u8) -> bool {
    match (known, ty) {
        (
            CType::Int {
                bytes: known,
                signed: known_signed,
            },
            CType::Int { bytes, signed },
        ) if known == bytes => {
            *known_signed |= signed;
            true
        }
        (CType::Pointer(_), word) if word_wide(word, pointer) => true,
        (known, CType::Pointer(_)) if word_wide(known, pointer) => {
            *known = ty.clone();
            true
        }
        (known, ty) if number_bytes(known).is_some() && number_bytes(known) == number_bytes(ty) => {
            if ty.precision().is_some() {
                *known = ty.clone();
            }
            true
        }
        (known, ty) => known == ty,
    }
}

/// Whether [`view`] of a field known as `known` as a `ty` leaves it as it is.
fn viewed(known: &CType, ty: &CType, pointer: u8) -> bool {
    match (known, ty) {
        (
            CType::Int {
                bytes: known,
                signed: known_signed,
            },
            CType::Int { bytes, signed },
        ) if known == bytes => *known_signed || !signed,
        (CType::Pointer(_), word) if word_wide(word, pointer) => true,
        (known, CType::Int { bytes, .. }) if known.precision().is_some() => {
            number_bytes(known) == Some(*bytes)
        }
        (known, ty) => known == ty,
    }
}

fn is_byte(ty: &CType) -> bool {
    matches!(ty, CType::Int { bytes: 1, .. })
}

fn is_around((start, ty): &(u64, CType), offset: u64) -> bool {
    ty.integer().is_some_and(|(bits, _)| {
        bits > 8 && *start <= offset && offset - start < u64::from(bits / 8)
    })
}

fn word_wide(ty: &CType, pointer: u8) -> bool {
    number_bytes(ty) == Some(pointer)
}

/// The size of an integer or a float.
fn number_bytes(ty: &CType) -> Option<u8> {
    match ty {
        CType::Int { bytes, .. } => Some(*bytes),
        _ => ty.precision().map(|precision| precision.bits() / 8),
    }
}

fn width(ty: &CType, pointer: u8) -> Option<u64> {
    match ty {
        CType::Pointer(_) => Some(u64::from(pointer)),
        CType::Int { bytes, .. } => Some(u64::from(*bytes)),
        other => number_bytes(other)
            .map(u64::from)
            .or_else(|| other.integer().map(|(bits, _)| u64::from(bits / 8))),
    }
}

impl Layout {
    pub fn is_empty(&self) -> bool {
        self.fields.is_empty() && self.arrays.is_empty()
    }

    /// Whether it reads one scalar at offset 0 and nothing else, as a pointer to the
    /// first member of a larger structure does.
    pub(crate) fn first_member_only(&self) -> bool {
        self.arrays.is_empty()
            && !self.fields.is_empty()
            && self.fields.iter().all(|(offset, _)| *offset == 0)
    }

    /// Whether a layout [`Self::merged`] gave holds all the evidence of `other`, so that
    /// merging them gives it again.
    pub(crate) fn includes(&self, other: &Layout, pointer: u8) -> bool {
        let array_at = |offset: u64| {
            let after = self.arrays.partition_point(|array| array.offset <= offset);
            self.arrays[..after].last()
        };
        let shown = |fields: &[(u64, CType)], offset: u64, ty: &CType| {
            fields
                .iter()
                .any(|(known, known_ty)| *known == offset && viewed(known_ty, ty, pointer))
        };
        other.arrays.iter().all(|array| {
            array_at(array.offset).is_some_and(|known| {
                known.offset == array.offset
                    && known.stride == array.stride
                    && known.reach >= array.reach
                    && (array.fields.iter()).all(|(offset, ty)| shown(&known.fields, *offset, ty))
            })
        }) && other.fields.iter().all(|(offset, ty)| {
            match array_at(*offset).filter(|array| offset - array.offset < array.stride) {
                Some(array) => shown(&array.fields, offset - array.offset, ty),
                None if other.only_tests(*offset, ty) => {
                    shown(&self.fields, *offset, ty)
                        || self.has_around(*offset) && !other.has_around(*offset)
                }
                None => shown(&self.fields, *offset, ty) && !self.only_tests(*offset, ty),
            }
        })
    }

    /// Both layouts' evidence together, or None where they conflict: different widths
    /// or strides at one offset, members that overlap or that C would place elsewhere,
    /// or members past the element size of an array of them. A union one of them reads
    /// stays a union where the other reads one of its views or none. A byte of which one
    /// only tests bits is part of a wider integer the other reads there.
    pub(crate) fn merged(&self, other: &Layout, size: Option<u64>, pointer: u8) -> Option<Layout> {
        let mut arrays: Vec<ArrayMember> = Vec::with_capacity(self.arrays.len());
        for array in self.arrays.iter().chain(&other.arrays) {
            let at = arrays
                .binary_search_by_key(&array.offset, |known| known.offset)
                .unwrap_or_else(|at| {
                    let fields = Vec::with_capacity(array.fields.len());
                    let first = ArrayMember {
                        fields,
                        reach: 1,
                        ..*array
                    };
                    arrays.insert(at, first);
                    at
                });
            let known = &mut arrays[at];
            if known.stride != array.stride {
                return None;
            }
            known.reach = known.reach.max(array.reach);
            for (offset, ty) in &array.fields {
                if !view(&mut known.fields, *offset, ty, pointer) {
                    return None;
                }
            }
        }
        let mut fields: Vec<(u64, CType)> = Vec::with_capacity(self.fields.len());
        let mut ours = 0;
        for (side, (offset, ty)) in self
            .fields
            .iter()
            .map(|field| (0, field))
            .chain(other.fields.iter().map(|field| (1, field)))
        {
            // A field inside the first element of an array is a field of its elements.
            let after = arrays.partition_point(|array| array.offset <= *offset);
            if let Some(array) = arrays[..after]
                .last_mut()
                .filter(|array| offset - array.offset < array.stride)
            {
                let within = offset - array.offset;
                if !view(&mut array.fields, within, ty, pointer) {
                    return None;
                }
                continue;
            }
            let (from, beside) = if side == 0 {
                (self, other)
            } else {
                (other, self)
            };
            let tested = from.only_tests(*offset, ty);
            if tested && beside.has_around(*offset) && !from.has_around(*offset) {
                continue;
            }
            let width = width(ty, pointer)?;
            if side == 0 {
                fields.push((*offset, ty.clone()));
                ours += 1;
                continue;
            }
            let overlapping = |field: &(u64, CType)| {
                let (known, ty) = field;
                *known < offset.saturating_add(width)
                    && width_or_zero(ty, pointer).saturating_add(*known) > *offset
                    && !(tested && is_around(field, *offset))
            };
            let same = fields.iter().position(|(known, known_ty)| {
                *known == *offset && width_or_zero(known_ty, pointer) == width
            });
            match same {
                Some(at) => {
                    if !view_as(&mut fields[at].1, ty, pointer) {
                        return None;
                    }
                }
                None if fields[..ours].iter().any(overlapping) => return None,
                None => fields.push((*offset, ty.clone())),
            }
        }
        fields.sort_by_key(|(offset, ty)| (*offset, std::cmp::Reverse(width_or_zero(ty, pointer))));
        let mut tested = [self.tested.as_slice(), &other.tested].concat();
        tested.sort_unstable();
        tested.dedup();
        let whole = |side: &Layout, offset| {
            let mut fields = side.fields.iter();
            fields.any(|(at, ty)| *at == offset && is_byte(ty) && !side.only_tests(offset, ty))
        };
        tested.retain(|offset| !whole(self, *offset) && !whole(other, *offset));
        let layout = Layout {
            fields,
            arrays,
            tested: Vec::new(),
        }
        .with_tested(tested);
        layout.placed(size, pointer).then_some(layout)
    }

    /// Whether every member sits where C would place it, none overlapping another but
    /// in a union cell, all within `size` when it is known.
    pub(crate) fn placed(&self, size: Option<u64>, pointer: u8) -> bool {
        self.alignment(size, pointer).is_some()
    }

    /// The alignment of a structure whose members are [`Layout::placed`].
    fn alignment(&self, size: Option<u64>, pointer: u8) -> Option<u64> {
        alignment(&self.fields, &self.arrays, size, pointer)
    }

    /// Whether some of its fields overlap.
    pub(super) fn has_union(&self, pointer: u8) -> bool {
        Cells::of(&self.fields, pointer).iter().count() < self.fields.len()
    }
}

fn width_or_zero(ty: &CType, pointer: u8) -> u64 {
    width(ty, pointer).unwrap_or(0)
}

fn alignment(
    fields: &[(u64, CType)],
    arrays: &[ArrayMember],
    size: Option<u64>,
    pointer: u8,
) -> Option<u64> {
    let cells = Cells::of(fields, pointer);
    let mut spans: Vec<(u64, u64, u64)> = Vec::with_capacity(fields.len() + arrays.len());
    for (start, span, fields) in cells.iter() {
        let width = |ty| u8::try_from(width(ty, pointer)?).ok();
        let alignment = match fields {
            [(_, ty)] => width(ty)?,
            _ => {
                let views = (fields.iter())
                    .map(|(offset, ty)| {
                        Some((i64::try_from(offset.checked_sub(start)?).ok()?, width(ty)?))
                    })
                    .collect::<Option<Vec<(i64, u8)>>>()?;
                cell(&views)?
            }
        };
        spans.push((start, span, u64::from(alignment)));
    }
    for array in arrays {
        let alignment = alignment(&array.fields, &[], Some(array.stride), pointer)?;
        spans.push((array.offset, array.end() - array.offset, alignment));
    }
    spans.sort_unstable();
    let mut end = 0;
    for (offset, span, alignment) in &spans {
        if *offset < end || !offset.is_multiple_of(*alignment) {
            return None;
        }
        end = offset.checked_add(*span)?;
    }
    let alignment = spans.iter().map(|(_, _, alignment)| *alignment).max();
    let alignment = alignment.unwrap_or(1);
    size.is_none_or(|size| end <= size && size.is_multiple_of(alignment))
        .then_some(alignment)
}
