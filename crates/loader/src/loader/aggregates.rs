use rustc_hash::{FxHashMap, FxHashSet};
use std::hash::Hash;
use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
use vlk_types::types::calls::{CallMember, TypeSource};
use vlk_types::types::{AbiIssue, CType, Convention, Definition, Member};

/// Whether a definition declares the bytes that the alignment of what
/// follows them leaves unused.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Padding {
    Declared,
    /// Left to the compiler, as a structure's members decide its registers.
    Implied,
}

impl Padding {
    /// Whether the bytes from `end` to `next` need no declaration, where
    /// what is at `next` has `alignment`.
    fn implied(self, end: u64, next: u64, alignment: Option<u64>) -> bool {
        self == Self::Implied
            && alignment
                .is_some_and(|alignment| end.checked_next_multiple_of(alignment) == Some(next))
    }
}

/// A part of the definition written for an aggregate.
pub(super) enum Part {
    Field {
        name: String,
        declaration: String,
        spelling: CType,
        ty: TypeSource,
        at: u64,
        width: u64,
        /// As the definitions written for the types it names lay it out.
        layout: Result<TypeLayout, AbiIssue>,
    },
    /// Bytes no declared member covers.
    Gap { at: u64, width: u64 },
}

impl Part {
    pub fn start(&self) -> u64 {
        let (Self::Field { at, .. } | Self::Gap { at, .. }) = self;
        *at
    }

    pub fn end(&self) -> u64 {
        let (Self::Field { width, .. } | Self::Gap { width, .. }) = self;
        self.start().saturating_add(*width)
    }
}

/// The structure or union whose definition is written.
#[derive(Clone, Copy)]
pub(super) struct Aggregate {
    pub union: bool,
    pub size: u64,
    /// That of its definition, where it is known.
    pub alignment: Option<u64>,
    pub padding: Padding,
}

/// The parts of the definition of `aggregate`, in order, from its members: a
/// field for each that can be declared, and a gap for a bit-field or a member
/// without a name or a type to write.
pub(super) fn arranged(members: Vec<Part>, aggregate: Aggregate) -> Vec<Part> {
    let Aggregate {
        union,
        size,
        padding,
        ..
    } = aggregate;
    let mut parts = Vec::new();
    let mut end = 0u64;
    let mut widest = 0u64;
    for mut member in members {
        let (at, width, alignment) = match &mut member {
            Part::Field {
                at, width, layout, ..
            } => (
                *at,
                *width,
                layout.as_ref().ok().and_then(|layout| layout.alignment),
            ),
            Part::Gap { .. } if union => continue,
            Part::Gap { at, width } => {
                *width = (*width).min(size.saturating_sub(*at));
                (*at, *width, None)
            }
        };
        if union {
            widest = widest.max(width);
            parts.push(member);
            continue;
        }
        // A bit-field may share bytes with the one before. An array without a
        // length takes no bytes, and those before it are written with what
        // follows.
        if at < end || width == 0 {
            continue;
        }
        if at > end && !padding.implied(end, at, alignment) {
            parts.push(Part::Gap {
                at: end,
                width: at - end,
            });
        }
        parts.push(member);
        end = at.saturating_add(width);
    }
    let rest = if union {
        let alignment = aggregate.alignment.unwrap_or(1);
        widest
            .checked_next_multiple_of(alignment)
            .is_some_and(|natural| natural < size)
    } else {
        size > end && !padding.implied(end, size, aggregate.alignment)
    };
    if rest {
        parts.push(Part::Gap {
            at: end,
            width: size - end,
        });
    }
    parts
}

/// The definition of the `aggregate` called `name`, and its members as the
/// comparison of two definitions takes them.
pub(super) fn definition(
    name: String,
    parts: Vec<Part>,
    aggregate: Aggregate,
    compatible_with: Vec<Convention>,
) -> Option<(Definition, Vec<CallMember>)> {
    let mut members = Vec::new();
    let mut call_members = Vec::new();
    let mut fields = Vec::new();
    let mut contains = Vec::new();
    for part in parts {
        match part {
            Part::Field {
                name,
                declaration,
                spelling,
                ty,
                at,
                width,
                ..
            } => {
                let mut contained = &spelling;
                while let CType::Array(element) = contained {
                    contained = element;
                }
                if let CType::Named(named) = contained
                    && is_aggregate(named)
                {
                    contains.push(named.clone());
                }
                fields.push(name.clone());
                members.push(declaration);
                call_members.push(CallMember::Field {
                    name,
                    ty,
                    offset: at,
                    bytes: width,
                });
            }
            Part::Gap { at, width } => {
                members.push(format!("uint8_t gap_0x{at:x}[0x{width:x}];"));
                call_members.push(CallMember::Bytes {
                    offset: at,
                    bytes: width,
                });
            }
        }
    }
    // A member may have the name of a gap.
    let gap = |part: &CallMember| match part {
        CallMember::Bytes { offset, .. } => fields.contains(&format!("gap_0x{offset:x}")),
        CallMember::Field { .. } => false,
    };
    if call_members.iter().any(gap) {
        return None;
    }
    let definition = Definition {
        name,
        members,
        fields,
        contains,
        size: aggregate.size,
        alignment: aggregate.alignment,
        compatible_with,
    };
    (!definition.members.is_empty()).then_some((definition, call_members))
}

/// Whether a type of this spelling is a structure or union.
pub(super) fn is_aggregate(spelling: &str) -> bool {
    spelling.starts_with("struct ") || spelling.starts_with("union ")
}

fn bytes(size: u64) -> TypeLayout {
    TypeLayout {
        size,
        alignment: Some(1),
        kind: LayoutKind::Array {
            element: Box::new(TypeLayout {
                size: 1,
                alignment: Some(1),
                kind: LayoutKind::Integer,
                trivial: true,
            }),
            count: size,
        },
        trivial: true,
    }
}

/// As the definition of these parts lays out the aggregate; a part it would
/// place elsewhere than the source makes it incompatible.
pub(super) fn laid_out(parts: Vec<Part>, original: &TypeLayout) -> Result<TypeLayout, AbiIssue> {
    let union = matches!(original.kind, LayoutKind::Union(_));
    let rounded = |value: u64, alignment: u64| {
        let value = value.checked_next_multiple_of(alignment);
        value.ok_or(AbiIssue::UnknownLayout)
    };
    let laid = parts.into_iter().map(|part| match part {
        Part::Field { at, layout, .. } => Ok((at, layout?)),
        Part::Gap { at, width } => Ok((at, bytes(width))),
    });
    let laid = laid.collect::<Result<Vec<_>, AbiIssue>>()?;
    let alignment = original.alignment.ok_or(AbiIssue::UnknownLayout)?;
    // A definition aligned to less than its members is written as packed, where each
    // follows the one before.
    let packed = (laid.iter()).any(|(_, layout)| layout.alignment > Some(alignment));
    let mut fields = Vec::new();
    let mut end = 0u64;
    for (at, layout) in laid {
        if layout.size == 0 {
            continue;
        }
        let own = layout.alignment.ok_or(AbiIssue::UnknownLayout)?;
        if !union && rounded(end, if packed { 1 } else { own })? != at {
            return Err(AbiIssue::IncompatibleDefinition);
        }
        let after = at.checked_add(layout.size);
        end = end.max(after.ok_or(AbiIssue::UnknownLayout)?);
        fields.push(LayoutField {
            bit_offset: at.checked_mul(8).ok_or(AbiIssue::UnknownLayout)?,
            bit_size: None,
            layout,
            defined: true,
        });
    }
    Ok(TypeLayout {
        size: rounded(end, alignment)?,
        alignment: Some(alignment),
        kind: if union {
            LayoutKind::Union(fields)
        } else {
            LayoutKind::Struct(fields)
        },
        trivial: original.trivial,
    })
}

/// The name of each structure and union, and the offset, name and type of
/// each field it declares.
pub(super) type StructureFields<T> = FxHashMap<T, (Option<String>, Vec<(u64, String, T)>)>;

/// The named fields of structures, by byte offset. A field that is itself a
/// structure or union names the fields inside it with a path, as `max.x`,
/// since an access reaches those.
#[derive(Default)]
pub(super) struct Members {
    /// Of the fields that share an offset, as in a union, the first.
    pub first: Vec<Member>,
    /// The structures and unions held by value, whose address a pointer to
    /// them takes.
    pub embedded: Vec<Member>,
    /// The fields `first` leaves out for another at the same offset.
    pub others: Vec<Member>,
}

/// What the fields of structures are read from.
pub(super) struct Walk<'a, T> {
    pub fields: &'a StructureFields<T>,
    /// The type an alias or a qualified type stands for.
    pub resolve: &'a dyn Fn(T) -> T,
    /// The spelling and the size of a type.
    pub describe: &'a dyn Fn(T) -> Option<(CType, u64)>,
    /// Counts one field; `None` past the limit.
    pub count: &'a dyn Fn() -> Option<()>,
}

/// A field at an offset, by its path; whether it is itself an aggregate.
type Flat<T> = Vec<(u64, String, T, bool)>;

impl<T: Copy + Eq + Hash> Walk<'_, T> {
    pub fn members(&self) -> Members {
        let mut found = Members::default();
        for (ty, (name, _)) in self.fields {
            let Some(structure) = name else {
                continue;
            };
            let mut flat = Vec::new();
            if self.flatten(*ty, 0, "", 0, &mut flat).is_none() {
                continue;
            }
            let mut seen = FxHashSet::default();
            for (offset, path, ty, aggregate) in flat {
                let Some((ty, width)) = (self.describe)(ty).filter(|(_, width)| *width > 0) else {
                    continue;
                };
                let Ok(signed) = i64::try_from(offset) else {
                    continue;
                };
                let list = if aggregate {
                    &mut found.embedded
                } else if seen.insert(offset) {
                    &mut found.first
                } else {
                    &mut found.others
                };
                list.push(Member {
                    structure: structure.clone(),
                    offset: signed,
                    name: path,
                    ty,
                    width,
                });
            }
        }
        for list in [&mut found.first, &mut found.embedded, &mut found.others] {
            list.sort_by(|a, b| (&a.structure, a.offset).cmp(&(&b.structure, b.offset)));
        }
        found
    }

    /// Adds to `out` the fields of `structure` at `base`, each named by its
    /// path from `prefix`; a field that is itself a structure is marked an
    /// aggregate and followed by its own fields, to four levels.
    fn flatten(
        &self,
        structure: T,
        base: u64,
        prefix: &str,
        depth: usize,
        out: &mut Flat<T>,
    ) -> Option<()> {
        let Some((_, list)) = self.fields.get(&structure) else {
            return Some(());
        };
        for (offset, name, ty) in list {
            (self.count)()?;
            let Some(at) = base.checked_add(*offset) else {
                continue;
            };
            let path = format!("{prefix}{name}");
            let inner = (self.resolve)(*ty);
            if self.fields.contains_key(&inner) && depth < 4 {
                out.push((at, path.clone(), *ty, true));
                self.flatten(inner, at, &format!("{path}."), depth + 1, out)?;
            } else {
                out.push((at, path, *ty, false));
            }
        }
        Some(())
    }
}
