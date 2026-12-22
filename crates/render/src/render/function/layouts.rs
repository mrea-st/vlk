//! The layout of printed structures. The code beside them computes with the target's
//! offsets, so a definition must give every member its place there on any host.

use super::{CType, declaration};
use vlk_types::types::{Definition, Member};

/// The type a member is declared with. A pointer narrower than the host's is the word that
/// holds it.
pub(super) fn held(ty: &CType, pointer: u8) -> CType {
    match ty {
        CType::Pointer(_) if pointer == 4 => CType::U32,
        CType::Array(element) => CType::Array(Box::new(held(element, pointer))),
        _ => ty.clone(),
    }
}

/// Whether `structure` is a COM interface or its table of methods. Their members are only
/// ever reached by name, `p->lpVtbl->Method(p)`, so they stay the pointers C calls through.
pub(super) fn called_by_name<'a>(
    mut members: impl Iterator<Item = &'a Member>,
    structure: &str,
) -> bool {
    members.any(|member| {
        member.offset == 0
            && member.name == "lpVtbl"
            && (member.structure == structure || member.ty.pointee_struct() == Some(structure))
    })
}

/// The declaration of the member `name` of type `ty`, with the type of a pointer that is
/// declared as a word beside it.
pub(super) fn member(ty: &CType, name: &str, pointer: u8) -> String {
    let field = name.split('[').next().unwrap_or(name);
    written_member(&format!("{};", declaration(ty, name)), field, pointer)
}

/// As `member`, of the declaration `text` of `field`.
fn written_member(text: &str, field: &str, pointer: u8) -> String {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let place = (pointer == 4 && text.contains('*'))
        .then(|| {
            text.match_indices(field).find(|(at, _)| {
                let before = &text[..*at];
                let qualified = before.trim_end();
                !before.ends_with(word)
                    && !text[at + field.len()..].starts_with(word)
                    && (qualified.ends_with('*')
                        || ["const", "volatile", "restrict"].iter().any(|word| {
                            qualified
                                .strip_suffix(word)
                                .is_some_and(|rest| rest.trim_end().ends_with('*'))
                        }))
            })
        })
        .flatten();
    let Some((at, _)) = place else {
        return text.to_owned();
    };
    let after = &text[at + field.len()..];
    let mut counts = 0;
    while after[counts..].starts_with('[')
        && let Some(end) = after[counts..].find(']')
    {
        counts += end + 1;
    }
    let ty = format!("{}{}", &text[..at], after[counts..].trim_end_matches(';'));
    format!(
        "uint32_t {field}{}; /* {} */",
        &after[..counts],
        ty.trim_end()
    )
}

/// The alignment this host gives a member of type `ty`.
fn alignment(ty: &CType, layouts: &Layouts<'_>, depth: usize) -> u64 {
    match ty {
        CType::Array(element) => alignment(element, layouts, depth),
        CType::Named(name) if name.starts_with("struct ") || name.starts_with("union ") => layouts
            .definitions
            .iter()
            .find(|definition| definition.name == *name)
            .filter(|_| depth > 0)
            .map_or(1, |definition| layouts.alignment(definition, depth - 1)),
        _ => scalar_alignment(ty, layouts.pointer),
    }
}

/// The alignment this host gives a scalar, which is its size.
pub(super) fn scalar_alignment(ty: &CType, pointer: u8) -> u64 {
    if ty.is_pointer() {
        return u64::from(pointer);
    }
    ty.integer()
        .map(|(bits, _)| u64::from(bits / 8))
        .or_else(|| {
            ty.precision()
                .map(|precision| u64::from(precision.bits() / 8))
        })
        .unwrap_or(1)
}

/// The structures of the debug information, as this host lays them out.
pub(super) struct Layouts<'a> {
    pub(super) definitions: &'a [Definition],
    pub(super) members: Vec<&'a Member>,
    pub(super) pointer: u8,
}

impl Layouts<'_> {
    /// Each member of `definition` that has a name, by offset and alignment.
    fn places(&self, definition: &Definition, depth: usize) -> Vec<(u64, u64)> {
        let Some((_, tag)) = definition.name.split_once(' ') else {
            return Vec::new();
        };
        self.members
            .iter()
            .filter(|member| member.structure == tag && definition.fields.contains(&member.name))
            .filter_map(|member| {
                let offset = u64::try_from(member.offset).ok()?;
                Some((offset, alignment(&member.ty, self, depth)))
            })
            .collect()
    }

    fn alignment(&self, definition: &Definition, depth: usize) -> u64 {
        let places = self.places(definition, depth);
        if misplaced(&places, Some(definition.size)) {
            1
        } else {
            places.iter().map(|(_, align)| *align).max().unwrap_or(1)
        }
    }

    /// The members of `definition` as printed, and whether it has to be packed.
    pub(super) fn declared(&self, definition: &Definition) -> (Vec<String>, bool) {
        if let Some((_, tag)) = definition.name.split_once(' ')
            && called_by_name(self.members.iter().copied(), tag)
        {
            return (definition.members.clone(), false);
        }
        let members = definition
            .members
            .iter()
            .map(|text| {
                definition
                    .fields
                    .iter()
                    .map(|field| written_member(text, field, self.pointer))
                    .find(|written| written != text)
                    .unwrap_or_else(|| text.clone())
            })
            .collect();
        let packed = misplaced(&self.places(definition, 8), Some(definition.size));
        (members, packed)
    }
}

/// Whether this host would move one of `places`, each an offset and an alignment, or end the
/// structure after `size`. The definition names every byte between them.
pub(super) fn misplaced(places: &[(u64, u64)], size: Option<u64>) -> bool {
    places.iter().any(|(offset, align)| {
        !offset.is_multiple_of(*align) || size.is_some_and(|size| !size.is_multiple_of(*align))
    })
}

#[cfg(test)]
mod tests;
