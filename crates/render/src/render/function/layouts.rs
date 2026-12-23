//! The layout of printed structures. The code beside them computes with the target's
//! offsets, so a definition must give every member its place there on any host.

use rustc_hash::{FxHashMap, FxHashSet};

use super::{CType, declaration};
use vlk_base::target::{Format, Isa};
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

/// The alignment a member of type `ty` gets where no scalar is aligned to more than `most`.
fn alignment(ty: &CType, layouts: &Layouts<'_>, most: u64) -> u64 {
    match (ty, ty.record()) {
        (CType::Array(element), _) => alignment(element, layouts, most),
        (_, Some(name)) => layouts.alignments.get(&(name, most)).copied().unwrap_or(1),
        _ => scalar_alignment(ty, layouts.pointer).min(most),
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
    /// The members of each structure, by its tag.
    members: FxHashMap<&'a str, Vec<&'a Member>>,
    pointer: u8,
    /// The most the target aligns a scalar in a structure to.
    scalar: u64,
    /// The alignment of each definition, by its name, where no scalar is aligned to more.
    alignments: FxHashMap<(&'a str, u64), u64>,
}

/// This host aligns every scalar to its size.
const HOST: u64 = u64::MAX;

/// The most a structure on this target aligns a scalar to. The System V ABI of i386 aligns
/// those of eight bytes and more to four.
pub(super) fn most_scalar_alignment(isa: Isa, format: Option<Format>) -> u64 {
    match (isa, format) {
        (Isa::I386, Some(Format::Pe | Format::Coff)) => u64::MAX,
        (Isa::I386, _) => 4,
        _ => u64::MAX,
    }
}

impl<'a> Layouts<'a> {
    pub(super) fn new(
        definitions: &'a [Definition],
        members: impl IntoIterator<Item = &'a Member>,
        pointer: u8,
        scalar: u64,
    ) -> Self {
        let mut layouts = Self {
            members: FxHashMap::default(),
            pointer,
            scalar,
            alignments: FxHashMap::default(),
        };
        for member in members {
            layouts
                .members
                .entry(member.structure.as_str())
                .or_default()
                .push(member);
        }
        let mut named: FxHashMap<&str, &Definition> = FxHashMap::default();
        for definition in definitions {
            named.entry(&definition.name).or_insert(definition);
        }
        // Each after those it holds by value.
        let mut entered = FxHashSet::default();
        let mut pending: Vec<_> = definitions
            .iter()
            .map(|definition| (definition, false))
            .collect();
        while let Some((definition, ready)) = pending.pop() {
            let name = definition.name.as_str();
            if ready {
                for most in [HOST, scalar] {
                    let alignment = layouts.alignment(definition, most);
                    layouts.alignments.insert((name, most), alignment);
                }
            } else if entered.insert(name) {
                pending.push((definition, true));
                pending.extend(
                    layouts
                        .members_of(definition)
                        .flat_map(|member| super::super::unit::held(&member.ty))
                        .filter_map(|record| Some((*named.get(record.as_str())?, false))),
                );
            }
        }
        layouts
    }

    /// The members of `definition` that have a name.
    fn members_of(&self, definition: &Definition) -> impl Iterator<Item = &'a Member> + use<'a> {
        let fields: FxHashSet<&str> = definition.fields.iter().map(String::as_str).collect();
        definition
            .name
            .split_once(' ')
            .and_then(|(_, tag)| self.members.get(tag))
            .into_iter()
            .flatten()
            .copied()
            .filter(|member| fields.contains(member.name.as_str()))
            .collect::<Vec<_>>()
            .into_iter()
    }

    /// Each of them by offset and alignment.
    fn places(&self, definition: &Definition, most: u64) -> Vec<(u64, u64)> {
        self.members_of(definition)
            .filter_map(|member| {
                let offset = u64::try_from(member.offset).ok()?;
                Some((offset, alignment(&member.ty, self, most)))
            })
            .collect()
    }

    /// The alignment the members of `definition` give it, where all are printed in place.
    fn natural(&self, definition: &Definition, most: u64) -> u64 {
        let host = self.places(definition, HOST);
        if misplaced(&host, Some(definition.size)) {
            return 1;
        }
        let places = if most == HOST {
            host
        } else {
            self.places(definition, most)
        };
        places.iter().map(|(_, align)| *align).max().unwrap_or(1)
    }

    fn alignment(&self, definition: &Definition, most: u64) -> u64 {
        let natural = self.natural(definition, most);
        let Some(alignment) = recorded(definition) else {
            return natural;
        };
        let target = if most == self.scalar {
            natural
        } else {
            self.natural(definition, self.scalar)
        };
        if alignment < target {
            alignment
        } else {
            natural.max(alignment)
        }
    }

    /// The members of `definition` as printed, and whether it has to be packed.
    pub(super) fn declared(&self, definition: &Definition) -> (Vec<String>, bool) {
        if let Some((_, tag)) = definition.name.split_once(' ')
            && called_by_name(self.members.values().flatten().copied(), tag)
        {
            return (definition.members.clone(), false);
        }
        let mut members: Vec<String> = definition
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
        let mut packed = misplaced(&self.places(definition, HOST), Some(definition.size));
        if let Some(alignment) = recorded(definition) {
            let mut natural = self.natural(definition, self.scalar);
            if alignment < natural {
                (packed, natural) = (true, 1);
            }
            if alignment > natural
                && let Some(first) = members.first_mut()
            {
                *first = format!("__attribute__((aligned({alignment}))) {first}");
            }
        }
        (members, packed)
    }
}

/// The alignment of `definition` on its target, where that is known.
fn recorded(definition: &Definition) -> Option<u64> {
    definition
        .alignment
        .filter(|alignment| alignment.is_power_of_two() && !definition.compatible_with.is_empty())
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
