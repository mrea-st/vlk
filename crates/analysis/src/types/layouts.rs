use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, Definition, Member};

pub fn usable(ir: &FunctionIr, definition: &Definition, name: &str) -> bool {
    let members = ir
        .types
        .members
        .iter()
        .filter(|field| field.structure == name);
    holds(ir.isa, definition, members.collect())
}

/// The same, with the members of the structure.
pub fn holds(
    isa: vlk_base::target::Isa,
    definition: &Definition,
    mut fields: Vec<&Member>,
) -> bool {
    let Some(alignment) = definition.alignment else {
        return false;
    };
    if definition.size == 0
        || definition.size > i64::MAX as u64
        || !alignment.is_power_of_two()
        || !definition.size.is_multiple_of(alignment)
        || definition.compatible_with.is_empty()
    {
        return false;
    }
    fields.sort_by_key(|field| field.offset);
    if fields.is_empty()
        || !fields
            .iter()
            .map(|field| &field.name)
            .eq(&definition.fields)
    {
        return false;
    }
    let mut end = 0u64;
    for field in fields {
        let Some(width) = field.ty.size(vlk_arch::arch::pointer_bytes(isa)) else {
            return false;
        };
        let width = u64::from(width);
        let Ok(offset) = u64::try_from(field.offset) else {
            return false;
        };
        if !matches!(width, 1 | 2 | 4 | 8)
            || field.width != width
            || alignment < width
            || offset < end
            || !offset.is_multiple_of(width)
        {
            return false;
        }
        end = offset + width;
    }
    end <= definition.size
}

/// A scalar a structure or union holds at some depth: its access path
/// from the object, its byte offset, width and type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf {
    pub path: String,
    pub offset: u64,
    pub width: u64,
    pub ty: CType,
}

/// The scalars of the structure or union `ty` in offset order, arrays of
/// scalars taken element by element, when they cover every bit `defined`
/// names and each is an integer or float the member's width holds. An array may
/// have as many elements as a file claims, so take no more than are of use.
#[must_use]
pub fn leaves<'a>(
    members: &'a [vlk_types::types::Member],
    ty: &CType,
    defined: &[(u64, u64)],
) -> Option<impl Iterator<Item = Leaf> + use<'a>> {
    let CType::Named(name) = ty else {
        return None;
    };
    let structure = name
        .strip_prefix("struct ")
        .or_else(|| name.strip_prefix("union "))?;
    let mut found = Vec::new();
    for member in members
        .iter()
        .filter(|member| member.structure == structure)
    {
        let offset = u64::try_from(member.offset).ok()?;
        let element = match &member.ty {
            CType::Array(element) => element.as_ref(),
            ty => ty,
        };
        let width = u64::from(scalar_width(element)?);
        let whole = match &member.ty {
            CType::Array(_) => member.width.is_multiple_of(width),
            _ => width == member.width,
        };
        if !whole {
            return None;
        }
        offset.checked_add(member.width)?.checked_mul(8)?;
        found.push((offset, width, element, member));
    }
    found.sort_by_key(|(offset, ..)| *offset);
    let mut end = 0;
    for (offset, _, _, member) in &found {
        if *offset < end {
            return None;
        }
        end = offset + member.width;
    }
    for &(start, bits) in defined {
        let mut at = start;
        while at < start + bits {
            let (offset, _, _, member) = found.iter().find(|(offset, _, _, member)| {
                offset * 8 <= at && at < (offset + member.width) * 8
            })?;
            at = (offset + member.width) * 8;
        }
    }
    Some(
        found
            .into_iter()
            .flat_map(|(offset, width, element, member)| {
                (0..member.width / width).map(move |index| Leaf {
                    path: if matches!(member.ty, CType::Array(_)) {
                        format!("{}[{index}]", member.name)
                    } else {
                        member.name.clone()
                    },
                    offset: offset + index * width,
                    width,
                    ty: element.clone(),
                })
            }),
    )
}

/// The width of an integer other than a boolean, or of a float.
fn scalar_width(ty: &CType) -> Option<u8> {
    if let Some(precision) = ty.precision() {
        return Some(precision.bits() / 8);
    }
    if ty.is_bool() {
        return None;
    }
    ty.integer()
        .and_then(|(bits, _)| matches!(bits, 8 | 16 | 32 | 64).then_some((bits / 8) as u8))
}

#[cfg(test)]
mod tests;
