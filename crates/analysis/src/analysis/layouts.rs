use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, Definition};

pub fn usable(ir: &FunctionIr, definition: &Definition, name: &str) -> bool {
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
    let fields: Vec<_> = ir
        .members
        .iter()
        .filter(|field| field.structure == name)
        .collect();
    let mut end = 0u64;
    let mut named = 0;
    for text in &definition.members {
        if let Some(gap) = text.strip_prefix("uint8_t gap_0x") {
            let Some((offset, width)) = gap.split_once("[0x") else {
                return false;
            };
            let (Ok(offset), Some(width)) =
                (u64::from_str_radix(offset, 16), width.strip_suffix("];"))
            else {
                return false;
            };
            let Ok(width) = u64::from_str_radix(width, 16) else {
                return false;
            };
            if offset != end || width == 0 {
                return false;
            }
            let Some(next) = end.checked_add(width) else {
                return false;
            };
            end = next;
            continue;
        }
        let mut matches = fields
            .iter()
            .filter(|field| format!("{};", field.ty.declaration(&field.name)) == *text);
        let Some(field) = matches.next() else {
            return false;
        };
        if matches.next().is_some() {
            return false;
        }
        let width = match &field.ty {
            CType::Pointer(_) => u64::from(vlk_arch::arch::pointer_bytes(ir.isa)),
            ty => match CType::pointer_to(ty.clone()).pointee_size() {
                Some(width) => u64::from(width),
                None => return false,
            },
        };
        if !matches!(width, 1 | 2 | 4 | 8)
            || field.width != width
            || alignment < width
            || field.offset < 0
            // Padding the member's alignment makes may be left undeclared.
            || field.offset as u64 != end.next_multiple_of(width)
            || !definition.fields.contains(&field.name)
        {
            return false;
        }
        let Some(next) = (field.offset as u64).checked_add(width) else {
            return false;
        };
        end = next;
        named += 1;
    }
    named > 0 && named == fields.len() && end.next_multiple_of(alignment) == definition.size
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
/// names and each is an integer or float the member's width holds.
#[must_use]
pub fn leaves(
    members: &[vlk_types::types::Member],
    ty: &CType,
    defined: &[(u64, u64)],
) -> Option<Vec<Leaf>> {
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
        let (element, count) = match &member.ty {
            CType::Array(element) => {
                let width = u64::from(scalar_width(element)?);
                if width == 0 || !member.width.is_multiple_of(width) {
                    return None;
                }
                (element.as_ref(), member.width / width)
            }
            ty => (ty, 1),
        };
        let width = u64::from(scalar_width(element)?);
        if count == 1 && width != member.width {
            return None;
        }
        for index in 0..count {
            let path = if matches!(member.ty, CType::Array(_)) {
                format!("{}[{index}]", member.name)
            } else {
                member.name.clone()
            };
            found.push(Leaf {
                path,
                offset: offset.checked_add(index * width)?,
                width,
                ty: element.clone(),
            });
        }
    }
    found.sort_by_key(|leaf| leaf.offset);
    let mut end = 0;
    for leaf in &found {
        if leaf.offset < end {
            return None;
        }
        end = leaf.offset + leaf.width;
    }
    for &(start, bits) in defined {
        let mut at = start;
        while at < start + bits {
            let leaf = found
                .iter()
                .find(|leaf| leaf.offset * 8 <= at && at < (leaf.offset + leaf.width) * 8)?;
            at = (leaf.offset + leaf.width) * 8;
        }
    }
    Some(found)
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
