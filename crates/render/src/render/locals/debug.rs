use super::{Local, scalar_storage_size};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_analysis::passes::frame_objects::candidates;
use vlk_ir::ir::{Expr, FunctionIr};
use vlk_types::types::CType;

pub(super) fn apply(
    ir: &FunctionIr,
    slots: &mut FxHashMap<i64, Local>,
    accesses: &[(Option<i64>, Expr, u8, Option<bool>)],
    names: &mut crate::render::names::Names<'_>,
) -> FxHashSet<i64> {
    let mut applied = FxHashSet::default();
    let candidates = candidates(ir);
    if candidates.is_empty() {
        return applied;
    }
    for var in candidates {
        let Some(local) = slots.get_mut(&var.slot) else {
            continue;
        };
        let aggregate = local.size > 0;
        if (aggregate && u64::try_from(local.size) != Ok(var.size))
            || (!aggregate && u64::from(local.width) != var.size)
        {
            continue;
        }
        // Do not turn a byte buffer or a differently typed value into a scalar.
        if aggregate && scalar_storage_size(&var.ty, ir.isa).is_some() {
            continue;
        }
        if !aggregate
            && (local.ty.as_ref().is_some_and(|ty| ty != &var.ty)
                || (var.ty.integer().is_none() && local.ty.as_ref() != Some(&var.ty)))
        {
            continue;
        }
        if local.name != var.name {
            local.name = crate::render::names::source_name(&var.name, names);
        }
        applied.insert(var.slot);
        if let Some((bits, signed)) = var.ty.integer() {
            if u64::from(bits) == var.size.saturating_mul(8) {
                // Preserve unsigned arithmetic when the recovered loads require it.
                local.signed &= signed;
                // Debug names such as Rust's i32 need C storage types.
                local.ty = Some(
                    if local.signed == signed
                        && CType::pointer_to(var.ty.clone())
                            .pointee_size(vlk_arch::arch::pointer_bytes(ir.isa))
                            == Some(local.width)
                    {
                        var.ty.clone()
                    } else {
                        let ty = CType::int(local.width, local.signed);
                        if var.ty.is_volatile() {
                            CType::Named(format!("volatile {ty}"))
                        } else {
                            ty
                        }
                    },
                );
            }
        } else {
            local.ty = Some(var.ty.clone());
        }
        if aggregate {
            local.fields.clear();
            let mut fields = Vec::new();
            match &var.ty {
                CType::Array(element) => {
                    if let Some(size) = scalar_storage_size(element, ir.isa) {
                        let mut offsets: Vec<_> = accesses
                            .iter()
                            .filter_map(|(slot, _, width, _)| {
                                let slot = (*slot)?;
                                let offset = slot.checked_sub(var.slot)?;
                                (*width > 0
                                    && offset >= 0
                                    && (offset as u64) < var.size
                                    && offset % i64::from(size) == 0)
                                    .then_some(offset)
                            })
                            .collect();
                        offsets.sort_unstable();
                        offsets.dedup();
                        for offset in offsets {
                            fields.push((
                                offset,
                                format!("[{}]", offset / i64::from(size)),
                                element.as_ref().clone(),
                                size,
                            ));
                        }
                    }
                }
                CType::Named(name) => {
                    let tag = var.ty.record().and_then(|record| record.split_once(' '));
                    let name = tag.map_or(name.as_str(), |(_, tag)| tag);
                    for member in ir
                        .types
                        .members
                        .iter()
                        .filter(|member| member.structure == name)
                    {
                        if let Some(size) = scalar_storage_size(&member.ty, ir.isa)
                            && u64::from(size) == member.width
                        {
                            fields.push((
                                member.offset,
                                member.name.clone(),
                                member.ty.clone(),
                                size,
                            ));
                        }
                    }
                }
                _ => {}
            }
            for (offset, name, ty, width) in fields {
                if ty.is_plain_char() || ty.is_bool() {
                    continue;
                }
                let Some(slot) = var.slot.checked_add(offset) else {
                    continue;
                };
                if offset < 0
                    || (offset as u64).saturating_add(u64::from(width)) > var.size
                    || accesses
                        .iter()
                        .any(|(at, _, size, _)| *at == Some(slot) && *size != 0 && *size != width)
                {
                    continue;
                }
                if matches!(ty.integer(), Some((_, true)))
                    && accesses.iter().any(|(at, _, size, signed)| {
                        *at == Some(slot) && *size > 0 && *signed == Some(false)
                    })
                {
                    continue;
                }
                let ty = match ty.integer() {
                    Some((bits, signed)) if bits == u32::from(width) * 8 => {
                        CType::int(width, signed)
                    }
                    _ => ty,
                };
                local.fields.push(Local {
                    name,
                    slot,
                    width,
                    size: 0,
                    signed: false,
                    ty: Some(ty),
                    fields: Vec::new(),
                    views: Vec::new(),
                });
            }
            local.fields.sort_by_key(|field| field.slot);
        }
    }
    applied
}
