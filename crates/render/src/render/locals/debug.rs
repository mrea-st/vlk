use super::{Local, scalar_storage_size};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_analysis::passes::frame_objects::candidates;
use vlk_ir::ir::{Expr, FunctionIr};
use vlk_types::types::CType;

pub(super) fn apply(
    ir: &FunctionIr,
    symbols: &crate::render::Symbols,
    slots: &mut FxHashMap<i64, Local>,
    accesses: &[(Option<i64>, Expr, u8, Option<bool>)],
) -> FxHashSet<i64> {
    let mut applied = FxHashSet::default();
    let candidates = candidates(ir);
    if candidates.is_empty() {
        return applied;
    }
    let mut reserved = crate::render::names::Names::over(
        [
            &symbols.written().functions,
            &symbols.written().import_slots,
            &symbols.written().data,
            &symbols.reserved_names,
        ],
        slots
            .values()
            .map(|local| local.name.clone())
            .chain(ir.params.iter().map(|param| param.name.clone()))
            .chain(ir.stack_params.iter().map(|param| param.name.clone())),
    );
    let registers =
        vlk_ir::ir::visit::statements_registers(ir.blocks.iter().flat_map(|block| &block.stmts));
    for reg in registers {
        for width in [8, 16, 32, 64] {
            reserved.insert(vlk_ir::ir::reg_name(ir.isa, reg, width));
        }
    }
    if let Some(name) = &ir.name {
        reserved.insert(vlk_types::types::sanitize(name));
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
        let mut name = var.name.clone();
        let mut suffix = 2u64;
        while reserved.contains(&name) || vlk_types::types::reserved_identifier(&name) {
            name = format!("{}_{suffix}", var.name);
            suffix = suffix.saturating_add(1);
        }
        reserved.insert(name.clone());
        local.name = name;
        applied.insert(var.slot);
        if let Some((bits, signed)) = var.ty.integer() {
            if u64::from(bits) == var.size.saturating_mul(8) {
                // Preserve unsigned arithmetic when the recovered loads require it.
                local.signed &= signed;
                // Debug names such as Rust's i32 need C storage types.
                local.ty = Some(
                    if local.signed == signed
                        && CType::pointer_to(var.ty.clone()).pointee_size() == Some(local.width)
                    {
                        var.ty.clone()
                    } else {
                        CType::int(local.width, local.signed)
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
                                let Some(slot) = *slot else { return None };
                                let Some(offset) = slot.checked_sub(var.slot) else {
                                    return None;
                                };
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
                    for member in ir.members.iter().filter(|member| {
                        member.structure == *name
                            || name
                                .strip_prefix("struct ")
                                .or_else(|| name.strip_prefix("union "))
                                == Some(member.structure.as_str())
                    }) {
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
                if matches!(&ty, CType::Named(name) if matches!(name.as_str(), "char" | "bool" | "_Bool"))
                {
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
