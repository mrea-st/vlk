use super::{FunctionIr, Key, Locals, places, stack_pointer};
use vlk_ir::ir::StmtKind;

#[derive(Clone)]
pub(in crate::render) struct CallerArgument {
    pub(in crate::render) name: String,
    pub(in crate::render) provider: String,
    pub(in crate::render) offset: i64,
}

impl Locals {
    pub(super) fn bind_caller_arguments(
        &mut self,
        ir: &FunctionIr,
        accesses: &[(Key, bool, Option<i64>, u8)],
        symbols: &super::super::Symbols,
    ) -> Option<CallerArgument> {
        let mut stored = rustc_hash::FxHashSet::default();
        for block in &ir.blocks {
            for stmt in &block.stmts {
                if let StmtKind::Store { addr, .. } = &stmt.kind {
                    stored.extend(places::key(addr, stack_pointer(ir.isa)));
                }
            }
        }
        let mut first = None;
        for (key, _, slot, width) in accesses {
            let Some(slot) = slot else { continue };
            let Some(end) = slot.checked_add(i64::from(*width)) else {
                continue;
            };
            if *width == 0 || end <= 0 {
                continue;
            }
            let printed = self.places.get(*key).is_some_and(|place| {
                place.variable.is_some()
                    || place.address.is_some()
                    || place.parts.iter().any(|part| part.width == *width)
            });
            if !stored.contains(key) || printed {
                continue;
            }
            first = Some(first.map_or((*slot).max(0), |first: i64| first.min((*slot).max(0))));
        }
        let Some(first) = first else { return None };
        let mut reserved = super::super::naming::roles::reserved(ir, symbols);
        reserved.extend(self.argument_slots.iter().map(|slot| slot.name.clone()));
        let mut origins = rustc_hash::FxHashMap::default();
        for (key, _, slot, _) in accesses {
            let origin = origins.entry(*key).or_insert(*slot);
            if *origin != *slot {
                *origin = None;
            }
        }
        let name = super::super::names::vacant_name(&format!("arg_{first:x}"), &mut reserved);
        let function = vlk_types::types::sanitize(ir.name.as_deref().unwrap_or("function"));
        let provider = super::super::names::vacant_name(
            &format!("{function}_{:x}_{name}", ir.addr),
            &mut reserved,
        );
        for (key, _, slot, width) in accesses {
            let Some(slot) = slot else { continue };
            let Some(end) = slot.checked_add(i64::from(*width)) else {
                continue;
            };
            if *slot < first && (*width == 0 || end <= 0) {
                continue;
            }
            let printed = self
                .places
                .get(*key)
                .is_some_and(|place| place.variable.is_some() || place.address.is_some());
            if origins.get(key) != Some(&Some(*slot)) || printed {
                continue;
            }
            let Some(delta) = slot.checked_sub(first) else {
                continue;
            };
            let address = match delta {
                0 => name.clone(),
                delta if delta > 0 => format!("{name} + 0x{delta:x}"),
                delta => format!("{name} - 0x{:x}", delta.unsigned_abs()),
            };
            self.places.at(*key).address = Some(address);
        }
        Some(CallerArgument {
            name,
            provider,
            offset: first,
        })
    }
}
