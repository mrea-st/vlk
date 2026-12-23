use std::ops::Range;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, StackParam, type_of};

use super::{Key, Locals, Variable};

/// A variable for the whole stack slot of a parameter narrower than it, where
/// the function reads or writes more of the slot than the parameter.
#[derive(Clone)]
pub(in crate::render) struct ArgumentSlot {
    pub(in crate::render) name: String,
    pub(in crate::render) declaration: String,
}

impl Locals {
    pub(super) fn bind_argument_slots(
        &mut self,
        ir: &FunctionIr,
        accesses: &[(Key, bool, Option<i64>, u8)],
        symbols: &super::super::Symbols,
    ) {
        let mut origins: FxHashMap<Key, Option<i64>> = FxHashMap::default();
        for (key, _, at, _) in accesses {
            let origin = origins.entry(*key).or_insert(*at);
            if *origin != *at {
                *origin = None;
            }
        }
        for param in &ir.stack_params {
            let slot = slot(ir, param);
            let Some(width @ (2 | 4 | 8)) = u8::try_from(slot.end - slot.start).ok() else {
                continue;
            };
            let Some(extension) = ir.convention.slot_extension(&param.ty, width * 8) else {
                continue;
            };
            let bytes = i64::from(extension.bits / 8);
            let value = if ir.big_endian {
                slot.end - bytes..slot.end
            } else {
                slot.start..slot.start + bytes
            };
            let reached: Vec<(Key, i64, u8)> = accesses
                .iter()
                .filter_map(|(key, _, at, width)| Some((*key, (*at)?, *width)))
                .filter(|(_, at, width)| {
                    *at < slot.end && at.saturating_add(i64::from(*width).max(1)) > slot.start
                })
                .collect();
            let within = |bytes: &Range<i64>, at: i64, width: u8| {
                bytes.start <= at && at.saturating_add(i64::from(width)) <= bytes.end
            };
            if reached
                .iter()
                .all(|(_, at, width)| *width == 0 || within(&value, *at, *width))
                || reached.iter().any(|(key, at, width)| {
                    !within(&slot, *at, *width) || origins[key] != Some(*at)
                })
            {
                continue;
            }
            let mut reserved = super::super::naming::roles::reserved(ir, symbols);
            reserved.extend(self.argument_slots.iter().map(|slot| slot.name.clone()));
            let name =
                super::super::names::vacant_name(&format!("arg_{:x}", slot.start), &mut reserved);
            let ty = CType::int(width, false);
            let extended = param
                .ty
                .integer()
                .is_some_and(|(_, signed)| signed == extension.signed && !param.ty.is_plain_char());
            let entry = if extended {
                param.name.clone()
            } else {
                let narrow = type_of(extension.bits / 8, extension.signed);
                format!("({narrow}){}", param.name)
            };
            let whole: FxHashSet<Key> = reached
                .iter()
                .filter(|(key, at, _)| {
                    *at == slot.start
                        && reached
                            .iter()
                            .all(|(other, _, bytes)| other != key || *bytes == 0 || *bytes == width)
                })
                .map(|(key, ..)| *key)
                .collect();
            for (key, at, _) in &reached {
                let place = self.places.at(*key);
                place.variable = whole
                    .contains(key)
                    .then(|| Variable::new(name.clone(), width, ty.clone()));
                place.address = Some(match at - slot.start {
                    0 => format!("(uint8_t *)&{name}"),
                    offset => format!("(uint8_t *)&{name} + 0x{offset:x}"),
                });
                place.parts.clear();
            }
            self.argument_slots.push(ArgumentSlot {
                declaration: format!("{} {name} = {entry};", type_of(width, false)),
                name,
            });
        }
    }
}

/// The bytes the caller filled for `param`. Where memory holds the high bytes
/// first, the parameter is the end of its slot.
fn slot(ir: &FunctionIr, param: &StackParam) -> Range<i64> {
    let end = param.offset + param.size as i64;
    let word = ir.convention.stack_slot_bytes();
    let start = if ir.big_endian {
        param.offset - param.offset.rem_euclid(word)
    } else {
        param.offset
    };
    start..end
}
