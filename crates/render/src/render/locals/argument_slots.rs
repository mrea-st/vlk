use std::ops::Range;

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::{Expr, FunctionIr, StmtKind, cfg, visit};
use vlk_types::types::{CType, StackParam, type_of};

use super::{Key, Locals, Variable, places, stack_pointer};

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
            let known = i64::from(
                ir.convention
                    .argument_extension(&param.ty)
                    .map_or(extension.bits, |extension| extension.width)
                    / 8,
            );
            let undefined = if ir.big_endian {
                slot.start..slot.end - known
            } else {
                slot.start + known..slot.end
            };
            if reads_at_entry(ir, &origins, &undefined) {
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

/// Whether the function can read one of `bytes` before it writes it. What the caller left
/// in bytes the ABI leaves undefined is not the parameter, however it is extended.
fn reads_at_entry(
    ir: &FunctionIr,
    origins: &FxHashMap<Key, Option<i64>>,
    bytes: &Range<i64>,
) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let sp = stack_pointer(ir.isa);
    let reached = |addr: &Expr, width: u8| {
        let start = (*origins.get(&places::key(addr, sp)?)?)?;
        Some(start..start.saturating_add(i64::from(width)))
    };
    let cfg = cfg::Cfg::of(ir);
    let live = cfg::backward(
        &cfg,
        &FxHashSet::default(),
        |block, known: &[FxHashSet<i64>], live| {
            for next in &cfg.successors[block] {
                live.extend(&known[*next]);
            }
            for stmt in ir.blocks[block].stmts.iter().rev() {
                if let StmtKind::Store { addr, width, .. } = &stmt.kind
                    && let Some(written) = reached(addr, *width)
                {
                    live.retain(|byte| !written.contains(byte));
                }
                for (addr, width) in visit::statement_loads(stmt) {
                    if let Some(read) = reached(addr, width) {
                        live.extend(read.filter(|byte| bytes.contains(byte)));
                    }
                }
            }
        },
    );
    live.first().is_some_and(|live| !live.is_empty())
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
