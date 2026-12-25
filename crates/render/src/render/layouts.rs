use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::FunctionIr;
use vlk_types::types::Member;

use super::naming::Layout;

pub(super) fn add_debug(ir: &FunctionIr, arrays: &mut FxHashMap<String, Layout>) {
    let mut defined: FxHashMap<&str, usize> = FxHashMap::default();
    for definition in &ir.types.definitions {
        *defined.entry(&definition.name).or_default() += 1;
    }
    let mut members: FxHashMap<&str, Vec<&Member>> = FxHashMap::default();
    for member in &ir.types.members {
        members.entry(&member.structure).or_default().push(member);
    }
    let recovered: FxHashSet<&str> = ir
        .types
        .structures
        .iter()
        .map(|structure| structure.name.as_str())
        .collect();
    for definition in &ir.types.definitions {
        let Some(name) = definition.name.strip_prefix("struct ") else {
            continue;
        };
        if defined[definition.name.as_str()] != 1
            || recovered.contains(name)
            || !vlk_analysis::types::layouts::holds(
                ir.isa,
                definition,
                members.remove(name).unwrap_or_default(),
            )
        {
            arrays.remove(name);
            continue;
        }
        arrays.insert(
            name.to_owned(),
            Layout {
                size: definition.size,
            },
        );
    }
}
