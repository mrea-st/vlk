use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use vlk_ir::ir::{Call, Expr, FunctionIr, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::CType;

pub(super) fn apply(ir: &mut FunctionIr, image: &Image) {
    if !image.go_code(ir.addr) {
        return;
    }
    let types = image.go_types();
    // Only a variable with exactly one definition can keep an allocation's type
    // throughout the function, including across branches and loops.
    let mut writes = FxHashMap::<RegisterIndex, usize>::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for index in vlk_ir::ir::visit::statement_writes(stmt) {
            *writes.entry(index).or_default() += 1;
        }
    }
    let mut layouts = BTreeMap::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let StmtKind::Call(Call {
            target: Some(target),
            args: Some(args),
            ..
        }) = &stmt.kind
        else {
            continue;
        };
        if image
            .functions
            .get(target)
            .and_then(|function| function.name.as_deref())
            != Some("runtime.newobject")
        {
            continue;
        }
        let (Some(Expr::Const(descriptor, _)), Some(output)) =
            (args.first(), stmt.primary_call_output())
        else {
            continue;
        };
        if output.dest.width != 64 || writes.get(&output.dest.index) != Some(&1) {
            continue;
        }
        let Some(layout) = types.layout(image, *descriptor) else {
            continue;
        };
        let ty = CType::pointer_to(CType::Named(layout.definition.name.clone()));
        for structure in &mut ir.types.structures {
            structure
                .elements
                .retain(|index| *index != output.dest.index);
        }
        ir.types.value_types.insert(output.dest.index, ty);
        ir.types.pointer_values.push(output.dest.index);
        layouts.insert(*descriptor, layout);
    }
    let mut added = rustc_hash::FxHashSet::default();
    for layout in layouts.into_values() {
        if !added.insert(layout.definition.name.clone()) {
            continue;
        }
        ir.types.members.extend(layout.members);
        for definition in layout.held.into_iter().chain([layout.definition]) {
            if !ir
                .types
                .definitions
                .iter()
                .any(|existing| existing.name == definition.name)
            {
                ir.types.definitions.push(definition);
            }
        }
    }
    if ir
        .types
        .definitions
        .iter()
        .any(|definition| definition.name.starts_with("struct go_"))
    {
        for definition in vlk_loader::loader::go::types::shapes() {
            if !ir
                .types
                .definitions
                .iter()
                .any(|existing| existing.name == definition.name)
            {
                ir.types.definitions.push(definition);
            }
        }
    }
}

#[cfg(test)]
mod tests;
