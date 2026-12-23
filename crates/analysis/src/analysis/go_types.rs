use rustc_hash::FxHashMap;
use std::collections::BTreeMap;

use vlk_ir::ir::{Call, Expr, FunctionIr, StmtKind};
use vlk_loader::loader::Image;
use vlk_types::types::CType;

pub fn runtime(
    program: &vlk_program::program::Program,
    address: u64,
) -> Option<&'static vlk_prototypes::prototypes::Prototype> {
    let image = program.image();
    if !image.go
        || !matches!(
            (image.isa, crate::lift::convention_of(program, address)),
            (
                vlk_base::target::Isa::X86_64,
                vlk_types::types::Convention::GoAmd64
            ) | (
                vlk_base::target::Isa::AArch64,
                vlk_types::types::Convention::GoArm64
            )
        )
    {
        return None;
    }
    let Some(name) = image
        .functions
        .get(&address)
        .and_then(|function| function.name.as_deref())
    else {
        return None;
    };
    // Assembly helpers may use ABI0 even when the image uses register arguments.
    if matches!(
        name,
        "runtime.memmove"
            | "runtime.memclrNoHeapPointers"
            | "runtime.memequal"
            | "runtime.memhash"
            | "runtime.nanotime1"
            | "runtime.usleep"
            | "runtime.exit"
    ) {
        return None;
    }
    vlk_prototypes::prototypes::runtime(name)
}

pub(super) fn apply_runtime_signature(
    ir: &mut FunctionIr,
    program: &vlk_program::program::Program,
) {
    let Some(prototype) = runtime(program, ir.addr) else {
        return;
    };
    let mut params = Vec::new();
    for (position, (register, ty)) in ir
        .convention
        .arguments()
        .iter()
        .zip(&prototype.params)
        .enumerate()
    {
        let mut param = ir
            .params
            .iter()
            .find(|param| param.index == *register)
            .cloned()
            .unwrap_or_else(|| vlk_types::types::Param {
                index: *register,
                name: format!("a{position}"),
                ty: ty.clone(),
            });
        if !param.ty.is_pointer() || !vlk_prototypes::prototypes::void_pointer(ty) {
            param.ty = ty.clone();
        }
        params.push(param);
    }
    ir.params = params;
    ir.ret_type = prototype.ret.clone();
}

pub(super) fn apply(ir: &mut FunctionIr, image: &Image) {
    if !image.go_code(ir.addr) {
        return;
    }
    let types = image
        .go_types
        .get_or_init(|| vlk_loader::loader::go::types::read(image));
    // Only a variable with exactly one definition can keep an allocation's type
    // throughout the function, including across branches and loops.
    let mut writes = FxHashMap::<u16, usize>::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        for index in vlk_ir::ir::visit::statement_writes(stmt) {
            *writes.entry(index).or_default() += 1;
        }
    }
    let mut layouts = BTreeMap::new();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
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
        let (Some(Expr::Const(descriptor)), Some(output)) =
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
        for structure in &mut ir.structures {
            structure
                .elements
                .retain(|index| *index != output.dest.index);
        }
        ir.value_types.insert(output.dest.index, ty);
        ir.pointer_values.push(output.dest.index);
        layouts.insert(*descriptor, layout);
    }
    let mut added = rustc_hash::FxHashSet::default();
    for layout in layouts.into_values() {
        if !added.insert(layout.definition.name.clone()) {
            continue;
        }
        ir.members.extend(layout.members);
        if !ir
            .definitions
            .iter()
            .any(|definition| definition.name == layout.definition.name)
        {
            ir.definitions.push(layout.definition);
        }
    }
    if ir
        .definitions
        .iter()
        .any(|definition| definition.name.starts_with("struct go_"))
    {
        for definition in vlk_loader::loader::go::types::shapes() {
            if !ir
                .definitions
                .iter()
                .any(|existing| existing.name == definition.name)
            {
                ir.definitions.push(definition);
            }
        }
    }
}

#[cfg(test)]
mod tests;
