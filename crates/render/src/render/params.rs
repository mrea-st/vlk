//! The parameters of `main` as the C standard names them.

use vlk_ir::ir::FunctionIr;

pub(super) fn standard_main(ir: &mut FunctionIr, symbols: &super::Symbols) {
    let name = symbols
        .original_or_printed_function_name(ir.addr)
        .map(String::as_str)
        .or(ir.name.as_deref());
    if !matches!(name, Some("main" | "_main")) {
        return;
    }
    let arguments = ir.convention.arguments();
    let register_count = ir
        .params
        .iter()
        .filter_map(|param| {
            arguments
                .iter()
                .position(|index| *index == param.index)
                .map(|position| position + 1)
        })
        .max()
        .unwrap_or(0);
    let stack_count = ir
        .stack_params
        .iter()
        .map(|param| param.position.saturating_add(1))
        .max()
        .unwrap_or(0);
    let count = register_count.max(stack_count);
    let max_count = if symbols.target_format == Some(vlk_base::target::Format::MachO) {
        4
    } else {
        3
    };
    if count > max_count {
        return;
    }
    let count = if count == 1 { 2 } else { count };
    for (position, name) in ["argc", "argv", "envp", "apple"]
        .into_iter()
        .enumerate()
        .take(count)
    {
        let ty = if position == 0 {
            vlk_types::types::CType::Named("int".into())
        } else {
            vlk_types::types::CType::pointer_to(vlk_types::types::CType::pointer_to(
                vlk_types::types::CType::Named("char".into()),
            ))
        };
        if let Some(param) = ir
            .stack_params
            .iter_mut()
            .find(|param| param.position == position)
        {
            param.name = name.into();
            param.ty = ty;
        } else if let Some(index) = arguments.get(position) {
            if let Some(param) = ir.params.iter_mut().find(|param| param.index == *index) {
                param.name = name.into();
                param.ty = ty;
            } else {
                ir.params.push(vlk_types::types::Param {
                    index: *index,
                    name: name.into(),
                    ty,
                });
            }
        } else if let Some(base) = ir.convention.stack_arguments() {
            let size = u64::from(vlk_arch::arch::pointer_bytes(ir.isa));
            let offset = base.saturating_add(
                (position.saturating_sub(arguments.len()) as i64).saturating_mul(size as i64),
            );
            ir.stack_params.push(vlk_types::types::StackParam {
                offset,
                size,
                name: name.into(),
                ty,
                position,
            });
        }
    }
    ir.params
        .sort_by_key(|param| arguments.iter().position(|index| *index == param.index));
    ir.stack_params.sort_by_key(|param| param.position);
    ir.ret_type = vlk_types::types::CType::Named("int".into());
    ir.declared_signature = None;
    ir.variadic = false;
}
