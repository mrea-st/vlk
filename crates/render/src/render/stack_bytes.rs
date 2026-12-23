use vlk_analysis::passes::stack_bytes::{Incoming, Parameter};
use vlk_ir::ir::FunctionIr;
use vlk_types::types::StackParam;

/// The incoming stack arguments' area, printed as a byte array the
/// parameters are copied into.
#[derive(Clone)]
pub(super) struct Plan {
    pub incoming: Incoming,
    pub name: String,
}

impl Plan {
    pub fn register(&self) -> u16 {
        self.incoming.register
    }

    pub fn address(&self, offset: usize) -> vlk_ir::ir::Expr {
        vlk_analysis::passes::stack_origins::address(self.register(), offset as i64)
    }

    pub fn declarations(&self, params: &[StackParam]) -> Vec<String> {
        let mut lines = vec![format!(
            "unsigned char {}[0x{:x}];",
            self.name, self.incoming.size
        )];
        lines.extend(self.incoming.parameters.iter().map(|parameter| {
            let Parameter {
                offset,
                bytes,
                position,
            } = *parameter;
            let name = &params
                .iter()
                .find(|param| param.position == position)
                .expect("a stack parameter in the incoming bytes")
                .name;
            let ty = format!("uint{}_t", u32::from(bytes) * 8);
            format!(
                "__builtin_memcpy({} + 0x{offset:x}, &({ty}){{({ty}){name}}}, {bytes});",
                self.name
            )
        }));
        lines
    }
}

impl Plan {
    pub fn new(incoming: Incoming) -> Self {
        Self {
            incoming,
            name: String::new(),
        }
    }
}

pub(super) fn protect_parameter_names(ir: &mut FunctionIr) {
    let mut reserved: rustc_hash::FxHashSet<_> = ir
        .params
        .iter()
        .map(|param| vlk_types::types::sanitize(&param.name))
        .chain(
            ir.stack_params
                .iter()
                .map(|param| vlk_types::types::sanitize(&param.name)),
        )
        .collect();
    for name in ir
        .params
        .iter_mut()
        .map(|param| &mut param.name)
        .chain(ir.stack_params.iter_mut().map(|param| &mut param.name))
    {
        if vlk_types::types::reserved_identifier(name) {
            *name = super::vacant_name(name, &mut reserved);
        }
    }
}

#[cfg(test)]
mod tests;
