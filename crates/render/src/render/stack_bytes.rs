use vlk_analysis::passes::stack_bytes::Incoming;
use vlk_ir::ir::FunctionIr;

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

    pub fn declarations(&self) -> Vec<String> {
        let mut lines = vec![format!(
            "unsigned char {}[0x{:x}];",
            self.name, self.incoming.size
        )];
        lines.extend(self.incoming.parameters.iter().map(|(offset, name)| {
            format!(
                "__builtin_memcpy({} + 0x{offset:x}, &(uint64_t){{(uint64_t){name}}}, 8);",
                self.name
            )
        }));
        lines
    }
}

pub(super) fn prepare(ir: &mut FunctionIr) -> Option<Plan> {
    vlk_analysis::passes::stack_bytes::prepare(ir).map(|incoming| Plan {
        incoming,
        name: String::new(),
    })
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
