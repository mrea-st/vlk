use super::names::Names;
use vlk_analysis::passes::stack_bytes::{Incoming, Parameter};
use vlk_arch::arch::RegisterIndex;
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
    pub fn register(&self) -> RegisterIndex {
        self.incoming.register
    }

    pub fn address(&self, offset: usize) -> vlk_ir::ir::Expr {
        vlk_ir::ir::memory::address(self.register(), offset as i64)
    }

    /// The bytes from `offset` on, as the pointer C takes them by.
    pub fn bytes(&self, offset: usize) -> String {
        match offset {
            0 => self.name.clone(),
            _ => format!("{} + 0x{offset:x}", self.name),
        }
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
            let param = params
                .iter()
                .find(|param| param.position == position)
                .expect("a stack parameter in the incoming bytes");
            let name = &param.name;
            let ty = match param.ty.precision() {
                Some(precision) => precision.name().to_owned(),
                None => format!("uint{}_t", u32::from(bytes) * 8),
            };
            format!(
                "__builtin_memcpy({} + 0x{offset:x}, &({ty}){{({ty}){name}}}, {bytes});",
                self.name
            )
        }));
        lines
    }
}

impl Plan {
    pub fn new(incoming: Incoming, names: &mut Names<'_>) -> Self {
        Self {
            incoming,
            name: super::vacant_name("incoming_bytes", names),
        }
    }
}

pub(super) fn protect_parameter_names(ir: &mut FunctionIr, names: &mut Names<'_>) {
    for name in ir
        .declaration
        .params
        .iter_mut()
        .map(|param| &mut param.name)
        .chain(
            ir.declaration
                .stack_params
                .iter_mut()
                .map(|param| &mut param.name),
        )
    {
        if vlk_types::types::reserved_identifier(name) {
            *name = super::vacant_name(name, names);
        }
    }
}

#[cfg(test)]
mod tests;
