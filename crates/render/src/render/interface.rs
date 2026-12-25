use vlk_ir::ir::FunctionIr;
use vlk_types::types::{CType, Param, StackParam};

use super::abi;

/// The parameters and result type a function is printed with: those of
/// its IR, or, under an ABI plan, the registers the plan reads the
/// logical parameters through and the logical result type.
pub(super) struct Interface {
    pub params: Vec<Param>,
    pub stack_params: Vec<StackParam>,
    pub ret_type: CType,
}

impl Interface {
    pub fn new(ir: &FunctionIr, logical: Option<&abi::Plan>) -> Self {
        match logical {
            None => Self {
                params: ir.declaration.params.clone(),
                stack_params: ir.declaration.stack_params.clone(),
                ret_type: ir.declaration.ret_type.clone(),
            },
            Some(plan) => Self {
                params: plan.entry_params(),
                stack_params: if plan.keeps_stack_params() {
                    ir.declaration.stack_params.clone()
                } else {
                    Vec::new()
                },
                ret_type: plan.ret_type().clone(),
            },
        }
    }

    /// The parameters in the order the function declares them: the stack ones at their
    /// positions and the registers in between.
    pub fn parameters(&self) -> impl Iterator<Item = (&str, &CType)> {
        let mut registers = self.params.iter();
        (0..self.params.len() + self.stack_params.len()).filter_map(move |position| {
            self.stack_params
                .iter()
                .find(|param| param.position == position)
                .map(|param| (param.name.as_str(), &param.ty))
                .or_else(|| {
                    registers
                        .next()
                        .map(|param| (param.name.as_str(), &param.ty))
                })
        })
    }
}
