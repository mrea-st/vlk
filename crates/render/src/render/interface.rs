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
                params: ir.params.clone(),
                stack_params: ir.stack_params.clone(),
                ret_type: ir.ret_type.clone(),
            },
            Some(plan) => Self {
                params: plan.entry_params(),
                stack_params: if plan.keeps_stack_params() {
                    ir.stack_params.clone()
                } else {
                    Vec::new()
                },
                ret_type: plan.ret_type().clone(),
            },
        }
    }
}
