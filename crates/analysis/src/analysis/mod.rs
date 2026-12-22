pub(crate) mod abi;
pub(crate) mod call_arguments;
mod call_return;
pub mod calls;
mod clobbers;
mod com;
pub(crate) mod constant_data;
mod constant_spills;
mod constant_tables;
pub mod counters;
mod dead_code;
pub mod declarations;
mod exceptions;
mod extensions;
mod float_result;
mod go_entry;
pub mod go_types;
mod import_arguments;
mod indirect;
pub mod indirect_result;
pub(crate) use indirect::constant_branch_targets;
mod jump_table;
pub mod layouts;
mod lifted;
mod mips_calls;
pub mod navigation;
mod optimization;
mod pairs32;
mod pointer_calls;
mod realigned;
pub mod refs;
pub mod results;
pub mod scales;
#[cfg(test)]
mod semantics_tests;
pub mod shared_structures;
pub(crate) mod signature;
mod stack_protector;
pub(crate) mod structures;
pub mod summary;
pub mod typing;
pub mod value_width;
pub mod variables;
pub mod variadic;
pub mod widths;

use std::time::Instant;
use vlk_program::program::Program;
use vlk_prototypes::prototypes;

pub use lifted::absorb_jump_table_cases;
use lifted::lift_function;
use optimization::optimize;
use refs::Reference;
pub use structures::{extent, index_constants};
pub use summary::summary;
use vlk_base::deadline::passed;
use vlk_base::error::Error;
use vlk_ir::ir::FunctionIr;
use vlk_loader::loader::Function;
use vlk_types::types::CType;

pub const UNKNOWN_SIZE: u64 = 256;

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Analysis {
    pub import_parameters: std::collections::BTreeMap<u64, Vec<CType>>,
    pub unused_parameters: std::collections::BTreeMap<u64, prototypes::Prototype>,
    pub callee_parameters: std::collections::BTreeMap<u64, Vec<CType>>,
    /// For a callee whose arguments a call passes in another order than it
    /// declares its parameters: the argument each parameter takes, in the
    /// order of the parameters.
    pub callee_orders: std::collections::BTreeMap<u64, Vec<usize>>,
    /// The callees whose definitions return nothing or an integer, with
    /// the type they return.
    pub callee_returns: std::collections::BTreeMap<u64, CType>,
    pub simplification: crate::passes::deobfuscation::Simplification,
    pub ir: FunctionIr,
    pub references: Vec<Reference>,
}

impl Analysis {
    #[must_use]
    pub fn strings(&self) -> Vec<String> {
        self.references
            .iter()
            .filter_map(|r| r.text.clone())
            .collect()
    }
}

pub fn analyze(
    program: &Program,
    function: &Function,
    deadline: Option<Instant>,
) -> Result<Analysis, Error> {
    passed(deadline)?;
    let lifted = lift_function(program, function);
    passed(deadline)?;
    let lifted = match lifted {
        Ok(lifted) => lifted,
        Err(source) => {
            return Err(Error::Lift {
                addr: function.addr,
                source,
            });
        }
    };
    optimize(program, lifted, deadline)
}

/// The function as lifted, before any pass: what its machine code does,
/// for running beside what the passes and the printed code make of it.
pub fn lifted_ir(program: &Program, function: &Function) -> Result<FunctionIr, Error> {
    match lift_function(program, function) {
        Ok(lifted) => Ok(lifted.ir),
        Err(source) => Err(Error::Lift {
            addr: function.addr,
            source,
        }),
    }
}

#[cfg(test)]
mod tests;
