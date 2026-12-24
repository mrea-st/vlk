pub(crate) mod abi;
pub(crate) mod call_arguments;
mod call_return;
mod callees;
pub mod calls;
mod clobbers;
pub(crate) mod constant_data;
pub use constant_data::fold_constant_data;
mod constant_spills;
mod constant_tables;
pub mod counters;
mod dead_code;
pub mod declarations;
mod declared_result;
mod ends;
mod exceptions;
mod extensions;
pub(crate) mod float_result;
mod go_entry;
pub mod go_types;
pub(crate) mod import_arguments;
mod indirect;
pub mod indirect_result;
pub use declared_result::returns_any_pointer;
pub(crate) use indirect::constant_branch_targets;
mod jump_table;
pub mod layouts;
pub(crate) mod lifted;
pub mod loop_tests;
mod mips_calls;
pub mod navigation;
mod optimization;
mod pairs32;
mod pointer_calls;
pub mod pointer_results;
mod realigned;
pub mod refs;
pub mod results;
pub mod returned_width;
pub mod runtime;
pub mod scales;
#[cfg(test)]
mod semantics_tests;
pub mod shared_structures;
pub mod sharing;
pub(crate) mod signature;
pub mod slot_types;
mod stack_protector;
mod startup;
pub(crate) mod structures;
pub mod summary;
mod table_offsets;
mod tables;
pub mod typing;
pub mod value_width;
pub mod variables;
pub mod variadic;
pub(crate) mod wide_calls;
pub(crate) mod wide_values;
pub mod widths;
pub(crate) mod x87_result;

use std::time::Instant;
use vlk_program::program::Program;

pub use lifted::absorb_jump_table_cases;
use lifted::lift_function;
use optimization::optimize;
use refs::Reference;
pub use startup::name_main;
pub use structures::{extent, index_constants};
pub use summary::summary;
use vlk_base::deadline::passed;
use vlk_base::error::Error;
use vlk_ir::ir::FunctionIr;
use vlk_loader::loader::{Function, Image};

const UNKNOWN_SIZE: u64 = 256;

/// The bytes of the code of `function`: where its size is not known, what its section still
/// holds, at most `UNKNOWN_SIZE`.
#[must_use]
pub fn size_of(image: &Image, function: &Function) -> u64 {
    function.size.unwrap_or_else(|| {
        let left = image.bytes_from(image.code_address(function.addr), UNKNOWN_SIZE);
        left.map_or(UNKNOWN_SIZE, |bytes| bytes.len() as u64)
    })
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Analysis {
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
    summary::prepare_callees(program, function.addr, deadline)?;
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

/// What the passes make of a function given as lifted.
pub fn optimized_ir(program: &Program, ir: FunctionIr) -> Result<Analysis, Error> {
    let lifted = lifted::Lifted { ir, declared: None };
    optimize(program, lifted, None)
}

#[cfg(test)]
mod tests;
