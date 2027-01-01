pub mod abi_objects;
pub mod abi_plan;
pub mod call_results;
pub mod call_targets;
pub mod coalesce;
pub mod copies;
pub mod cse;
pub mod dce;
pub mod deobfuscation;
pub mod division;
pub mod format_arguments;
pub mod frame;
pub mod frame_objects;
pub mod frame_slots;
pub mod global_pointer;
pub mod induction;
mod mba;
pub mod memory;
pub mod parameters;
pub mod printed_variables;
pub mod printing;
pub mod read_once;
pub mod register_halves;
pub mod register_saves;
mod remembered;
pub mod signature;
pub mod simplify;
pub mod stack_bytes;
pub mod va_list;
pub mod widths;
pub mod word_arithmetic;
pub mod word_members;
pub mod x87;

use vlk_ir::ir::FunctionIr;

pub fn optimize(ir: &mut FunctionIr) -> deobfuscation::Simplification {
    cse::cse(ir);
    simplify::simplify(ir);
    division::recover_divisions(ir);
    frame_slots::name_addresses(ir);
    frame::elide_callee_saves(ir);
    copies::copy_propagate(ir);
    dce::dce(ir);
    simplify::simplify(ir);
    memory::forward_stored_values(ir);
    copies::inline_local_copies(ir);
    copies::copy_propagate(ir);
    simplify::simplify(ir);
    memory::fuse_load_op_store(ir);
    let facts = crate::ssa::propagate_facts(ir);
    let found = deobfuscation::Simplification::new(facts.branches, 0, mba::simplify(ir));
    simplify::simplify(ir);
    dce::dce(ir);
    found
}
