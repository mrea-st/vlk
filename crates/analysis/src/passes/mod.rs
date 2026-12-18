pub mod abi_objects;
pub mod abi_plan;
pub mod call_targets;
pub mod coalesce;
pub mod copies;
pub mod cse;
pub mod dce;
pub mod deobfuscation;
pub mod division;
pub mod frame;
pub mod frame_objects;
pub mod frame_registers;
pub mod frame_slots;
pub mod induction;
pub mod layout;
mod mba;
pub mod memory;
pub mod parameters;
pub mod printing;
pub mod read_once;
pub mod signature;
pub mod simplify;
pub mod stack_bytes;
pub mod stack_origins;
pub mod va_list;
pub mod widths;
pub mod word_pairs;

use vlk_ir::ir::FunctionIr;

/// Runs the pass `site`; with the `validate` feature, records an SMT
/// obligation for each statement it rewrites.
#[inline]
pub(crate) fn checked<R>(
    site: &'static str,
    ir: &mut FunctionIr,
    run: impl FnOnce(&mut FunctionIr) -> R,
) -> R {
    checked_assuming(site, ir, &Callees::default(), run)
}

#[derive(Debug, Default)]
pub struct Callees {
    pub narrow_results: Vec<u64>,
    /// The callees that take no result address in `AArch64`'s x8.
    pub without_result_address: Vec<u64>,
}

#[inline]
pub(crate) fn checked_assuming<R>(
    site: &'static str,
    ir: &mut FunctionIr,
    callees: &Callees,
    run: impl FnOnce(&mut FunctionIr) -> R,
) -> R {
    #[cfg(feature = "validate")]
    if let Some(validation) = VALIDATION.get()
        && (validation.enabled)()
    {
        let before = ir.clone();
        let result = run(ir);
        (validation.applied)(site, before, ir, callees);
        return result;
    }
    #[cfg(not(feature = "validate"))]
    let _ = (site, callees);
    run(ir)
}

#[cfg(feature = "validate")]
pub struct Validation {
    pub enabled: fn() -> bool,
    pub applied: fn(&'static str, FunctionIr, &FunctionIr, &Callees),
}

#[cfg(feature = "validate")]
pub static VALIDATION: std::sync::OnceLock<Validation> = std::sync::OnceLock::new();

/// A function with a jump table of estimated length may jump to cases its switch leaves
/// out, so it skips the flow-sensitive cleanups.
pub fn optimize(ir: &mut FunctionIr, estimated_tables: bool) -> deobfuscation::Simplification {
    cse::cse(ir);
    simplify::simplify(ir);
    division::recover_divisions(ir);
    simplify::simplify(ir);
    frame::elide_frame_pointer(ir);
    frame::elide_callee_saves(ir);
    copies::copy_propagate(ir);
    frame_slots::restore_from_copies(ir);
    dce::dce(ir);
    // The pop matching the push goes first when nothing reads it.
    frame::drop_alignment_pushes(ir);
    if !estimated_tables {
        dce::dce_flow(ir);
    }
    frame::fold_frame_address_registers(ir);
    frame::rebase_frame_accesses(ir);
    simplify::simplify(ir);
    copies::copy_propagate_guarded(ir);
    dce::dce(ir);
    if !estimated_tables {
        dce::dce_flow(ir);
        memory::forward_stored_values(ir);
        copies::inline_local_copies(ir);
        copies::copy_propagate_guarded(ir);
        simplify::simplify(ir);
        dce::dce(ir);
    }
    memory::fuse_load_op_store(ir);
    let mut changes = deobfuscation::predicates(ir);
    changes.mba_expressions_simplified = mba::simplify(ir);
    changes.simplified |= changes.mba_expressions_simplified != 0;
    simplify::simplify(ir);
    dce::dce(ir);
    changes
}
