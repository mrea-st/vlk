//! The passes that make a function ready to print, in order: the IR they
//! leave and the facts they record about its entry and frame. Choosing
//! names is left to the printer.

use std::collections::BTreeMap;

use rustc_hash::FxHashSet;
use vlk_base::target::Format;
use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_types::types::CType;

use super::abi_plan::Plan;
use super::signature::Prototypes;
use super::stack_bytes::Incoming;

/// What the passes take from the program around the function.
pub struct Inputs<'a> {
    pub format: Option<Format>,
    /// The name the program gives the function.
    pub name: Option<&'a str>,
    /// Whether a call keeps the load of its target, for a reader that
    /// names the call by where the target comes from.
    pub keeps_target: &'a dyn Fn(&FunctionIr, &Stmt) -> bool,
    pub va_list: Option<super::va_list::Facts>,
    /// The parameter and result types of the functions the function calls.
    pub prototypes: &'a dyn Fn(&FunctionIr) -> Prototypes,
    /// The types the program gives the function's registers.
    pub variable_types: Vec<(u16, CType)>,
    /// The name the program gives the function a call reaches.
    pub call_names: &'a dyn Fn(&Stmt) -> Option<String>,
}

/// A function made ready to print, and the variant of it that folds one
/// more copy when a printer may prefer that.
pub struct Prepared {
    pub baseline: Variant,
    pub candidate: Option<Variant>,
}

pub struct Variant {
    pub ir: FunctionIr,
    /// The float parameters read as whole registers.
    pub float_entries: FxHashSet<u16>,
    pub plan: Option<Plan>,
    pub incoming: Option<Incoming>,
    /// The objects the frame holds.
    pub frame: super::frame_objects::Layout,
}

#[must_use]
pub fn prepare(ir: &FunctionIr, inputs: &Inputs<'_>) -> Prepared {
    let mut folded = ir.clone();
    super::copies::drop_self_copies(&mut folded);
    super::call_targets::inline_target_loads(&mut folded, inputs.keeps_target);
    super::call_targets::inline_com_tables(&mut folded, inputs.format);
    if let Some(facts) = &inputs.va_list {
        super::va_list::recover(&mut folded, facts);
    }
    crate::analysis::variadic::drop_register_saves(&mut folded);
    super::parameters::fold_saved_parameters(&mut folded);
    let candidate = super::parameters::mutable_copy_candidate(&folded)
        .or_else(|| super::parameters::integer_copy_candidate(&folded))
        .or_else(|| super::copies::integer_expression_candidate(&folded))
        .or_else(|| super::read_once::frame_load_candidate(&folded));
    Prepared {
        baseline: variant(folded, inputs),
        candidate: candidate.map(|candidate| variant(candidate, inputs)),
    }
}

fn variant(mut ir: FunctionIr, inputs: &Inputs<'_>) -> Variant {
    // A saved parameter returned reads as the parameter now.
    crate::analysis::typing::apply_pointer_return(&mut ir);
    super::signature::standard_main(&mut ir, inputs.name, inputs.format == Some(Format::MachO));
    let float_entries = super::signature::physical_float_parameters(&mut ir);
    let plan = super::abi_plan::prepare(&mut ir);
    let prototypes = (inputs.prototypes)(&ir);
    super::signature::call_pointer_types(&mut ir, &prototypes);
    let incoming = if plan.is_none() {
        super::stack_bytes::prepare(&mut ir)
    } else {
        None
    };
    let objects = super::frame_registers::rebase(&mut ir);
    if !ir.debug_locals.is_empty() && super::copies::fold_stack_locals(&mut ir) {
        super::read_once::fold_values_read_once(&mut ir);
    }
    let ret = plan.as_ref().map_or(&ir.ret_type, |plan| &plan.ret);
    let mut types: BTreeMap<u16, CType> = crate::analysis::variables::variable_types(
        &ir,
        &crate::analysis::widths::narrow_registers(&ir),
        ret.precision(),
        crate::analysis::variables::MixedAccess::Untyped,
    );
    types.extend(inputs.variable_types.iter().cloned());
    crate::analysis::variables::pointer_fields(&mut ir, &types);
    let frames =
        super::frame_slots::block_entry_frame_offsets(&ir, vlk_arch::arch::stack_pointer(ir.isa));
    let frame = super::frame_objects::layout(&ir, frames, &objects, inputs.call_names);
    super::frame_objects::place(&mut ir, &frame);
    Variant {
        ir,
        float_entries,
        plan,
        incoming,
        frame,
    }
}
