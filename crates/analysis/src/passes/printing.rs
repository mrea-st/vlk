//! The passes that make a function ready to print, in order: the IR they
//! leave and the facts they record about its entry and frame. Choosing
//! names is left to the printer.

use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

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
    pub va_list: Option<super::va_list::Facts<'a>>,
    /// The parameter and result types of the functions the function calls.
    pub prototypes: &'a dyn Fn(&FunctionIr) -> Prototypes,
    /// The types the program gives the function's registers.
    pub variable_types: Vec<(RegisterIndex, CType)>,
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
    pub float_entries: FxHashSet<RegisterIndex>,
    pub plan: Option<Plan>,
    pub incoming: Option<Incoming>,
    /// The objects the frame holds.
    pub frame: super::frame_objects::Layout,
    /// The types of its variables, where nothing they depend on changed since they were
    /// found.
    pub types: Option<BTreeMap<RegisterIndex, CType>>,
    /// The rewrites that made `ir` from the function, for the checker.
    pub steps: Vec<crate::observer::Step>,
}

#[must_use]
pub fn prepare(ir: &FunctionIr, inputs: &Inputs<'_>) -> Prepared {
    let saves = crate::passes::register_saves::save_areas(ir);
    let (folded, folding) = crate::observer::steps(|| {
        let mut folded = ir.clone();
        super::dce::drop_self_copies(&mut folded);
        super::call_targets::inline_target_loads(&mut folded, inputs.keeps_target);
        super::call_targets::inline_com_tables(&mut folded, inputs.format);
        let kept = super::va_list::release(&mut folded);
        if let Some(facts) = &inputs.va_list {
            super::va_list::recover(&mut folded, facts);
        }
        if kept {
            super::memory::forward_stored_values(&mut folded);
            super::frame::drop_dead_frame_stores(&mut folded);
            super::dce::drop_idle_branches(&mut folded);
            super::dce::dce(&mut folded);
        }
        super::parameters::fold_saved_parameters(&mut folded);
        folded
    });
    let attempts: [fn(&FunctionIr) -> Option<FunctionIr>; 4] = [
        super::parameters::mutable_copy_candidate,
        super::parameters::integer_copy_candidate,
        super::copies::integer_expression_candidate,
        super::read_once::frame_load_candidate,
    ];
    let candidate = attempts.into_iter().find_map(|attempt| {
        let (candidate, made) = crate::observer::steps(|| attempt(&folded));
        candidate.map(|candidate| {
            let mut steps = folding.clone();
            steps.extend(made);
            variant(candidate, inputs, &saves, steps)
        })
    });
    Prepared {
        baseline: variant(folded, inputs, &saves, folding),
        candidate,
    }
}

fn variant(
    ir: FunctionIr,
    inputs: &Inputs<'_>,
    saves: &[(i64, i64)],
    mut steps: Vec<crate::observer::Step>,
) -> Variant {
    let (variant, made) = crate::observer::steps(|| prepared(ir, inputs, saves));
    steps.extend(made);
    Variant { steps, ..variant }
}

fn prepared(mut ir: FunctionIr, inputs: &Inputs<'_>, saves: &[(i64, i64)]) -> Variant {
    // A saved parameter returned reads as the parameter now.
    crate::types::pointer_return::apply_pointer_return(&mut ir);
    super::signature::keep_whole_values(&mut ir);
    super::signature::standard_main(&mut ir, inputs.name, inputs.format == Some(Format::MachO));
    let prototypes = (inputs.prototypes)(&ir);
    let float_entries = super::signature::physical_float_parameters(&mut ir, &prototypes);
    let plan = super::abi_plan::prepare(&mut ir);
    super::signature::call_pointer_types(&mut ir, &prototypes);
    let incoming = if plan.is_none() {
        super::stack_bytes::prepare(&mut ir)
    } else {
        None
    };
    let declared = plan
        .iter()
        .flat_map(Plan::declared)
        .chain(incoming.iter().map(|incoming| incoming.register))
        .collect();
    if !ir.frame.debug_locals.is_empty() && super::copies::fold_stack_locals(&mut ir, &declared) {
        super::read_once::fold_values_read_once_except(&mut ir, &declared);
    }
    let ret = plan
        .as_ref()
        .map_or(&ir.declaration.ret_type, |plan| &plan.ret);
    let mut types: BTreeMap<RegisterIndex, CType> = crate::types::variables::variable_types(
        &ir,
        &crate::types::widths::registers_read_narrow(&ir),
        ret.held(ir.isa, ir.float_abi).precision(),
        crate::types::variables::MixedAccess::Untyped,
    );
    types.extend(inputs.variable_types.iter().cloned());
    // The types of variables do not depend on those of fields.
    crate::types::variables::pointer_fields(&mut ir, &types);
    let frames = vlk_ir::ir::frame::displacements(&ir);
    let known = vlk_ir::ir::frame::Frame::of(&ir);
    let mut frame = super::frame_objects::layout_in(&ir, &known, frames, inputs.call_names);
    super::frame_objects::place(&ir, &frame);
    frame.ends = super::frame_objects::write_ends(&mut ir, &known, &frame, saves);
    let unchanged = inputs.variable_types.is_empty() && frame.ends.is_empty();
    Variant {
        ir,
        float_entries,
        plan,
        incoming,
        frame,
        types: unchanged.then_some(types),
        steps: Vec::new(),
    }
}
