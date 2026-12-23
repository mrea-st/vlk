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
pub mod induction;
mod mba;
pub mod memory;
pub mod parameters;
pub mod printed_variables;
pub mod printing;
pub mod read_once;
mod remembered;
pub mod signature;
pub mod simplify;
pub mod stack_bytes;
pub mod va_list;
pub mod widths;
pub mod word_arithmetic;
pub mod word_members;
pub mod x87;

use vlk_ir::ir::{FunctionIr, Stmt};

/// Runs the pass `site`; with the `validate` feature, records an SMT
/// obligation for each statement it rewrites.
#[inline]
pub(crate) fn checked<R>(
    site: &'static str,
    ir: &mut FunctionIr,
    run: impl FnOnce(&mut FunctionIr) -> R,
) -> R {
    checked_assuming(site, ir, |_| Callees::default(), run)
}

/// The first branch, or end of the function, that is not the last statement
/// of its block, where the graph does not see it.
fn control_within(ir: &FunctionIr) -> Option<(u64, &Stmt)> {
    let control =
        |stmt: &&Stmt| stmt.targets().next().is_some() || !vlk_ir::ir::cfg::runs_on(Some(stmt));
    ir.blocks.iter().find_map(|block| {
        let (_, within) = block.stmts.split_last()?;
        Some((block.start, within.iter().find(control)?))
    })
}

/// What a pass relies on of the functions the rewritten one calls.
#[derive(Clone, Debug, Default)]
pub struct Callees {
    pub narrow_results: Vec<u64>,
    /// The callees that take no result address in `AArch64`'s x8.
    pub without_result_address: Vec<u64>,
    /// The positions at which a callee takes a `float`, the low half of the register, if
    /// a vector register passes the argument there. Another argument may be at one too.
    pub single_arguments: std::collections::BTreeMap<u64, Vec<usize>>,
}

#[inline]
pub(crate) fn checked_assuming<R>(
    site: &'static str,
    ir: &mut FunctionIr,
    callees: impl FnOnce(&FunctionIr) -> Callees,
    run: impl FnOnce(&mut FunctionIr) -> R,
) -> R {
    let run = |ir: &mut FunctionIr| {
        debug_assert_eq!(control_within(ir), None, "before {site} at {:#x}", ir.addr);
        let result = run(ir);
        debug_assert_eq!(control_within(ir), None, "after {site} at {:#x}", ir.addr);
        #[cfg(any(debug_assertions, feature = "validate"))]
        if let Some(expr) = ir.misformed() {
            panic!("{site} leaves an operation out of form: {expr:?}");
        }
        result
    };
    #[cfg(feature = "validate")]
    if let Some(validation) = VALIDATION.get()
        && (validation.enabled)()
        && let Some(index) = PIPELINE.with(|pipeline| match pipeline.get() {
            Some((function, applied)) if function == ir.addr => {
                pipeline.set(Some((function, applied + 1)));
                Some(applied)
            }
            _ => None,
        })
    {
        let before = ir.clone();
        let callees = callees(&before);
        let result = run(ir);
        (validation.applied)(site, index, before, ir, &callees);
        return result;
    }
    #[cfg(feature = "validate")]
    if let Some(validation) = VALIDATION.get()
        && (validation.enabled)()
        && PRINTING.with(|printing| printing.borrow().is_some())
    {
        let before = ir.clone();
        let callees = callees(&before);
        // The passes within this one are part of its rewrite, or of a copy it tries.
        let steps = PRINTING.with(std::cell::RefCell::take);
        let result = run(ir);
        PRINTING.with(|printing| printing.replace(steps));
        if (validation.changed)(&before, ir) {
            let step = Step {
                site,
                before,
                after: ir.clone(),
                callees,
            };
            PRINTING.with(|printing| {
                if let Some(steps) = printing.borrow_mut().as_mut() {
                    steps.push(step);
                }
            });
        }
        return result;
    }
    #[cfg(not(feature = "validate"))]
    let _ = (site, callees);
    run(ir)
}

/// A rewrite a pass made of a function while it was made ready to print, kept for the
/// checker until the printer has chosen what it prints.
#[derive(Clone)]
pub struct Step {
    pub site: &'static str,
    pub before: FunctionIr,
    pub after: FunctionIr,
    pub callees: Callees,
}

/// The rewrite `site` made of `before` into `after`, for [`printed`], when the checker
/// is on and it changed the function.
pub fn step(site: &'static str, before: &FunctionIr, after: &FunctionIr) -> Option<Step> {
    #[cfg(feature = "validate")]
    if let Some(validation) = VALIDATION.get()
        && (validation.enabled)()
        && (validation.changed)(before, after)
    {
        return Some(Step {
            site,
            before: before.clone(),
            after: after.clone(),
            callees: Callees::default(),
        });
    }
    #[cfg(not(feature = "validate"))]
    let _ = (site, before, after);
    None
}

/// The site of a rewrite made to print a function outside any pass that reports.
pub const UNREPORTED: &str = "passes::printing::unreported";

/// Runs `run`, and gives with what it returns the rewrites the passes it ran made,
/// when the checker is on; none otherwise.
pub fn steps<R>(run: impl FnOnce() -> R) -> (R, Vec<Step>) {
    #[cfg(feature = "validate")]
    {
        let outer = PRINTING.with(|printing| printing.replace(Some(Vec::new())));
        let result = run();
        let steps = PRINTING.with(|printing| printing.replace(outer));
        (result, steps.unwrap_or_default())
    }
    #[cfg(not(feature = "validate"))]
    (run(), Vec::new())
}

/// Reports to the checker the rewrites `steps` made of the function at `function` to
/// print it, as applications after those of the function's own pipeline, and as one of
/// [`UNREPORTED`] what changed between two of them. A function no pipeline of its own
/// analyzed reports none.
pub fn printed<'s>(function: u64, steps: impl IntoIterator<Item = &'s Step>) {
    #[cfg(feature = "validate")]
    if let Some(validation) = VALIDATION.get()
        && (validation.enabled)()
        && let Some(&applied) = APPLIED
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(&function)
    {
        let mut index = applied;
        let mut last: Option<&FunctionIr> = None;
        for step in steps {
            if let Some(last) = last
                && (validation.changed)(last, &step.before)
            {
                let before = last.clone();
                (validation.applied)(UNREPORTED, index, before, &step.before, &Callees::default());
                index += 1;
            }
            (validation.applied)(
                step.site,
                index,
                step.before.clone(),
                &step.after,
                &step.callees,
            );
            index += 1;
            last = Some(&step.after);
        }
    }
    #[cfg(not(feature = "validate"))]
    let _ = (function, steps.into_iter());
}

/// Reports the objects the pass `site` places in the frame of `ir`, for the checker to
/// hold the accesses to.
#[inline]
pub(crate) fn placed(site: &'static str, ir: &FunctionIr, layout: &frame_objects::Layout) {
    #[cfg(feature = "validate")]
    if let Some(validation) = VALIDATION.get()
        && (validation.enabled)()
    {
        (validation.placed)(site, ir, &layout.placement());
    }
    #[cfg(not(feature = "validate"))]
    let _ = (site, ir, layout);
}

/// Runs `run`, the pipeline that analyzes the function at `function` for its own
/// analysis. With the `validate` feature, only the passes such a run applies to that
/// function on this thread are reported, each with its place among them: an analysis
/// made to summarize a function on behalf of others, or another function's passes
/// run meanwhile, report nothing, so a function's applications are the same however
/// many such analyses ran before it and on whichever threads.
pub fn pipeline<R>(function: u64, run: impl FnOnce() -> R) -> R {
    #[cfg(feature = "validate")]
    {
        let outer = PIPELINE.with(|pipeline| pipeline.replace(Some((function, 0))));
        let result = run();
        if let Some((_, applied)) = PIPELINE.with(|pipeline| pipeline.replace(outer)) {
            APPLIED
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .insert(function, applied);
        }
        result
    }
    #[cfg(not(feature = "validate"))]
    {
        let _ = function;
        run()
    }
}

#[cfg(feature = "validate")]
thread_local! {
    /// The function whose own pipeline runs on this thread, and how many passes it
    /// has applied.
    static PIPELINE: std::cell::Cell<Option<(u64, usize)>> = const { std::cell::Cell::new(None) };
    /// The rewrites made while [`steps`] runs on this thread.
    static PRINTING: std::cell::RefCell<Option<Vec<Step>>> = const { std::cell::RefCell::new(None) };
}

/// How many passes the last pipeline of each function applied to it.
#[cfg(feature = "validate")]
static APPLIED: std::sync::Mutex<std::collections::BTreeMap<u64, usize>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

#[cfg(feature = "validate")]
pub struct Validation {
    pub enabled: fn() -> bool,
    /// Whether a pass changed the function, as the checker compares it.
    pub changed: fn(&FunctionIr, &FunctionIr) -> bool,
    /// Called with the pass, its place among the applications of the function's
    /// pipeline, the function before and after it.
    pub applied: fn(&'static str, usize, FunctionIr, &FunctionIr, &Callees),
    /// Called with what the pass `site` recorded of the function for the
    /// checker besides its meaning, wherever the pass runs.
    pub placed: fn(&'static str, &FunctionIr, &frame_objects::FrameObjects),
}

#[cfg(feature = "validate")]
pub static VALIDATION: std::sync::OnceLock<Validation> = std::sync::OnceLock::new();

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
