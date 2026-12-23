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

/// Runs the pass `site`, which an observer of the passes sees.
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
    if let Some(observer) = OBSERVER.get() {
        let (mut callees, mut run, mut result) = (Some(callees), Some(run), None);
        observer.pass(
            site,
            ir,
            &mut |ir| {
                callees
                    .take()
                    .map(|callees| callees(ir))
                    .unwrap_or_default()
            },
            &mut |ir| result = run.take().map(|run| run(ir)),
        );
        return result.expect("an observer runs the pass it is given once");
    }
    #[cfg(not(feature = "validate"))]
    let _ = callees;
    run(ir)
}

/// A rewrite made of a function while it was made ready to print, kept for the observer
/// until the printer has chosen what it prints.
#[derive(Clone)]
pub struct Step {
    pub site: &'static str,
    pub before: FunctionIr,
    pub after: FunctionIr,
    pub callees: Callees,
}

/// The rewrite `site` made of `before` into `after`, for [`printed`], when the passes
/// are observed.
#[must_use]
pub fn step(site: &'static str, before: &FunctionIr, after: &FunctionIr) -> Option<Step> {
    #[cfg(feature = "validate")]
    let observed = OBSERVER.get().is_some();
    #[cfg(not(feature = "validate"))]
    let observed = false;
    observed.then(|| Step {
        site,
        before: before.clone(),
        after: after.clone(),
        callees: Callees::default(),
    })
}

/// Runs `run`, and gives with what it returns the rewrites the passes it ran made, when
/// they are observed.
pub fn steps<R>(run: impl FnOnce() -> R) -> (R, Vec<Step>) {
    #[cfg(feature = "validate")]
    if let Some(observer) = OBSERVER.get() {
        return once(run, |run| observer.steps(run));
    }
    (run(), Vec::new())
}

/// Reports that the function at `function` is printed as `steps` made it.
pub fn printed<'s>(function: u64, steps: impl IntoIterator<Item = &'s Step>) {
    #[cfg(feature = "validate")]
    if let Some(observer) = OBSERVER.get() {
        observer.printed(function, &mut steps.into_iter());
    }
    #[cfg(not(feature = "validate"))]
    let _ = (function, steps.into_iter());
}

/// Reports the objects the pass `site` places in the frame of `ir`.
#[inline]
pub(crate) fn placed(site: &'static str, ir: &FunctionIr, layout: &frame_objects::Layout) {
    #[cfg(feature = "validate")]
    if let Some(observer) = OBSERVER.get() {
        observer.placed(site, ir, &layout.placement());
    }
    #[cfg(not(feature = "validate"))]
    let _ = (site, ir, layout);
}

/// Runs `run`, the pipeline that analyzes the function at `function` for its own
/// analysis.
pub fn pipeline<R>(function: u64, run: impl FnOnce() -> R) -> R {
    #[cfg(feature = "validate")]
    if let Some(observer) = OBSERVER.get() {
        return once(run, |run| observer.pipeline(function, run)).0;
    }
    #[cfg(not(feature = "validate"))]
    let _ = function;
    run()
}

/// What `run` returns when `observed` runs it, and what `observed` returns.
#[cfg(feature = "validate")]
fn once<R, O>(run: impl FnOnce() -> R, observed: impl FnOnce(&mut dyn FnMut()) -> O) -> (R, O) {
    let (mut run, mut result) = (Some(run), None);
    let seen = observed(&mut || result = run.take().map(|run| run()));
    let result = result.expect("an observer runs what it is given once");
    (result, seen)
}

/// Follows the passes as they rewrite functions. What is given to run is run once.
#[cfg(feature = "validate")]
pub trait Observer: Sync {
    /// Runs the pass `site` on `ir`; `callees` gives what it relies on of the functions
    /// the function calls.
    fn pass(
        &self,
        site: &'static str,
        ir: &mut FunctionIr,
        callees: &mut dyn FnMut(&FunctionIr) -> Callees,
        run: &mut dyn FnMut(&mut FunctionIr),
    );

    /// Runs the pipeline that analyzes `function` for its own analysis.
    fn pipeline(&self, function: u64, run: &mut dyn FnMut());

    /// The rewrites the passes in `run` make to print a function.
    fn steps(&self, run: &mut dyn FnMut()) -> Vec<Step>;

    /// The function at `function` is printed as `steps` made it.
    fn printed(&self, function: u64, steps: &mut dyn Iterator<Item = &Step>);

    /// The pass `site` places `objects` in the frame of `ir`.
    fn placed(&self, site: &'static str, ir: &FunctionIr, objects: &frame_objects::FrameObjects);
}

#[cfg(feature = "validate")]
pub static OBSERVER: std::sync::OnceLock<&'static dyn Observer> = std::sync::OnceLock::new();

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
