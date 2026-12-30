//! Runs the passes, seen by an observer where the crate is built to be validated.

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
    ir.code.blocks.iter().find_map(|block| {
        let (_, within) = block.stmts.split_last()?;
        Some((block.start, within.iter().find(control)?))
    })
}

/// What a pass relies on of the functions the rewritten one calls.
#[derive(Clone, Debug, Default)]
pub struct Callees {
    pub narrow_results: Vec<u64>,
    /// The positions at which a callee takes a `float`, the low half of the register, if
    /// a vector register passes the argument there. Another argument may be at one too.
    pub single_arguments: std::collections::BTreeMap<u64, Vec<usize>>,
    /// All that the calls at some addresses pass, as the declaration of the pointer each goes
    /// through tells.
    pub pointer_arguments: std::collections::BTreeMap<u64, PointerArguments>,
    /// The words that calls, each by the start of its block and its address, pass as one value.
    pub joined_arguments: std::collections::BTreeMap<(u64, u64), Vec<vlk_ir::ir::WordPair>>,
}

/// What a call through a pointer passes: the values in the places the convention gives them.
#[derive(Clone, Debug)]
pub struct PointerArguments {
    pub values: Vec<vlk_ir::ir::Expr>,
    pub convention: vlk_types::types::Convention,
    /// Whether a call that lists arguments passes as many of those instead, as other
    /// variables may hold the values.
    pub renamed: bool,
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

/// The objects a frame holds as C declares them: an access that reaches an
/// object's bytes may reach no others, nor may a callee through its address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameObjects {
    /// Each object's offset past the stack pointer's entry value and its
    /// size, in order of offset.
    pub objects: Vec<(i64, u64)>,
    /// The bytes calls reach through an argument, as their callees'
    /// declarations say.
    pub reaches: Vec<ArgumentReach>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArgumentReach {
    /// The call's instruction.
    pub at: u64,
    pub argument: usize,
    pub bytes: u64,
}

/// Reports the objects the pass `site` places in the frame of `ir`.
#[inline]
pub(crate) fn placed(site: &'static str, ir: &FunctionIr, objects: impl FnOnce() -> FrameObjects) {
    #[cfg(feature = "validate")]
    if let Some(observer) = OBSERVER.get() {
        observer.placed(site, ir, &objects());
    }
    #[cfg(not(feature = "validate"))]
    let _ = (site, ir, objects);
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
    fn placed(&self, site: &'static str, ir: &FunctionIr, objects: &FrameObjects);
}

#[cfg(feature = "validate")]
pub static OBSERVER: std::sync::OnceLock<&'static dyn Observer> = std::sync::OnceLock::new();
