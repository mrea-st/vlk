//! Follows the passes as they rewrite functions, and hands each rewrite over with its
//! place among those of its function.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::{Mutex, PoisonError};

use vlk_analysis::passes::Callees;
use vlk_analysis::passes::Step;
use vlk_analysis::passes::frame_objects::FrameObjects;
use vlk_ir::ir::FunctionIr;

use crate::{applied, changed, enabled, placed};

/// The site of a rewrite made to print a function outside any pass.
pub const UNREPORTED: &str = "passes::printing::unreported";

thread_local! {
    /// The function whose own pipeline runs on this thread, and how many passes it
    /// has applied.
    static PIPELINE: Cell<Option<(u64, usize)>> = const { Cell::new(None) };
    /// The rewrites made while a function is made ready to print on this thread.
    static PRINTING: RefCell<Option<Vec<Step>>> = const { RefCell::new(None) };
}

/// How many passes the last pipeline of each function applied to it.
static APPLIED: Mutex<BTreeMap<u64, usize>> = Mutex::new(BTreeMap::new());

pub(crate) struct Observer;

impl vlk_analysis::passes::Observer for Observer {
    fn pass(
        &self,
        site: &'static str,
        ir: &mut FunctionIr,
        callees: &mut dyn FnMut(&FunctionIr) -> Callees,
        run: &mut dyn FnMut(&mut FunctionIr),
    ) {
        if !enabled() {
            return run(ir);
        }
        if let Some((function, index)) = PIPELINE.get()
            && function == ir.addr
        {
            PIPELINE.set(Some((function, index + 1)));
            let before = ir.clone();
            let callees = callees(&before);
            run(ir);
            return applied(site, index, before, ir, &callees);
        }
        // The passes within this one are part of its rewrite, or of a copy it tries.
        let Some(mut steps) = PRINTING.take() else {
            return run(ir);
        };
        let before = ir.clone();
        let callees = callees(&before);
        run(ir);
        if changed(&before, ir) {
            steps.push(Step {
                site,
                before,
                after: ir.clone(),
                callees,
            });
        }
        PRINTING.set(Some(steps));
    }

    /// An analysis made to summarize a function on behalf of others, or another
    /// function's passes run meanwhile, report nothing, so a function's applications are
    /// the same however many such analyses ran before it and on whichever threads.
    fn pipeline(&self, function: u64, run: &mut dyn FnMut()) {
        let outer = PIPELINE.replace(Some((function, 0)));
        run();
        if let Some((_, count)) = PIPELINE.replace(outer) {
            APPLIED
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .insert(function, count);
        }
    }

    fn steps(&self, run: &mut dyn FnMut()) -> Vec<Step> {
        let outer = PRINTING.replace(Some(Vec::new()));
        run();
        PRINTING.replace(outer).unwrap_or_default()
    }

    /// They follow the applications of the function's own pipeline, and what changed
    /// between two of them is one of [`UNREPORTED`]. A function no pipeline of its own
    /// analyzed reports none.
    fn printed(&self, function: u64, steps: &mut dyn Iterator<Item = &Step>) {
        if !enabled() {
            return;
        }
        let count = {
            let counts = APPLIED.lock().unwrap_or_else(PoisonError::into_inner);
            counts.get(&function).copied()
        };
        let Some(mut index) = count else {
            return;
        };
        let mut last: Option<&FunctionIr> = None;
        for step in steps.filter(|step| changed(&step.before, &step.after)) {
            if let Some(last) = last
                && changed(last, &step.before)
            {
                let callees = Callees::default();
                applied(UNREPORTED, index, last.clone(), &step.before, &callees);
                index += 1;
            }
            let before = step.before.clone();
            applied(step.site, index, before, &step.after, &step.callees);
            index += 1;
            last = Some(&step.after);
        }
    }

    fn placed(&self, site: &'static str, ir: &FunctionIr, objects: &FrameObjects) {
        if enabled() {
            placed(site, ir, objects);
        }
    }
}
