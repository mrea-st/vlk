use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::{Arc, Mutex, Weak};

use vlk_base::error::LiftError;
use vlk_ir::ir::Block;

use super::Summary;

type Lifted = Result<Arc<Vec<Block>>, LiftError>;

/// Lifting reads nothing else that changes, so a lift whose callees all still answer
/// the same is the lift made again.
#[derive(Debug, Default)]
pub struct Lifts {
    kept: Mutex<FxHashMap<u64, KeptLifts>>,
    bodies: Mutex<FxHashMap<u64, Arc<Body>>>,
}

/// The size of the function and the block starts asked for.
type LiftKey = (u64, Vec<u64>);

type KeptLifts = FxHashMap<LiftKey, Vec<Arc<CachedLift>>>;

#[derive(Debug)]
struct CachedLift {
    answers: Vec<(u64, Summary)>,
    without_summaries: bool,
    blocks: Lifted,
}

/// A function's blocks with its jump tables applied, and the lifts they
/// were found from, each with the block starts it was asked for. The same
/// lifts give the same blocks.
#[derive(Debug)]
pub struct Body {
    pub lifts: Vec<(FxHashSet<u64>, Weak<Vec<Block>>)>,
    pub blocks: Arc<Vec<Block>>,
}

/// A lift without callee summaries is kept alongside the recent ones made
/// with them.
const KEPT_LIFTS: usize = 3;

fn key(size: u64, targets: &FxHashSet<u64>) -> LiftKey {
    let mut targets: Vec<_> = targets.iter().copied().collect();
    targets.sort_unstable();
    (size, targets)
}

impl Lifts {
    /// A lift of the function whose every recorded answer `same` accepts.
    /// `same` is called without the lock held: answering may lift other
    /// functions.
    pub fn find(
        &self,
        addr: u64,
        size: u64,
        targets: &FxHashSet<u64>,
        same: impl Fn(u64, Summary) -> bool,
    ) -> Option<Lifted> {
        let kept = self
            .kept
            .lock()
            .expect("lifts lock")
            .get(&addr)
            .and_then(|kept| kept.get(&key(size, targets)))
            .cloned()
            .unwrap_or_default();
        kept.iter()
            .find(|lift| {
                lift.answers
                    .iter()
                    .all(|(target, summary)| same(*target, *summary))
            })
            .map(|lift| lift.blocks.clone())
    }

    /// Keeps a lift made with `answers` from its callees and returns it, or
    /// the one already kept for the same answers.
    pub fn record(
        &self,
        addr: u64,
        size: u64,
        targets: &FxHashSet<u64>,
        answers: Vec<(u64, Summary)>,
        without_summaries: bool,
        blocks: Lifted,
    ) -> Lifted {
        let mut lifts = self.kept.lock().expect("lifts lock");
        let kept = lifts
            .entry(addr)
            .or_default()
            .entry(key(size, targets))
            .or_default();
        if let Some(lift) = kept.iter().find(|lift| lift.answers == answers) {
            return lift.blocks.clone();
        }
        if kept.len() == KEPT_LIFTS {
            let oldest = kept
                .iter()
                .position(|lift| lift.without_summaries == without_summaries)
                .unwrap_or(0);
            kept.remove(oldest);
        }
        kept.push(Arc::new(CachedLift {
            answers,
            without_summaries,
            blocks: blocks.clone(),
        }));
        blocks
    }

    /// Drops the lifts of one function made with callee summaries. What
    /// asks for one again lifts again.
    pub fn forget_summarized(&self, addr: u64, size: u64, targets: &FxHashSet<u64>) {
        let mut lifts = self.kept.lock().expect("lifts lock");
        if let Some(kept) = lifts
            .get_mut(&addr)
            .and_then(|kept| kept.get_mut(&key(size, targets)))
        {
            kept.retain(|lift| lift.without_summaries);
        }
        self.bodies.lock().expect("bodies lock").remove(&addr);
    }

    pub fn forget(&self, addr: u64, size: u64, targets: &FxHashSet<u64>) {
        if let Some(kept) = self.kept.lock().expect("lifts lock").get_mut(&addr) {
            kept.remove(&key(size, targets));
        }
        self.bodies.lock().expect("bodies lock").remove(&addr);
    }

    /// Drops every lift of one function, whatever block starts it was asked
    /// for, and its body.
    pub fn forget_function(&self, addr: u64) {
        let forgotten = self.kept.lock().expect("lifts lock").remove(&addr);
        drop(forgotten);
        self.bodies.lock().expect("bodies lock").remove(&addr);
    }

    pub fn clear(&self) {
        self.kept.lock().expect("lifts lock").clear();
        self.bodies.lock().expect("bodies lock").clear();
    }

    pub fn body(&self, addr: u64) -> Option<Arc<Body>> {
        self.bodies.lock().expect("bodies lock").get(&addr).cloned()
    }

    pub fn keep_body(&self, addr: u64, body: Body) {
        self.bodies
            .lock()
            .expect("bodies lock")
            .insert(addr, Arc::new(body));
    }
}

#[cfg(test)]
mod tests;
