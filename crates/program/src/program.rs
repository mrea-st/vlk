pub mod pairs32;

use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::{Arc, Mutex, Weak};

use vlk_base::error::LiftError;
use vlk_ir::ir::Block;
use vlk_loader::loader::{Image, ParameterKinds, Summary};

#[derive(Debug)]
pub struct Program {
    pub image: Image,
    pub summaries: std::sync::RwLock<FxHashMap<u64, Summary>>,
    /// Filled as the summaries of cycles settle, and for the others when
    /// asked or when every function is summarized at once.
    pub parameter_kinds: std::sync::RwLock<FxHashMap<u64, ParameterKinds>>,
    /// The functions whose parameter kinds are left until something asks,
    /// each with the call targets its summary was computed without a
    /// summary of.
    pub unkinded: std::sync::Mutex<FxHashMap<u64, Vec<u64>>>,
    /// The direct calls and jumps the code makes, by target: the address of
    /// each instruction. Built on first use.
    pub branches_to: std::sync::OnceLock<FxHashMap<u64, Vec<u64>>>,
    /// The functions `branches_to` lies in for each target, filled on demand.
    pub callers: std::sync::RwLock<FxHashMap<u64, Arc<[u64]>>>,
    /// The addresses the code computes relative to the program counter, as
    /// where a table begins. Built on first use.
    pub addressed: std::sync::OnceLock<rustc_hash::FxHashSet<u64>>,
    /// The functions some caller reads the float return register after,
    /// before anything else writes it. Built on first use.
    pub float_readers: std::sync::OnceLock<rustc_hash::FxHashSet<u64>>,
    /// Whether some caller reads what the function returns, filled on
    /// demand.
    pub result_reads: std::sync::Mutex<FxHashMap<u64, bool>>,
    /// How many integer results past the first the callers of each Go
    /// function read, for each number of callers in a row that may pass
    /// the results on by returning them; filled on demand.
    pub further_results: std::sync::Mutex<FxHashMap<(u64, u8), usize>>,
    /// How many result registers each function sets on every path to its
    /// returns, by its own code and what its callees return; none where its
    /// code does not tell. Filled on demand.
    pub results_set: std::sync::Mutex<FxHashMap<u64, Option<usize>>>,
    /// What each function returns as its own analysis decides, for the
    /// callers that return its result; filled on demand.
    pub returned_types: std::sync::Mutex<FxHashMap<u64, Option<vlk_types::types::CType>>>,
    pub lifts: Lifts,
    pub word_pairs: pairs32::Cache,
    /// The table each function leaves at the start of the object its first
    /// argument points to, as a constructor does, filled on demand.
    pub installs: std::sync::Mutex<FxHashMap<u64, Option<u64>>>,
    /// Built on first use.
    pub import_arguments: std::sync::OnceLock<ImportArguments>,
}

/// What the calls of the imports that nothing declares show, by the address of the
/// import's linkage stub or else of the slot that holds its address.
#[derive(Debug, Default)]
pub struct ImportArguments {
    /// The arguments each import takes, and its result.
    pub shown: FxHashMap<u64, Summary>,
    /// The calls, by address, whose next argument register may be one more argument.
    pub undecided: FxHashMap<u64, Undecided>,
}

/// A call that may pass more than it is known to.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Undecided {
    pub known: usize,
    /// The argument registers after the known ones that still hold parameters of the
    /// calling function.
    pub handed: Vec<u16>,
}

impl Program {
    #[must_use]
    pub fn new(image: Image) -> Self {
        Self {
            image,
            summaries: Default::default(),
            parameter_kinds: Default::default(),
            unkinded: Default::default(),
            branches_to: Default::default(),
            callers: Default::default(),
            addressed: Default::default(),
            float_readers: Default::default(),
            result_reads: Default::default(),
            further_results: Default::default(),
            results_set: Default::default(),
            returned_types: Default::default(),
            lifts: Default::default(),
            word_pairs: Default::default(),
            installs: Default::default(),
            import_arguments: Default::default(),
        }
    }
}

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
pub const KEPT_LIFTS: usize = 3;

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

    pub fn locked(&self) -> bool {
        self.kept.try_lock().is_err()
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

    pub fn most_kept(&self) -> usize {
        let lifts = self.kept.lock().expect("lifts lock");
        lifts
            .values()
            .flat_map(FxHashMap::values)
            .map(Vec::len)
            .max()
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests;
