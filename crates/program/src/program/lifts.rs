use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::{Arc, Mutex, Weak};

use vlk_base::error::LiftError;
use vlk_ir::ir::{Block, Expr};

use super::{CallStates, Memo, Summary};

mod code;
mod packed;
mod recent;

use code::RunCode;
pub use code::{Code, FLAGS};
use packed::PackedLifts;

type Lifted = Result<Arc<Vec<Block>>, LiftError>;

/// Lifting reads nothing else that changes, so a lift whose callees all still answer
/// the same is the lift made again.
#[derive(Debug, Default)]
pub struct Lifts {
    /// What the calls in each function have in the argument registers, once without and once
    /// with what pairs of registers tell of results; none where it has no body. Those it calls
    /// ask for this, which takes less room than the lift it is read of.
    pub call_states: Memo<(u64, bool), Option<Arc<CallStates>>>,
    /// Lifts from before pairs of registers are found. Forgetting a lift leaves these.
    pub packed: PackedLifts,
    /// Lifts to run, and those whose callers read the flags they leave.
    pub executed: [RunCode; 2],
    kept: Mutex<FxHashMap<u64, KeptLifts>>,
    bodies: Mutex<FxHashMap<u64, Arc<Body>>>,
    tables: Mutex<FxHashMap<u64, KeptTables>>,
}

/// The size of the function and the block starts asked for.
type LiftKey = (u64, Vec<u64>);

type KeptLifts = FxHashMap<LiftKey, Vec<Arc<CachedLift>>>;

#[derive(Debug)]
struct CachedLift {
    answers: Answers,
    blocks: Lifted,
}

/// What each callee answered a lift, ascending by its address, none where nothing was known
/// of it: what every callee answers the lifts most often made and kept longest.
#[derive(Debug, Default, PartialEq)]
pub struct Answers(Box<[(u64, Option<Box<Summary>>)]>);

impl Answers {
    fn unknown(&self) -> bool {
        self.0.iter().all(|(_, answer)| answer.is_none())
    }

    /// Whether `same` accepts every answer.
    fn all(&self, same: impl Fn(u64, &Summary) -> bool) -> bool {
        let unknown = Summary::default();
        let mut answers = self.0.iter();
        answers.all(|(target, answer)| same(*target, answer.as_deref().unwrap_or(&unknown)))
    }
}

impl FromIterator<(u64, Summary)> for Answers {
    fn from_iter<T: IntoIterator<Item = (u64, Summary)>>(answers: T) -> Self {
        let unknown = Summary::default();
        let known = |answer| (answer != unknown).then(|| Box::new(answer));
        let mut answers: Vec<_> = answers
            .into_iter()
            .map(|(target, answer)| (target, known(answer)))
            .collect();
        answers.sort_unstable_by_key(|(target, _)| *target);
        Self(answers.into())
    }
}

/// A function's blocks with its jump tables applied, and the lift and the
/// tables they were made from.
#[derive(Debug)]
pub struct Body {
    pub lift: Weak<Vec<Block>>,
    pub tables: Arc<JumpTables>,
    pub blocks: Arc<Vec<Block>>,
}

/// The table of a jump through a register or through memory.
#[derive(Debug, Clone)]
pub struct JumpTable {
    pub block_start: u64,
    pub index: Expr,
    /// The low bits of the index the cases are compared with.
    pub width: u8,
    /// Where in the block the index has to be read, when not at its end.
    pub read_at: Option<usize>,
    pub cases: Vec<(i64, u64)>,
    pub default: Option<u64>,
    pub table: (u64, u64),
    /// Nothing limits the index, so the length is where the entries seem to end and the
    /// jump may take entries past it.
    pub estimated: bool,
}

impl JumpTable {
    #[must_use]
    pub fn targets(&self) -> Vec<u64> {
        let mut targets: Vec<u64> = self.cases.iter().map(|(_, target)| *target).collect();
        targets.extend(self.default);
        targets
    }
}

/// The jump tables found in a function by lifting it again from their cases.
#[derive(Debug, Default)]
pub struct JumpTables {
    /// What each callee answered those lifts.
    pub answers: Answers,
    /// The block starts the last of them was asked for, which holds the tables.
    pub starts: FxHashSet<u64>,
    pub found: Vec<JumpTable>,
}

/// What a search for tables began from, and whether in code whose 64-bit values are still
/// in pairs of registers.
type TablesKey = (LiftKey, bool);

type KeptTables = Vec<(TablesKey, Arc<JumpTables>)>;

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
        same: impl Fn(u64, &Summary) -> bool,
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
            .find(|lift| lift.answers.all(&same))
            .map(|lift| lift.blocks.clone())
    }

    /// Keeps a lift made with `answers` from its callees and returns it, or
    /// the one already kept for the same answers.
    pub fn record(
        &self,
        addr: u64,
        size: u64,
        targets: &FxHashSet<u64>,
        answers: Answers,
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
                .position(|lift| lift.answers.unknown() == answers.unknown())
                .unwrap_or(0);
            kept.remove(oldest);
        }
        kept.push(Arc::new(CachedLift {
            answers,
            blocks: blocks.clone(),
        }));
        blocks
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

    /// Drops what the calls in one function have in the argument registers.
    pub fn forget_call_states(&self, addr: u64) {
        for paired in [false, true] {
            self.call_states.remove((addr, paired));
        }
    }

    /// The number of functions with a lift that is kept.
    pub fn functions(&self) -> usize {
        self.kept.lock().expect("lifts lock").len()
    }

    /// Drops those of every function that `done` names.
    pub fn forget_all(&self, done: impl Fn(u64) -> bool) {
        let mut kept = self.kept.lock().expect("lifts lock");
        let forgotten: Vec<_> = kept.extract_if(|addr, _| done(*addr)).collect();
        drop(kept);
        drop(forgotten);
        let mut bodies = self.bodies.lock().expect("bodies lock");
        bodies.retain(|addr, _| !done(*addr));
        drop(bodies);
        self.call_states.retain(|(addr, _)| !done(*addr));
    }

    pub fn clear(&self) {
        let forgotten = std::mem::take(&mut *self.kept.lock().expect("lifts lock"));
        drop(forgotten);
        let forgotten = std::mem::take(&mut *self.bodies.lock().expect("bodies lock"));
        drop(forgotten);
        self.call_states.clear();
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

    /// The tables of the function a search from `starts` found whose every recorded
    /// answer `same` accepts: it would find them again. They are few, so forgetting the
    /// lifts leaves them.
    pub fn tables(
        &self,
        addr: u64,
        size: u64,
        starts: &FxHashSet<u64>,
        unpaired: bool,
        same: impl Fn(u64, &Summary) -> bool,
    ) -> Option<Arc<JumpTables>> {
        let kept = self
            .tables
            .lock()
            .expect("tables lock")
            .get(&addr)
            .cloned()?;
        let key = (key(size, starts), unpaired);
        kept.into_iter()
            .filter(|(searched, _)| *searched == key)
            .map(|(_, tables)| tables)
            .find(|tables| tables.answers.all(&same))
    }

    /// Keeps the tables a search from `starts` found.
    pub fn keep_tables(
        &self,
        addr: u64,
        size: u64,
        starts: &FxHashSet<u64>,
        unpaired: bool,
        tables: Arc<JumpTables>,
    ) {
        let mut all = self.tables.lock().expect("tables lock");
        let kept = all.entry(addr).or_default();
        if kept.len() == KEPT_LIFTS {
            kept.remove(0);
        }
        kept.push(((key(size, starts), unpaired), tables));
    }
}

#[cfg(test)]
mod tests;
