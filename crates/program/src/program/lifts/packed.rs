use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use rustc_hash::{FxHashMap, FxHashSet};
use vlk_ir::ir::Block;

use super::{Answers, LiftKey, key};

/// The bytes that all of them may take together.
const ROOM: usize = 1 << 20;

/// What an entry takes besides its statements, about.
const ENTRY: usize = 128;

/// Lifts as they are before their calls are completed, made while nothing was known of any
/// callee: what many questions about a function begin from, at different times. Serialized,
/// they take a small part of the room and are read in a tenth of the time of another lift.
/// Those not asked for the longest make room for others.
#[derive(Debug, Default)]
pub struct PackedLifts(Mutex<Packed>);

#[derive(Debug, Default)]
struct Packed {
    lifts: FxHashMap<(u64, LiftKey), PackedLift>,
    /// The lifts in the order they were last asked for.
    order: BTreeMap<u64, (u64, LiftKey)>,
    next: u64,
    used: usize,
}

#[derive(Debug)]
struct PackedLift {
    callees: Arc<[u64]>,
    blocks: Arc<[u8]>,
    asked: u64,
}

impl PackedLift {
    fn room(&self) -> usize {
        ENTRY + self.blocks.len() + size_of_val(&*self.callees)
    }
}

impl PackedLifts {
    /// The lift of the function at `addr` from the block starts `targets`, where `unknown`
    /// accepts each of its callees.
    pub fn find(
        &self,
        addr: u64,
        size: u64,
        targets: &FxHashSet<u64>,
        unknown: impl Fn(u64) -> bool,
    ) -> Option<Vec<Block>> {
        let key = (addr, key(size, targets));
        let callees = {
            let packed = self.0.lock().expect("packed lifts lock");
            packed.lifts.get(&key)?.callees.clone()
        };
        // Answering may lift other functions.
        if !callees.iter().all(|callee| unknown(*callee)) {
            return None;
        }
        let blocks = self.0.lock().expect("packed lifts lock").ask(key)?;
        Some(postcard::from_bytes(&blocks).expect("a lift as it was written"))
    }

    /// Keeps `blocks`, lifted with `answers` from the callees.
    pub fn keep(
        &self,
        addr: u64,
        size: u64,
        targets: &FxHashSet<u64>,
        answers: &Answers,
        blocks: &[Block],
    ) {
        if !answers.unknown() {
            return;
        }
        let bytes = postcard::to_stdvec(blocks).expect("a lift holds nothing unwritable");
        let lift = PackedLift {
            callees: answers.0.iter().map(|(callee, _)| *callee).collect(),
            blocks: bytes.into(),
            asked: 0,
        };
        let key = (addr, key(size, targets));
        self.0.lock().expect("packed lifts lock").keep(key, lift);
    }
}

impl Packed {
    fn ask(&mut self, key: (u64, LiftKey)) -> Option<Arc<[u8]>> {
        let lift = self.lifts.get_mut(&key)?;
        self.order.remove(&lift.asked);
        lift.asked = self.next;
        self.order.insert(self.next, key);
        self.next += 1;
        Some(lift.blocks.clone())
    }

    fn keep(&mut self, key: (u64, LiftKey), mut lift: PackedLift) {
        if lift.room() > ROOM || self.lifts.contains_key(&key) {
            return;
        }
        self.used += lift.room();
        lift.asked = self.next;
        self.order.insert(self.next, key.clone());
        self.next += 1;
        self.lifts.insert(key, lift);
        while self.used > ROOM
            && let Some((_, oldest)) = self.order.pop_first()
            && let Some(dropped) = self.lifts.remove(&oldest)
        {
            self.used -= dropped.room();
        }
    }
}
