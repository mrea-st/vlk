use std::collections::BTreeMap;

use rustc_hash::FxHashMap;

use super::LiftKey;

/// Entries of functions that take no more than `limit` together. Those not asked for the
/// longest make room for others.
#[derive(Debug)]
pub(super) struct Recent<T> {
    entries: FxHashMap<(u64, LiftKey), Entry<T>>,
    /// The entries in the order they were last asked for.
    order: BTreeMap<u64, (u64, LiftKey)>,
    next: u64,
    used: usize,
    limit: usize,
}

#[derive(Debug)]
struct Entry<T> {
    value: T,
    room: usize,
    asked: u64,
}

impl<T: Clone> Recent<T> {
    pub(super) fn new(limit: usize) -> Self {
        Self {
            entries: FxHashMap::default(),
            order: BTreeMap::new(),
            next: 0,
            used: 0,
            limit,
        }
    }

    pub(super) fn ask(&mut self, key: &(u64, LiftKey)) -> Option<T> {
        let entry = self.entries.get_mut(key)?;
        let asked = std::mem::replace(&mut entry.asked, self.next);
        let key = self.order.remove(&asked).expect("the place of an entry");
        self.order.insert(self.next, key);
        self.next += 1;
        Some(entry.value.clone())
    }

    pub(super) fn keep(&mut self, key: (u64, LiftKey), value: T, room: usize) {
        if room > self.limit || self.entries.contains_key(&key) {
            return;
        }
        self.used += room;
        let asked = self.next;
        self.order.insert(asked, key.clone());
        self.next += 1;
        self.entries.insert(key, Entry { value, room, asked });
        while self.used > self.limit
            && let Some((_, oldest)) = self.order.pop_first()
            && let Some(dropped) = self.entries.remove(&oldest)
        {
            self.used -= dropped.room;
        }
    }
}
