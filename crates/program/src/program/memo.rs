use std::hash::Hash;
use std::sync::RwLock;

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Answers found on demand. No lock is held while one is computed, so computing it may
/// ask for others; two threads that ask at once compute it twice and get the same.
#[derive(Debug)]
pub struct Memo<K, V>(RwLock<FxHashMap<K, V>>);

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Self(RwLock::default())
    }
}

impl<K: Copy + Eq + Hash, V: Clone> Memo<K, V> {
    pub fn get(&self, key: K) -> Option<V> {
        self.0.read().expect("memo lock").get(&key).cloned()
    }

    pub fn contains(&self, key: K) -> bool {
        self.0.read().expect("memo lock").contains_key(&key)
    }

    pub fn get_or(&self, key: K, compute: impl FnOnce() -> V) -> V {
        self.get(key).unwrap_or_else(|| {
            let found = compute();
            self.insert(key, found.clone());
            found
        })
    }

    /// The answer for `key`, and whether it rests on a key `active` holds, one still
    /// being decided further up, which is answered `meanwhile`. An answer that does
    /// holds only below that key and is not kept.
    pub fn decide(
        &self,
        key: K,
        active: &mut FxHashSet<K>,
        meanwhile: V,
        compute: impl FnOnce(&mut FxHashSet<K>) -> (V, bool),
    ) -> (V, bool) {
        if let Some(known) = self.get(key) {
            return (known, false);
        }
        if !active.insert(key) {
            return (meanwhile, true);
        }
        let (found, provisional) = compute(active);
        active.remove(&key);
        if !provisional {
            self.insert(key, found.clone());
        }
        (found, provisional)
    }

    pub fn insert(&self, key: K, value: V) {
        self.0.write().expect("memo lock").insert(key, value);
    }

    pub fn remove(&self, key: K) {
        self.0.write().expect("memo lock").remove(&key);
    }

    pub fn retain(&self, kept: impl Fn(&K) -> bool) {
        let mut answers = self.0.write().expect("memo lock");
        answers.retain(|key, _| kept(key));
    }

    /// Lets go of every answer; one asked for again is computed again.
    pub fn clear(&self) {
        *self.0.write().expect("memo lock") = FxHashMap::default();
    }

    pub fn extend(&self, found: impl IntoIterator<Item = (K, V)>) {
        self.0.write().expect("memo lock").extend(found);
    }

    #[expect(
        clippy::len_without_is_empty,
        reason = "Only the count of answers is asked."
    )]
    pub fn len(&self) -> usize {
        self.0.read().expect("memo lock").len()
    }

    /// Every answer found so far, in the order of the keys.
    pub fn entries(&self) -> Vec<(K, V)>
    where
        K: Ord,
    {
        let mut entries: Vec<(K, V)> = self
            .0
            .read()
            .expect("memo lock")
            .iter()
            .map(|(key, value)| (*key, value.clone()))
            .collect();
        entries.sort_unstable_by_key(|(key, _)| *key);
        entries
    }
}

impl<K: Copy + Ord + Hash + Serialize, V: Clone + Serialize> Serialize for Memo<K, V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.entries().serialize(serializer)
    }
}

impl<'de, K: Eq + Hash + Deserialize<'de>, V: Deserialize<'de>> Deserialize<'de> for Memo<K, V> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let entries = Vec::<(K, V)>::deserialize(deserializer)?;
        Ok(Self(RwLock::new(entries.into_iter().collect())))
    }
}

/// How a value found at most once is saved.
pub(super) mod whole {
    use std::sync::OnceLock;

    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<T: Serialize, S: Serializer>(
        value: &OnceLock<T>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        value.get().serialize(serializer)
    }

    pub fn deserialize<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<OnceLock<T>, D::Error> {
        Ok(Option::<T>::deserialize(deserializer)?.map_or_else(OnceLock::new, OnceLock::from))
    }
}

#[cfg(test)]
mod tests;
