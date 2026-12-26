/// A map of few keys in one sorted list, for the state of a solver: cheap to copy, and to
/// look up while it is small.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Sorted<K, V>(Vec<(K, V)>);

impl<K, V> Default for Sorted<K, V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Copy + Ord, V: Copy + PartialEq> Sorted<K, V> {
    pub(super) fn with_capacity(count: usize) -> Self {
        Self(Vec::with_capacity(count))
    }

    fn place(&self, key: K) -> Result<usize, usize> {
        self.0.binary_search_by(|(held, _)| held.cmp(&key))
    }

    pub(super) fn get(&self, key: K) -> Option<V> {
        self.place(key).ok().map(|at| self.0[at].1)
    }

    /// Gives the value `key` had.
    pub(super) fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self.place(key) {
            Ok(at) => Some(std::mem::replace(&mut self.0[at].1, value)),
            Err(at) => {
                self.0.insert(at, (key, value));
                None
            }
        }
    }

    pub(super) fn remove(&mut self, key: K) {
        if let Ok(at) = self.place(key) {
            self.0.remove(at);
        }
    }

    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn clear(&mut self) {
        self.0.clear();
    }

    pub(super) fn iter(&self) -> std::iter::Copied<std::slice::Iter<'_, (K, V)>> {
        self.0.iter().copied()
    }

    pub(super) fn retain(&mut self, mut keep: impl FnMut(K, V) -> bool) {
        self.0.retain(|(key, value)| keep(*key, *value));
    }

    /// Keeps what `other` holds alike, and tells whether that changed anything.
    pub(super) fn agree(&mut self, other: &Self) -> bool {
        let before = self.0.len();
        self.retain(|key, value| other.get(key) == Some(value));
        self.0.len() != before
    }
}

impl<K: Copy + Ord, V: Copy + PartialEq> Extend<(K, V)> for Sorted<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, held: T) {
        for (key, value) in held {
            self.insert(key, value);
        }
    }
}

impl<K: Copy + Ord, V: Copy + PartialEq> FromIterator<(K, V)> for Sorted<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(held: T) -> Self {
        let mut found = Self::default();
        found.extend(held);
        found
    }
}
