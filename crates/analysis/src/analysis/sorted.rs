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
    fn place(&self, key: K) -> Result<usize, usize> {
        if self.0.last().is_none_or(|(last, _)| *last < key) {
            return Err(self.0.len());
        }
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

    /// The keys, ascending, that this and `other` do not hold alike.
    pub(super) fn differing<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = K> + 'a
    where
        K: 'a,
        V: 'a,
    {
        let differs = |(key, one, other): (K, Option<V>, Option<V>)| (one != other).then_some(key);
        self.beside(other).filter_map(differs)
    }

    /// The keys, ascending, that this or `other` holds, with what each of them holds.
    pub(super) fn beside(&self, other: &Self) -> impl Iterator<Item = (K, Option<V>, Option<V>)> {
        let (mut one, mut other) = (self.iter().peekable(), other.iter().peekable());
        std::iter::from_fn(move || {
            let key = match (one.peek(), other.peek()) {
                (Some(first), Some(second)) => first.0.min(second.0),
                (first, second) => first.or(second)?.0,
            };
            let one = one.next_if(|(first, _)| *first == key);
            let other = other.next_if(|(first, _)| *first == key);
            Some((key, one.map(|held| held.1), other.map(|held| held.1)))
        })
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_not_held_alike_come_once_and_ascending() {
        let one: Sorted<u32, char> = [(1, 'a'), (3, 'b'), (4, 'c'), (7, 'd')]
            .into_iter()
            .collect();
        let other = [(9, 'e'), (4, 'x'), (3, 'b'), (2, 'f')]
            .into_iter()
            .collect();
        assert_eq!(one.differing(&other).collect::<Vec<_>>(), [1, 2, 4, 7, 9]);
        assert_eq!(one.differing(&one).count(), 0);
    }
}
