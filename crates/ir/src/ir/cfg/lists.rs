use std::ops::Index;

/// A list for each of several things in turn, as each block of a function, all in one
/// vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lists<T> {
    items: Vec<T>,
    /// Where each list ends in `items`; it begins where the one before ends.
    ends: Vec<usize>,
}

impl<T> Lists<T> {
    pub fn with_capacity(lists: usize) -> Self {
        Self {
            items: Vec::with_capacity(lists),
            ends: Vec::with_capacity(lists),
        }
    }

    /// Adds a list that holds `items`.
    pub fn push(&mut self, items: impl IntoIterator<Item = T>) {
        self.items.extend(items);
        self.ends.push(self.items.len());
    }

    pub fn len(&self) -> usize {
        self.ends.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &[T]> + DoubleEndedIterator {
        (0..self.len()).map(|at| &self[at])
    }

    /// The items of every list.
    pub fn items(&self) -> &[T] {
        &self.items
    }
}

impl Lists<usize> {
    /// For each of the things, those whose lists hold it, ascending and once for each time
    /// they do.
    #[must_use]
    pub fn reversed(&self) -> Self {
        // Where each list goes on as it fills, from where it begins to its end.
        let mut ends = vec![0; self.len()];
        for item in &self.items {
            ends[*item] += 1;
        }
        let mut begin = 0;
        for end in &mut ends {
            begin += std::mem::replace(end, begin);
        }
        let mut items = vec![0; self.items.len()];
        for (at, list) in self.iter().enumerate() {
            for item in list {
                items[ends[*item]] = at;
                ends[*item] += 1;
            }
        }
        Self { items, ends }
    }
}

impl<T> Index<usize> for Lists<T> {
    type Output = [T];

    fn index(&self, at: usize) -> &[T] {
        let begin = at.checked_sub(1).map_or(0, |before| self.ends[before]);
        &self.items[begin..self.ends[at]]
    }
}

impl<T, I: IntoIterator<Item = T>> FromIterator<I> for Lists<T> {
    fn from_iter<L: IntoIterator<Item = I>>(lists: L) -> Self {
        let lists = lists.into_iter();
        let mut all = Self::with_capacity(lists.size_hint().0);
        lists.for_each(|list| all.push(list));
        all
    }
}
