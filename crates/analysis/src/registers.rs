//! Maps and sets of registers that find one by its number instead of its hash.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{TEMP_BASE, VALUE_BASE};

/// A cell for each register up to the highest one asked for. The registers of the machine, the
/// temporaries and variables, and the values of the SSA form are each numbered from a base of
/// their own.
#[derive(Clone, Debug)]
struct Cells<T>([Vec<T>; 3]);

impl<T> Default for Cells<T> {
    fn default() -> Self {
        Self([Vec::new(), Vec::new(), Vec::new()])
    }
}

/// The part of [`Cells`] that `register` is in, and its place there.
fn place(register: RegisterIndex) -> (usize, usize) {
    match register {
        VALUE_BASE.. => (2, (register - VALUE_BASE) as usize),
        TEMP_BASE.. => (1, (register - TEMP_BASE) as usize),
        _ => (0, register as usize),
    }
}

impl<T: Copy + Default> Cells<T> {
    fn get(&self, part: usize, at: usize) -> T {
        self.0[part].get(at).copied().unwrap_or_default()
    }

    fn at(&mut self, part: usize, at: usize) -> &mut T {
        let cells = &mut self.0[part];
        if at >= cells.len() {
            cells.resize(at + 1, T::default());
        }
        &mut cells[at]
    }
}

/// A map from registers, which keeps the order they came in.
#[derive(Clone, Debug)]
pub(crate) struct RegisterMap<T> {
    /// Where the entry of each register is, counted from 1.
    places: Cells<u32>,
    entries: Vec<(RegisterIndex, T)>,
}

impl<T> Default for RegisterMap<T> {
    fn default() -> Self {
        Self {
            places: Cells::default(),
            entries: Vec::new(),
        }
    }
}

impl<T> RegisterMap<T> {
    fn position(&self, register: RegisterIndex) -> Option<usize> {
        let (part, at) = place(register);
        (self.places.get(part, at) as usize).checked_sub(1)
    }

    pub fn get(&self, register: RegisterIndex) -> Option<&T> {
        self.position(register).map(|at| &self.entries[at].1)
    }

    pub fn or_default(&mut self, register: RegisterIndex) -> &mut T
    where
        T: Default,
    {
        let (part, at) = place(register);
        let position = self.places.at(part, at);
        if *position == 0 {
            self.entries.push((register, T::default()));
            *position = self.entries.len() as u32;
        }
        &mut self.entries[*position as usize - 1].1
    }

    pub fn iter(&self) -> impl Iterator<Item = (RegisterIndex, &T)> {
        self.entries
            .iter()
            .map(|(register, value)| (*register, value))
    }

    pub fn into_entries(self) -> impl Iterator<Item = (RegisterIndex, T)> {
        self.entries.into_iter()
    }
}

/// A set of registers.
#[derive(Clone, Debug, Default)]
pub(crate) struct RegisterSet {
    held: Cells<u64>,
}

impl RegisterSet {
    pub fn contains(&self, register: RegisterIndex) -> bool {
        let (part, at) = place(register);
        self.held.get(part, at / 64) >> (at % 64) & 1 != 0
    }

    /// Whether `register` was not in the set yet.
    pub fn insert(&mut self, register: RegisterIndex) -> bool {
        let (part, at) = place(register);
        let word = self.held.at(part, at / 64);
        let before = *word;
        *word |= 1 << (at % 64);
        *word != before
    }
}

impl Extend<RegisterIndex> for RegisterSet {
    fn extend<I: IntoIterator<Item = RegisterIndex>>(&mut self, registers: I) {
        for register in registers {
            self.insert(register);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOME: [RegisterIndex; 7] = [
        VALUE_BASE + 70,
        3,
        TEMP_BASE,
        383,
        TEMP_BASE + 0x1000,
        VALUE_BASE,
        0,
    ];

    #[test]
    fn a_map_holds_what_each_register_was_given_in_the_order_they_came() {
        let mut map = RegisterMap::default();
        for (at, register) in SOME.into_iter().enumerate() {
            assert_eq!(map.get(register), None);
            *map.or_default(register) += at;
            *map.or_default(register) += 1;
        }
        let held: Vec<_> = map.iter().map(|(register, at)| (register, *at)).collect();
        assert_eq!(held, SOME.into_iter().zip(1..).collect::<Vec<_>>());
        assert_eq!(map.get(1), None);
        assert_eq!(map.get(VALUE_BASE + 1000), None);
    }

    #[test]
    fn a_set_holds_what_was_put_in() {
        let mut set = RegisterSet::default();
        for register in SOME {
            assert!(!set.contains(register));
            assert!(set.insert(register));
            assert!(!set.insert(register));
        }
        assert!(SOME.into_iter().all(|register| set.contains(register)));
        assert!(!set.contains(1) && !set.contains(VALUE_BASE + 71));
    }
}
