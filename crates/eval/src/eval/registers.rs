//! What each register holds, by its index.

use rustc_hash::FxHashMap;

use vlk_analysis::lift::execution::DIRECTION;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::TEMP_BASE;

const TEMPORARIES: RegisterIndex = 0x1000;

/// A value for each register that holds one. The machine's registers and the first
/// temporaries lie in arrays, as nearly every statement reads or writes one.
#[derive(Clone)]
pub(super) struct RegisterFile<T> {
    machine: Vec<Option<T>>,
    temporaries: Vec<Option<T>>,
    others: FxHashMap<RegisterIndex, T>,
    held: usize,
}

impl<T> Default for RegisterFile<T> {
    fn default() -> Self {
        Self {
            machine: Vec::new(),
            temporaries: Vec::new(),
            others: FxHashMap::default(),
            held: 0,
        }
    }
}

impl<T: Copy> RegisterFile<T> {
    #[inline]
    pub(super) fn get(&self, index: RegisterIndex) -> Option<T> {
        if index < TEMP_BASE {
            *self.machine.get(index as usize)?
        } else if index - TEMP_BASE < TEMPORARIES {
            *self.temporaries.get((index - TEMP_BASE) as usize)?
        } else {
            self.others.get(&index).copied()
        }
    }

    pub(super) fn contains(&self, index: RegisterIndex) -> bool {
        self.get(index).is_some()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.held == 0
    }

    #[inline]
    pub(super) fn insert(&mut self, index: RegisterIndex, value: T) {
        let registers = if index < TEMP_BASE {
            self.machine.get_mut(index as usize)
        } else {
            self.temporaries.get_mut((index - TEMP_BASE) as usize)
        };
        match registers {
            Some(Some(held)) => *held = value,
            _ => self.set(index, Some(value)),
        }
    }

    pub(super) fn remove(&mut self, index: RegisterIndex) {
        self.set(index, None);
    }

    pub(super) fn set(&mut self, index: RegisterIndex, value: Option<T>) {
        let now = usize::from(value.is_some());
        let (registers, place) = if index < TEMP_BASE {
            (&mut self.machine, index as usize)
        } else if index - TEMP_BASE < TEMPORARIES {
            (&mut self.temporaries, (index - TEMP_BASE) as usize)
        } else {
            let before = match value {
                Some(value) => self.others.insert(index, value),
                None => self.others.remove(&index),
            };
            self.held = self.held + now - usize::from(before.is_some());
            return;
        };
        if place >= registers.len() {
            if value.is_none() {
                return;
            }
            registers.resize(place + 1, None);
        }
        let before = std::mem::replace(&mut registers[place], value);
        self.held = self.held + now - usize::from(before.is_some());
    }

    /// Each register with its value, in no order.
    pub(super) fn iter(&self) -> impl Iterator<Item = (RegisterIndex, T)> {
        let held = |base: RegisterIndex, registers: &[Option<T>]| {
            let held = registers.iter().enumerate();
            held.filter_map(move |(place, value)| Some((base + place as RegisterIndex, (*value)?)))
                .collect::<Vec<_>>()
        };
        held(0, &self.machine)
            .into_iter()
            .chain(held(TEMP_BASE, &self.temporaries))
            .chain(self.others.iter().map(|(&index, &value)| (index, value)))
    }

    /// Takes out the temporaries, which belong to the function that runs, except for the
    /// direction flag, which a call hands on.
    pub(super) fn take_temporaries(&mut self) -> Self {
        let mut taken = Self {
            temporaries: std::mem::take(&mut self.temporaries),
            others: std::mem::take(&mut self.others),
            ..Self::default()
        };
        let held = taken.temporaries.iter().flatten().count() + taken.others.len();
        taken.held = held;
        self.held -= held;
        if let Some(direction) = taken.get(DIRECTION) {
            taken.remove(DIRECTION);
            self.insert(DIRECTION, direction);
        }
        taken
    }

    /// Gives back what `take_temporaries` took out, in place of those held now.
    pub(super) fn restore_temporaries(&mut self, mut taken: Self) {
        taken.set(DIRECTION, self.get(DIRECTION));
        self.take_temporaries();
        self.remove(DIRECTION);
        self.held += taken.held;
        self.temporaries = taken.temporaries;
        self.others = taken.others;
    }
}

impl<T: Copy> FromIterator<(RegisterIndex, T)> for RegisterFile<T> {
    fn from_iter<I: IntoIterator<Item = (RegisterIndex, T)>>(values: I) -> Self {
        let mut registers = Self::default();
        for (index, value) in values {
            registers.insert(index, value);
        }
        registers
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_call_keeps_the_temporaries_of_its_caller() {
        let far = TEMP_BASE + TEMPORARIES + 5;
        let mut registers: RegisterFile<u64> =
            [(3, 1), (TEMP_BASE + 2, 2), (DIRECTION, 0), (far, 4)]
                .into_iter()
                .collect();
        let taken = registers.take_temporaries();
        assert_eq!(registers.get(TEMP_BASE + 2), None);
        assert_eq!(registers.get(far), None);
        assert_eq!(registers.get(DIRECTION), Some(0));
        registers.insert(TEMP_BASE + 7, 9);
        registers.insert(DIRECTION, 1);
        registers.insert(3, 5);
        registers.restore_temporaries(taken);
        let mut held: Vec<_> = registers.iter().collect();
        held.sort_unstable();
        let mut expected = [(3, 5), (TEMP_BASE + 2, 2), (DIRECTION, 1), (far, 4)];
        expected.sort_unstable();
        assert_eq!(held, expected);
        for (index, _) in held {
            assert!(!registers.is_empty());
            registers.remove(index);
        }
        assert!(registers.is_empty());
    }
}
