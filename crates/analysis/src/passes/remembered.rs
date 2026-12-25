//! What registers are known to hold while a pass walks the statements of a block.

use std::hash::Hash;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use vlk_ir::ir::visit::{collect_reads, for_each_write, reads_memory};
use vlk_ir::ir::{Expr, Stmt, StmtKind};

struct Entry<V> {
    value: V,
    /// The registers it holds for: the one that holds the value and those it reads.
    registers: FxHashSet<RegisterIndex>,
    memory: bool,
}

/// Values by what holds them, each until a statement writes what it holds for.
pub(crate) struct Remembered<K, V> {
    entries: FxHashMap<K, Entry<V>>,
    users: FxHashMap<RegisterIndex, FxHashSet<K>>,
}

impl<K, V> Default for Remembered<K, V> {
    fn default() -> Self {
        Self {
            entries: FxHashMap::default(),
            users: FxHashMap::default(),
        }
    }
}

impl<K: Copy + Eq + Hash, V> Remembered<K, V> {
    pub fn get(&self, key: K) -> Option<&V> {
        self.entries.get(&key).map(|entry| &entry.value)
    }

    /// Remembers that `register`, which was just assigned, holds `value`, computed from
    /// `sources`, where these are the same after the assignment as before it.
    pub fn insert(&mut self, key: K, value: V, register: RegisterIndex, sources: &[&Expr]) {
        let mut registers = FxHashSet::default();
        for source in sources {
            collect_reads(source, &mut registers);
        }
        if !registers.insert(register) {
            return;
        }
        self.remove(key);
        for used in &registers {
            self.users.entry(*used).or_default().insert(key);
        }
        let memory = sources.iter().any(|source| reads_memory(source));
        self.entries.insert(
            key,
            Entry {
                value,
                registers,
                memory,
            },
        );
    }

    fn remove(&mut self, key: K) {
        let Some(entry) = self.entries.remove(&key) else {
            return;
        };
        for register in entry.registers {
            if let Some(users) = self.users.get_mut(&register) {
                users.remove(&key);
            }
        }
    }

    /// Forgets what `stmt` may change.
    pub fn step(&mut self, stmt: &Stmt) {
        if self.entries.is_empty() {
            return;
        }
        for_each_write(stmt, |register| {
            for key in self.users.remove(&register).unwrap_or_default() {
                self.remove(key);
            }
        });
        // Only these leave memory as it was.
        if !matches!(
            &stmt.kind,
            StmtKind::Assign { .. } | StmtKind::Br { .. } | StmtKind::Brif { .. }
        ) {
            let read: Vec<K> = self
                .entries
                .iter()
                .filter(|(_, entry)| entry.memory)
                .map(|(key, _)| *key)
                .collect();
            for key in read {
                self.remove(key);
            }
        }
    }
}
