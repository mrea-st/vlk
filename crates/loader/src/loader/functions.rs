use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Deref, DerefMut};
use std::sync::{Arc, Mutex, OnceLock};

use rustc_hash::FxHashMap;

use super::Function;

/// The functions by address, with the C++ virtual tables found from them. Any
/// change to the functions drops the tables, which are then found again.
#[derive(Debug, Default)]
pub struct Functions {
    by_address: BTreeMap<u64, Function>,
    virtual_tables: VirtualTables,
}

/// What is found of the C++ virtual tables, each part on first use.
#[derive(Debug, Default)]
pub struct VirtualTables {
    /// The address points of the tables.
    pub points: OnceLock<BTreeSet<u64>>,
    /// The functions each slot holds in the tables, the smallest first.
    pub slots: Mutex<FxHashMap<u64, Arc<[u64]>>>,
}

impl Functions {
    pub fn virtual_tables(&self) -> &VirtualTables {
        &self.virtual_tables
    }
}

impl From<BTreeMap<u64, Function>> for Functions {
    fn from(by_address: BTreeMap<u64, Function>) -> Self {
        Self {
            by_address,
            virtual_tables: VirtualTables::default(),
        }
    }
}

impl Deref for Functions {
    type Target = BTreeMap<u64, Function>;

    fn deref(&self) -> &Self::Target {
        &self.by_address
    }
}

impl DerefMut for Functions {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.virtual_tables = VirtualTables::default();
        &mut self.by_address
    }
}

impl<'a> IntoIterator for &'a Functions {
    type Item = (&'a u64, &'a Function);
    type IntoIter = std::collections::btree_map::Iter<'a, u64, Function>;

    fn into_iter(self) -> Self::IntoIter {
        self.by_address.iter()
    }
}
