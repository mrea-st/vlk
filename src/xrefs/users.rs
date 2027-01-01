//! Which functions use what, read from their instructions one by one. That takes a small part
//! of the time of the index, which lifts every function, and misses what an instruction does
//! not name by itself: the target of an indirect call, and an address that several
//! instructions compute, but for the page and offset of an `AArch64` one.

use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::FxHashMap;

use super::strings;
use crate::loader::discover::Reference;
use crate::loader::{Image, Pointer, demangle_name};

/// A function or datum of another module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    /// Of the stub that calls go through, or else of the slot that holds its address.
    pub address: u64,
    pub name: String,
    pub library: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Text {
    pub address: u64,
    pub text: String,
}

#[derive(Debug, Default)]
pub struct Users {
    /// By the address used, each function that uses it and how often, in order.
    users: FxHashMap<u64, Vec<(u64, u32)>>,
    /// The address each slot and stub of an import, or stub of a function, stands for.
    known: FxHashMap<u64, u64>,
    pub imports: Vec<Import>,
    /// What the program uses or keeps among its literals.
    pub texts: Vec<Text>,
}

impl Users {
    pub(crate) fn build(image: &Image) -> Self {
        let (imports, mut known) = imports(image);
        known.extend(&image.local_stubs);
        let mut users: FxHashMap<u64, Vec<(u64, u32)>> = FxHashMap::default();
        for function in image.functions.values() {
            if function.is_import_stub() || !image.has_code(function.addr) {
                continue;
            }
            let mut used: BTreeMap<u64, u32> = BTreeMap::new();
            crate::disasm::references(image, function, &mut |reference| {
                let address = used_by(image, &known, reference);
                if let Some(address) = address.filter(|address| *address != function.addr) {
                    *used.entry(address).or_default() += 1;
                }
            });
            for (address, times) in used {
                users
                    .entry(address)
                    .or_default()
                    .push((function.addr, times));
            }
        }
        let texts = texts(image, users.keys().copied());
        Self {
            users,
            known,
            imports,
            texts,
        }
    }

    /// The address that what is reached at `address` is known by: that of an import for its
    /// slots and stubs, and that of a function for its stub.
    #[must_use]
    pub fn known(&self, address: u64) -> u64 {
        self.known.get(&address).copied().unwrap_or(address)
    }

    /// The functions that use what is at `address`, each with how often.
    #[must_use]
    pub fn of(&self, address: u64) -> &[(u64, u32)] {
        self.users.get(&address).map_or(&[], Vec::as_slice)
    }
}

/// What `reference` uses: an import by the address it is known by, and what a slot of the
/// linker leads to in place of the slot.
fn used_by(image: &Image, known: &FxHashMap<u64, u64>, reference: Reference) -> Option<u64> {
    let (Reference::Branch(address) | Reference::Data(address)) = reference;
    let address = image.code_address(address);
    if let Some(known) = known.get(&address) {
        return Some(*known);
    }
    if image.functions.contains_key(&address) {
        return Some(address);
    }
    let section = image.section_at(address)?;
    if section.executable || matches!(reference, Reference::Branch(_)) {
        return None;
    }
    let slot = section.name.contains("got");
    match image.read_pointer(address).filter(|_| slot) {
        Some(Pointer::Address(target)) => Some(image.code_address(target)),
        _ => Some(address),
    }
}

/// What the image imports, and the address each slot and stub of an import stands for.
fn imports(image: &Image) -> (Vec<Import>, FxHashMap<u64, u64>) {
    let mut imports: BTreeMap<String, Import> = BTreeMap::new();
    let mut places = FxHashMap::default();
    let libraries = &image.import_libraries;
    for function in image.functions.values().filter(|function| {
        function.is_import_stub() && !image.local_stubs.contains_key(&function.addr)
    }) {
        let Some(name) = &function.name else {
            continue;
        };
        let import = imports.entry(name.clone()).or_insert_with(|| Import {
            address: function.addr,
            name: name.clone(),
            library: libraries.get(&function.addr).cloned(),
        });
        places.insert(function.addr, import.address);
    }
    for (slot, name) in &image.imports {
        let name = demangle_name(name);
        let import = imports.entry(name.clone()).or_insert_with(|| Import {
            address: *slot,
            name,
            library: None,
        });
        if import.library.is_none() {
            import.library = libraries.get(slot).cloned();
        }
        places.insert(*slot, import.address);
    }
    (imports.into_values().collect(), places)
}

/// The texts that begin at one of the addresses `used`, or that a section holds which has
/// nothing else, or that a pointer the loader sets points at.
fn texts(image: &Image, used: impl Iterator<Item = u64>) -> Vec<Text> {
    let mut places: BTreeSet<u64> = used.collect();
    places.extend(image.relocated.addresses.values());
    for section in image
        .sections
        .iter()
        .filter(|section| section.name == "__cstring")
    {
        let bytes = image
            .bytes_from(section.vaddr, section.size)
            .unwrap_or_default();
        let ends = (1..).zip(bytes).filter(|(_, byte)| **byte == 0);
        places.extend(ends.map(|(after, _)| section.vaddr + after));
        places.insert(section.vaddr);
    }
    let text = |address| {
        let text = strings::whole_at(image, address)?;
        Some(Text { address, text })
    };
    places.into_iter().filter_map(text).collect()
}
