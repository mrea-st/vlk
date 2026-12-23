mod itanium;
mod msvc;
mod references;

pub(crate) use itanium::type_name as itanium_type_name;
pub(crate) use msvc::type_name as msvc_type_name;

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use super::Image;
use vlk_base::target::{Format, Isa};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Class {
    pub name: String,
    #[serde(
        serialize_with = "vlk_base::addr::serialize",
        deserialize_with = "vlk_base::addr::deserialize"
    )]
    pub type_info: u64,
    /// Direct bases, in runtime descriptor order.
    pub bases: Vec<Base>,
    /// Virtual tables for this class, including secondary address points.
    pub vtables: Vec<Vtable>,
}

/// One direct base relationship. RTTI does not describe data member sizes.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Base {
    pub name: String,
    /// Byte offset in a complete object, if fixed or resolved from its table.
    pub offset: Option<i64>,
    pub is_virtual: bool,
    pub is_public: bool,
    /// Itanium vtable displacement used to look up a virtual base offset.
    pub vtable_offset: Option<i64>,
    /// MSVC vbptr offset and vbtable displacement for a virtual base.
    pub vbtable: Option<VirtualBase>,
}

/// MSVC's dynamic virtual base location.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct VirtualBase {
    pub pointer_offset: i32,
    /// Byte offset of the signed displacement in the vbtable.
    pub entry_offset: i32,
    /// Fixed displacement added after the virtual adjustment.
    pub member_offset: i32,
}

/// A virtual table address point, where the first method pointer resides.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Vtable {
    #[serde(
        serialize_with = "vlk_base::addr::serialize",
        deserialize_with = "vlk_base::addr::deserialize"
    )]
    pub address: u64,
    /// Offset of this table's subobject within the complete object.
    pub offset: i64,
    /// MSVC displacement to a construction-time vtordisp field; absent for Itanium.
    pub construction_displacement: Option<u32>,
    /// Methods in slot order, ending at the first unrecognized entry.
    pub methods: Vec<Method>,
}

/// One virtual method entry. Names absent from the file remain unknown.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Method {
    /// Zero-based pointer slot.
    pub slot: u64,
    /// Code address, which may be an adjustment thunk.
    #[serde(
        serialize_with = "vlk_base::addr::serialize",
        deserialize_with = "vlk_base::addr::deserialize"
    )]
    pub address: u64,
    pub name: Option<String>,
}

impl Image {
    pub fn classes(&self) -> &Classes {
        self.classes.get_or_init(|| {
            if self.go {
                return Classes::default();
            }
            match self.format {
                Format::Elf | Format::MachO => itanium::read(self),
                Format::Pe => msvc::read(self),
                _ => Vec::new(),
            }
            .into()
        })
    }
}

pub(super) use super::image_reads::text;
pub use super::image_reads::word;

fn methods(image: &Image, address: u64) -> Vec<Method> {
    let mut methods = Vec::new();
    let width = u64::from(vlk_arch::arch::pointer_bytes(image.isa));
    for slot in 0..4096 {
        let Some(at) = address.checked_add(slot * width) else {
            break;
        };
        let Some(target) = word(image, at, width) else {
            break;
        };
        let target = image.code_address(target);
        if !image
            .section_at(target)
            .is_some_and(|section| section.executable)
        {
            // Undefined pure virtual entries may still have dynamic relocations.
            if image
                .import_addends
                .get(&at)
                .is_none_or(|addend| *addend == 0)
                && let Some(name) = image.imports.get(&at)
                && matches!(
                    name.trim_start_matches('_'),
                    "cxa_pure_virtual" | "cxa_deleted_virtual" | "purecall"
                )
            {
                methods.push(Method {
                    slot,
                    address: target,
                    name: Some(super::demangle_name(name)),
                });
                continue;
            }
            break;
        }
        methods.push(Method {
            slot,
            address: target,
            name: image
                .functions
                .get(&target)
                .and_then(|function| function.name.clone()),
        });
    }
    methods
}

#[cfg(test)]
mod tests;

pub(super) fn discover(image: &mut Image) {
    if image.relocatable {
        return;
    }
    let mut addresses = std::collections::BTreeSet::new();
    let mut thumb_addresses = std::collections::BTreeSet::new();
    for class in image.classes() {
        for table in &class.vtables {
            for method in &table.methods {
                if image.isa == Isa::Arm32
                    && let Some(at) = method
                        .slot
                        .checked_mul(4)
                        .and_then(|offset| table.address.checked_add(offset))
                    && word(image, at, 4).is_some_and(|pointer| pointer & 1 != 0)
                {
                    thumb_addresses.insert(method.address);
                }
                if !image.functions.contains_key(&method.address)
                    && image
                        .section_at(method.address)
                        .is_some_and(|section| section.executable)
                {
                    addresses.insert(method.address);
                }
            }
        }
    }
    for address in thumb_addresses {
        image.arm_modes.insert(address, super::ArmMode::Thumb);
    }
    let mut thunks = Vec::new();
    if image.format == Format::Pe && image.isa == Isa::X86_64 {
        for &address in &addresses {
            if let Some(thunk) = msvc::adjustment_thunk(image, address) {
                thunks.push((address, thunk));
            }
        }
    }
    for address in addresses {
        super::upsert(
            &mut image.functions,
            address,
            None,
            None,
            super::NameSource::Rtti,
        );
    }
    for (address, thunk) in thunks {
        super::upsert(
            &mut image.functions,
            thunk.target,
            None,
            None,
            super::NameSource::Rtti,
        );
        if let Some(function) = image.functions.get_mut(&address) {
            function.size = Some(thunk.size);
            function.size_estimated = false;
        }
    }
}

/// The classes of an image, with what derives from what.
#[derive(Debug, Clone, Default, Serialize)]
#[serde(transparent)]
pub struct Classes {
    list: Vec<Class>,
    /// The first class of each name.
    #[serde(skip)]
    by_name: FxHashMap<String, usize>,
    /// The classes that name each as a direct base.
    #[serde(skip)]
    derived: FxHashMap<String, Vec<usize>>,
    /// The addresses of the methods in virtual tables.
    #[serde(skip)]
    methods: FxHashSet<u64>,
}

impl From<Vec<Class>> for Classes {
    fn from(list: Vec<Class>) -> Self {
        let mut by_name = FxHashMap::default();
        let mut derived: FxHashMap<String, Vec<usize>> = FxHashMap::default();
        for (index, class) in list.iter().enumerate() {
            by_name.entry(class.name.clone()).or_insert(index);
            for base in &class.bases {
                derived.entry(base.name.clone()).or_default().push(index);
            }
        }
        let methods = list
            .iter()
            .flat_map(|class| &class.vtables)
            .flat_map(|table| &table.methods)
            .map(|method| method.address)
            .collect();
        Self {
            list,
            by_name,
            derived,
            methods,
        }
    }
}

impl std::ops::Deref for Classes {
    type Target = [Class];

    fn deref(&self) -> &[Class] {
        &self.list
    }
}

impl<'a> IntoIterator for &'a Classes {
    type Item = &'a Class;
    type IntoIter = std::slice::Iter<'a, Class>;

    fn into_iter(self) -> Self::IntoIter {
        self.list.iter()
    }
}

impl Classes {
    pub fn is_method(&self, address: u64) -> bool {
        self.methods.contains(&address)
    }

    pub fn index(&self, name: &str) -> Option<usize> {
        self.by_name.get(name).copied()
    }

    /// The classes named `name` and all that derive from them.
    fn family(&self, name: &str) -> FxHashSet<usize> {
        let mut family = FxHashSet::default();
        let mut names = FxHashSet::from_iter([name]);
        let mut pending = vec![name];
        family.extend(self.index(name));
        while let Some(name) = pending.pop() {
            for &index in self.derived.get(name).into_iter().flatten() {
                family.insert(index);
                let name = self.list[index].name.as_str();
                if names.insert(name) {
                    pending.push(name);
                }
            }
        }
        // Another class of a derived one's name counts as derived too.
        if self.by_name.len() < self.list.len() {
            family.extend(
                (0..self.list.len())
                    .filter(|index| names.contains(self.list[*index].name.as_str())),
            );
        }
        family
    }

    /// Possible methods at a slot of a pointer to the named base subobject.
    pub fn virtual_targets(&self, name: &str, slot: u64) -> FxHashSet<u64> {
        let mut targets = FxHashSet::default();
        for index in self.family(name) {
            let class = &self.list[index];
            let (offsets, unknown) = self.base_offsets(class, name);
            for table in &class.vtables {
                if unknown || offsets.contains(&table.offset) {
                    for method in &table.methods {
                        if method.slot == slot {
                            targets.insert(method.address);
                        }
                    }
                }
            }
        }
        targets
    }

    /// Where objects of `class` hold their subobjects named `name`, and
    /// whether there may be others.
    fn base_offsets(&self, class: &Class, name: &str) -> (FxHashSet<i64>, bool) {
        let mut pending = vec![(class.name.as_str(), 0i64)];
        let mut visited = FxHashSet::default();
        let mut offsets = FxHashSet::default();
        let mut unknown = false;
        while let Some((current, offset)) = pending.pop() {
            if visited.len() >= 4096 {
                return (offsets, true);
            }
            if !visited.insert((current, offset)) {
                continue;
            }
            if current == name {
                offsets.insert(offset);
                continue;
            }
            let Some(current) = self.index(current).map(|index| &self.list[index]) else {
                unknown = true;
                continue;
            };
            for base in &current.bases {
                if base.is_virtual && current.name != class.name {
                    unknown = true;
                    continue;
                }
                let Some(next) = base.offset.and_then(|base| offset.checked_add(base)) else {
                    unknown = true;
                    continue;
                };
                pending.push((base.name.as_str(), next));
            }
        }
        (offsets, unknown)
    }
}
