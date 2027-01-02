mod program;

use super::names::Known;
pub use program::callee_names;
use rustc_hash::{FxHashMap, FxHashSet};
use std::hash::BuildHasher;
use vlk_arch::arch::RegisterIndex;

#[derive(Clone)]
pub struct FunctionSymbols<'symbols> {
    symbols: &'symbols Symbols,
    pub addresses: bool,
    /// Comments printed after the call an instruction makes.
    pub call_comments: std::collections::BTreeMap<u64, Vec<String>>,
    /// Comments of a project, each with the instruction it is about.
    pub comments: Vec<(u64, String)>,
    /// The instructions of the function, where there are such comments.
    pub instructions: Vec<u64>,
    /// The entries of `written` whose variables are not in the printed code, so that their
    /// types take no part in it.
    pub(super) untyped: Vec<usize>,
}

impl<'symbols> FunctionSymbols<'symbols> {
    pub fn new(symbols: &'symbols Symbols) -> Self {
        Self {
            symbols,
            addresses: false,
            call_comments: Default::default(),
            comments: Vec::new(),
            instructions: Vec::new(),
            untyped: Vec::new(),
        }
    }
}

impl std::ops::Deref for FunctionSymbols<'_> {
    type Target = Symbols;

    fn deref(&self) -> &Self::Target {
        self.symbols
    }
}

#[derive(Default, Clone)]
pub struct Symbols {
    /// Linkage stubs call imports rather than defining another C function.
    pub import_thunks: FxHashSet<u64>,
    /// Go runtime parameter types used to infer pointer values stored on the stack.
    pub runtime_parameters: FxHashMap<u64, Vec<vlk_types::types::CType>>,
    pub user_definitions: FxHashSet<String>,
    /// Functions no symbol names, which a project may.
    pub unnamed_functions: FxHashSet<u64>,
    /// Functions in Thumb code, which a pointer reaches with the low bit set.
    pub thumb_functions: FxHashSet<u64>,
    pub original_functions: FxHashMap<u64, String>,
    pub variable_names: FxHashMap<(u64, RegisterIndex), String>,
    pub variable_types: FxHashMap<(u64, RegisterIndex), vlk_types::types::CType>,
    /// The types of the parameters that a project gives others, which C does not read the
    /// same values from.
    pub held: FxHashMap<(u64, RegisterIndex), vlk_types::types::CType>,
    /// What the variables of the function being printed are given by their writes.
    pub written: Vec<super::Given>,
    pub stack_types: FxHashMap<(u64, i64), vlk_types::types::CType>,
    pub stack_names: FxHashMap<(u64, i64), String>,
    /// Named parameter counts for functions declared variadic in debug information.
    pub variadic_functions: FxHashMap<u64, usize>,
    /// The object format of a target of known byte order.
    pub target_format: Option<vlk_base::target::Format>,
    pub long_double: Option<vlk_base::target::LongDouble>,
    /// The records the library of the target declares.
    pub library_records: vlk_prototypes::prototypes::LibraryRecords,
    /// Target-specific declarations of imported functions, keyed by printed name.
    pub library_prototypes: FxHashMap<String, vlk_prototypes::prototypes::Prototype>,
    pub functions: FxHashMap<u64, String>,
    /// C++ method signatures without their owning class.
    pub cpp_methods: FxHashMap<u64, String>,
    /// ABI-checked scalar prototypes for recovered virtual methods.
    /// Class names and table ownership supplied by runtime descriptors.
    pub cpp_classes: vlk_loader::loader::classes::Classes,
    /// Original runtime helper names that establish Go value shapes.
    pub go_value_shapes: FxHashMap<u64, String>,
    /// The C library whose rules format strings follow.
    pub dialect: vlk_prototypes::prototypes::Dialect,
    /// The addresses of the type descriptors of a Go image, which `data`
    /// names after their types.
    pub go_types: FxHashSet<u64>,
    /// Original names of known allocators, before conversion to C identifiers.
    pub allocator_names: FxHashMap<u64, String>,
    pub import_slots: FxHashMap<u64, String>,
    /// Byte addends retained from imported pointer relocations.
    pub import_addends: FxHashMap<u64, i64>,
    pub function_returns: FxHashMap<u64, vlk_types::types::CType>,
    pub import_returns: FxHashMap<u64, vlk_types::types::CType>,
    pub data: FxHashMap<u64, String>,
    /// The size of each named datum whose size the symbol table gives.
    pub data_sizes: std::collections::BTreeMap<u64, u64>,
    /// Where data other objects define has places that mean nothing outside this one.
    pub undefined: std::ops::Range<u64>,
    /// Exact constant-table names used only for already identified global accesses.
    pub constant_names: FxHashMap<u64, String>,
    /// Header declarations for data objects stored at their symbol addresses.
    pub library_variables: FxHashMap<u64, vlk_prototypes::prototypes::LibraryVariable>,
    pub objc_selectors: FxHashMap<u64, String>,
    /// Additional source names to keep generated identifiers distinct from.
    /// Only names supplied by the caller or retained by the loader are known.
    pub reserved_names: FxHashSet<String>,
    /// The names of the three tables as identifiers, found on first use. Whatever
    /// changes a table afterwards must call [`Symbols::renamed`].
    pub shared: SharedNames,
}

#[derive(Clone, Default)]
pub struct SharedNames {
    identifiers: std::sync::OnceLock<Shared>,
    globals: std::sync::OnceLock<std::sync::Arc<super::globals::Base>>,
    method_owners: std::sync::OnceLock<MethodOwners>,
}

/// The class whose main table has each function in each slot, `None` for several classes.
type MethodOwners = FxHashMap<(u64, u64), Option<usize>>;

#[derive(Clone, Default)]
struct Shared {
    functions: Identifiers,
    import_slots: Identifiers,
    data: Identifiers,
}

/// What finds the names of a table as they are printed: the hash of each as a C identifier,
/// and its address, in order. The names themselves are only in the table.
#[derive(Clone, Default)]
pub(super) struct Identifiers(Box<[(u64, u64)]>);

type Table = FxHashMap<u64, String>;

impl Identifiers {
    fn of(table: &Table) -> Self {
        let mut hashed: Box<[_]> = table
            .iter()
            .map(|(address, name)| (hash(&vlk_types::types::sanitize(name)), *address))
            .collect();
        hashed.sort_unstable();
        Self(hashed)
    }

    /// The addresses whose name in `table`, the one these are of, is printed as `name`, in
    /// order.
    pub(super) fn addresses(&self, table: &Table, name: &str) -> impl Iterator<Item = u64> {
        let wanted = hash(name);
        let first = self.0.partition_point(|(hash, _)| *hash < wanted);
        self.0[first..]
            .iter()
            .take_while(move |(hash, _)| *hash == wanted)
            .map(|(_, address)| *address)
            .filter(move |address| vlk_types::types::sanitize(&table[address]) == name)
    }
}

fn hash(name: &str) -> u64 {
    rustc_hash::FxBuildHasher.hash_one(name)
}

impl Symbols {
    /// `address` without the bit that marks a Thumb function.
    pub(super) fn code_address(&self, address: u64) -> u64 {
        let thumb = address & 1 != 0 && self.thumb_functions.contains(&(address - 1));
        address - u64::from(thumb)
    }

    /// The prototype of the library function `name`: as the image imports it, else as the
    /// headers of its system declare it.
    pub(super) fn library_prototype(
        &self,
        name: &str,
    ) -> Option<&vlk_prototypes::prototypes::Prototype> {
        self.library_prototypes
            .get(&vlk_types::types::sanitize(name))
            .or_else(|| {
                vlk_prototypes::prototypes::of(
                    name,
                    self.target_format == Some(vlk_base::target::Format::MachO),
                )
            })
    }

    fn identifiers(&self) -> &Shared {
        self.shared.identifiers.get_or_init(|| Shared {
            functions: Identifiers::of(&self.functions),
            import_slots: Identifiers::of(&self.import_slots),
            data: Identifiers::of(&self.data),
        })
    }

    /// The names functions and import slots are printed by.
    pub(super) fn code_names(&self) -> [Known<'_>; 2] {
        let identifiers = self.identifiers();
        [
            Known::Table(&identifiers.functions, &self.functions),
            Known::Table(&identifiers.import_slots, &self.import_slots),
        ]
    }

    /// The names data are printed by.
    pub(super) fn data_names(&self) -> Known<'_> {
        Known::Table(&self.identifiers().data, &self.data)
    }

    /// The one class whose main table has `address` in `slot`.
    pub(super) fn method_owner(&self, slot: u64, address: u64) -> Option<usize> {
        let owners = self.shared.method_owners.get_or_init(|| {
            let mut owners = MethodOwners::default();
            for (index, class) in self.cpp_classes.iter().enumerate() {
                let main = class.vtables.iter().filter(|table| table.offset == 0);
                for method in main.flat_map(|table| &table.methods) {
                    owners
                        .entry((method.slot, method.address))
                        .and_modify(|owner| *owner = owner.filter(|owner| *owner == index))
                        .or_insert(Some(index));
                }
            }
            owners
        });
        *owners.get(&(slot, address))?
    }

    pub(crate) fn globals(&self) -> std::sync::Arc<super::globals::Base> {
        self.shared
            .globals
            .get_or_init(|| std::sync::Arc::new(super::globals::Base::new(self)))
            .clone()
    }

    /// Forgets what was found of the names after a table changed.
    pub fn renamed(&mut self) {
        self.shared = SharedNames::default();
    }

    pub(super) fn import_name(&self, slot: &u64) -> Option<&String> {
        if self
            .import_addends
            .get(slot)
            .is_some_and(|addend| *addend != 0)
        {
            return None;
        }
        self.import_slots.get(slot)
    }

    /// The name the function at `address` is printed by: its symbol as a C
    /// identifier, or a name made from the address when it has none.
    pub(crate) fn function_name(&self, address: u64) -> String {
        self.functions.get(&address).map_or_else(
            || format!("sub_{address:x}"),
            |name| vlk_types::types::sanitize(name),
        )
    }

    /// The functions and import slots printed as `name`, in order.
    pub fn addresses(&self, name: &str) -> Vec<u64> {
        let identifiers = self.identifiers();
        let functions = identifiers.functions.addresses(&self.functions, name);
        let slots = identifiers.import_slots.addresses(&self.import_slots, name);
        let slots = slots.filter(|slot| self.import_name(slot).is_some());
        let mut addresses: Vec<u64> = functions.chain(slots).collect();
        addresses.sort_unstable();
        if !addresses.is_empty() {
            return addresses;
        }
        name.strip_prefix("sub_")
            .and_then(|digits| u64::from_str_radix(digits, 16).ok())
            .filter(|address| !self.functions.contains_key(address))
            .into_iter()
            .collect()
    }

    pub fn original_or_printed_function_name(&self, address: u64) -> Option<&String> {
        self.original_functions
            .get(&address)
            .or_else(|| self.functions.get(&address))
    }

    pub(super) fn use_macho_c_names(&mut self) {
        let occupied: FxHashSet<_> = self
            .functions
            .values()
            .chain(self.import_slots.values())
            .chain(self.data.values())
            .map(|name| vlk_types::types::sanitize(name))
            .collect();
        let mut renamed = Vec::new();
        for name in self
            .functions
            .values_mut()
            .chain(self.import_slots.values_mut())
            .chain(self.data.values_mut())
        {
            let Some(candidate) = name.strip_prefix('_') else {
                continue;
            };
            // Keep the link spelling when removing its prefix would be unsafe
            // or would take another symbol's C identifier.
            if candidate.is_empty()
                || candidate.starts_with(|c: char| c.is_ascii_digit())
                || vlk_types::types::sanitize(candidate) != candidate
                || vlk_types::types::reserved_identifier(candidate)
                || occupied.contains(candidate)
            {
                continue;
            }
            renamed.push((vlk_types::types::sanitize(name), candidate.to_owned()));
            *name = candidate.to_owned();
        }
        for (original, name) in renamed {
            if let Some(prototype) = self.library_prototypes.remove(&original) {
                self.library_prototypes.insert(name, prototype);
            }
        }
    }
}

/// Adds to `reserved` the identifiers made from `name`. What is no identifier itself is no
/// name a variable could take.
fn reserve_name(reserved: &mut FxHashSet<String>, name: &str) {
    // An identifier is its own short and sanitized form.
    if name
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    {
        if !reserved.contains(name) {
            reserved.insert(name.to_owned());
        }
        return;
    }
    reserve_shortened(reserved, name, &vlk_types::types::short_name(name));
}

/// Adds those of `name` with `short`, the short name already made from it.
fn reserve_shortened(reserved: &mut FxHashSet<String>, name: &str, short: &str) {
    reserved.extend([name, short].map(vlk_types::types::sanitize));
}

#[cfg(test)]
mod tests;
