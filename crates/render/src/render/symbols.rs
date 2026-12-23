mod program;

pub use program::callee_names;
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;

#[derive(Clone)]
pub struct FunctionSymbols<'symbols> {
    symbols: &'symbols Symbols,
    pub addresses: bool,
    /// Comments printed after the call an instruction makes.
    pub call_comments: std::collections::BTreeMap<u64, Vec<String>>,
    pub(super) function_parameters: Cow<'symbols, FxHashMap<u64, Vec<vlk_types::types::CType>>>,
    pub(super) function_orders: Cow<'symbols, FxHashMap<u64, Vec<vlk_analysis::analysis::Passed>>>,
    pub(super) function_returns: Cow<'symbols, FxHashMap<u64, vlk_types::types::CType>>,
    pub(super) import_parameters: Cow<'symbols, FxHashMap<u64, Vec<vlk_types::types::CType>>>,
    pub(super) unused_parameters:
        Cow<'symbols, FxHashMap<u64, vlk_prototypes::prototypes::Prototype>>,
}

impl<'symbols> FunctionSymbols<'symbols> {
    pub(crate) fn new(symbols: &'symbols Symbols) -> Self {
        Self {
            symbols,
            addresses: false,
            call_comments: Default::default(),
            function_parameters: Cow::Borrowed(&symbols.function_parameters),
            function_orders: Cow::Borrowed(&symbols.function_orders),
            function_returns: Cow::Borrowed(&symbols.function_returns),
            import_parameters: Cow::Borrowed(&symbols.import_parameters),
            unused_parameters: Cow::Borrowed(&symbols.unused_parameters),
        }
    }

    pub fn new_with_analysis(
        symbols: &'symbols Symbols,
        analysis: &vlk_analysis::analysis::Analysis,
    ) -> Self {
        let mut view = Self::new(symbols);
        if !analysis.import_parameters.is_empty() {
            view.import_parameters
                .to_mut()
                .extend(analysis.import_parameters.clone());
        }
        if !analysis.unused_parameters.is_empty() {
            view.unused_parameters
                .to_mut()
                .extend(analysis.unused_parameters.clone());
        }
        if !analysis.callee_parameters.is_empty() {
            view.function_parameters
                .to_mut()
                .extend(analysis.callee_parameters.clone());
        }
        if !analysis.callee_returns.is_empty() {
            view.function_returns
                .to_mut()
                .extend(analysis.callee_returns.clone());
        }
        if !analysis.callee_orders.is_empty() {
            view.function_orders
                .to_mut()
                .extend(analysis.callee_orders.clone());
        }
        view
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
    /// Value-preserving parameter types recovered for direct calls to imports.
    pub import_parameters: FxHashMap<u64, Vec<vlk_types::types::CType>>,
    /// Linkage stubs call imports rather than defining another C function.
    pub import_thunks: FxHashSet<u64>,
    /// Parameters unused by the body, including positions omitted by some callers.
    pub unused_parameters: FxHashMap<u64, vlk_prototypes::prototypes::Prototype>,
    /// Recovered parameters that require a prototype under default promotions.
    pub function_parameters: FxHashMap<u64, Vec<vlk_types::types::CType>>,
    /// Where a call passes those otherwise than one by one in the order the
    /// function declares them: what each parameter takes.
    pub function_orders: FxHashMap<u64, Vec<vlk_analysis::analysis::Passed>>,
    /// Go runtime parameter types used to infer pointer values stored on the stack.
    pub runtime_parameters: FxHashMap<u64, Vec<vlk_types::types::CType>>,
    pub user_definitions: FxHashSet<String>,
    pub unnamed_functions: FxHashSet<u64>,
    /// Functions in Thumb code, which a pointer reaches with the low bit set.
    pub thumb_functions: FxHashSet<u64>,
    pub original_functions: FxHashMap<u64, String>,
    pub variable_names: FxHashMap<(u64, u16), String>,
    pub variable_types: FxHashMap<(u64, u16), vlk_types::types::CType>,
    pub stack_types: FxHashMap<(u64, i64), vlk_types::types::CType>,
    pub stack_names: FxHashMap<(u64, i64), String>,
    /// Named parameter counts for functions declared variadic in debug information.
    pub variadic_functions: FxHashMap<u64, usize>,
    /// The object format of a target of known byte order.
    pub target_format: Option<vlk_base::target::Format>,
    /// The records the library of the target declares.
    pub library_records: vlk_prototypes::prototypes::LibraryRecords,
    /// Target-specific declarations of imported functions, keyed by printed name.
    pub library_prototypes: FxHashMap<String, vlk_prototypes::prototypes::Prototype>,
    pub functions: FxHashMap<u64, String>,
    /// C++ method signatures without their owning class.
    pub cpp_methods: FxHashMap<u64, String>,
    /// ABI-checked scalar prototypes for recovered virtual methods.
    pub cpp_signatures: FxHashMap<u64, vlk_types::types::DeclaredSignature>,
    /// Class names and table ownership supplied by runtime descriptors.
    pub cpp_classes: Vec<vlk_loader::loader::classes::Class>,
    /// Original runtime helper names that establish Go value shapes.
    pub go_value_shapes: FxHashMap<u64, String>,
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
    /// Exact constant-table names used only for already identified global accesses.
    pub constant_names: FxHashMap<u64, String>,
    /// Header declarations for data objects stored at their symbol addresses.
    pub library_variables: FxHashMap<u64, vlk_prototypes::prototypes::LibraryVariable>,
    pub objc_selectors: FxHashMap<u64, String>,
    /// Additional source names to keep generated identifiers distinct from.
    /// Only names supplied by the caller or retained by the loader are known.
    pub reserved_names: FxHashSet<String>,
    /// The names of the three tables as sets, built on first use. Whatever
    /// changes a table afterwards must call [`Symbols::renamed`].
    pub shared: SharedNames,
}

#[derive(Clone, Default)]
pub struct SharedNames {
    sanitized: std::sync::OnceLock<Shared>,
    written: std::sync::OnceLock<Shared>,
    globals: std::sync::OnceLock<std::sync::Arc<super::globals::Base>>,
}

#[derive(Clone, Default)]
pub(crate) struct Shared {
    pub(crate) functions: FxHashSet<String>,
    pub(crate) import_slots: FxHashSet<String>,
    pub(crate) data: FxHashSet<String>,
}

impl Symbols {
    pub(crate) fn shared(&self) -> &Shared {
        self.shared.sanitized.get_or_init(|| {
            let names = |table: &FxHashMap<u64, String>| {
                table
                    .values()
                    .map(|name| vlk_types::types::sanitize(name))
                    .collect()
            };
            Shared {
                functions: names(&self.functions),
                import_slots: names(&self.import_slots),
                data: names(&self.data),
            }
        })
    }

    pub(crate) fn written(&self) -> &Shared {
        self.shared.written.get_or_init(|| {
            let names = |table: &FxHashMap<u64, String>| table.values().cloned().collect();
            Shared {
                functions: names(&self.functions),
                import_slots: names(&self.import_slots),
                data: names(&self.data),
            }
        })
    }

    pub(crate) fn globals(&self) -> std::sync::Arc<super::globals::Base> {
        self.shared
            .globals
            .get_or_init(|| std::sync::Arc::new(super::globals::Base::new(self)))
            .clone()
    }

    /// Forgets the shared sets after a table changed.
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

    pub(crate) fn original_or_printed_function_name(&self, address: u64) -> Option<&String> {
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

    pub(crate) fn reserve_name(&mut self, name: &str) {
        // An identifier is its own short and sanitized form.
        if name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        {
            if !self.reserved_names.contains(name) {
                self.reserved_names.insert(name.to_owned());
            }
            return;
        }
        self.reserve_shortened(name, vlk_types::types::short_name(name));
    }

    /// Reserves `name` with `short`, the short name already made from it.
    pub(crate) fn reserve_shortened(&mut self, name: &str, short: String) {
        self.reserved_names.extend([
            name.to_owned(),
            vlk_types::types::sanitize(name),
            vlk_types::types::sanitize(&short),
            short,
        ]);
    }
}

#[cfg(test)]
mod tests;
