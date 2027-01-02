use super::{Symbols, reserve_name, reserve_shortened};
use rustc_hash::{FxHashMap, FxHashSet};
use vlk_loader::loader::{Function, Image};
use vlk_program::program::Program;
use vlk_types::types::sanitize;

/// A function goes by its name without the parameter list a demangled name ends in,
/// when no other function has that name too.
pub fn callee_names(program: &Program) -> Symbols {
    let image = program.image();
    let import_wrappers =
        image.isa == vlk_base::target::Isa::I386 && image.format == vlk_base::target::Format::Pe;
    let named = named_functions(image, import_wrappers);
    let imports = printed_imports(image, &named, import_wrappers);
    let functions = distinct_names(&named, &imports, import_wrappers);
    let go_type_names = super::super::go_values::type_names(image);
    let import_prototypes: Vec<_> = image
        .imports
        .iter()
        .filter_map(|(slot, name)| {
            vlk_prototypes::prototypes::for_image(name, image)
                .map(|prototype| (*slot, name, prototype))
        })
        .collect();
    let mut symbols = Symbols {
        import_thunks: image
            .functions
            .iter()
            .filter_map(|(address, function)| {
                (!import_wrappers && function.is_import_stub()).then_some(*address)
            })
            .collect(),
        unnamed_functions: image
            .functions
            .keys()
            .filter(|address| !functions.contains_key(address))
            .copied()
            .collect(),
        objc_selectors: image
            .objc_selectors
            .iter()
            .map(|(address, name)| (*address, name.clone()))
            .collect(),
        target_format: image.byte_order().is_some().then_some(image.format),
        long_double: image.long_double,
        dialect: vlk_prototypes::prototypes::Dialect::of(image),
        library_records: vlk_prototypes::prototypes::LibraryRecords::of(image),
        library_prototypes: import_prototypes
            .iter()
            .map(|(_, name, prototype)| (sanitize(name), (*prototype).clone()))
            .collect(),
        variadic_functions: vlk_loader::loader::dwarf::variadic::functions(image),
        runtime_parameters: image
            .functions
            .keys()
            .filter_map(|address| {
                vlk_analysis::analysis::runtime::declaration(program, *address)
                    .map(|prototype| (*address, prototype.params.clone()))
            })
            .collect(),
        functions,
        cpp_classes: image.classes().clone(),
        cpp_methods: method_names(image),
        go_types: go_type_names.iter().map(|(address, _)| *address).collect(),
        go_value_shapes: image
            .functions
            .iter()
            .filter_map(|(addr, function)| {
                let name = function.name.as_deref()?;
                super::super::go_values::shape(name).map(|_| (*addr, name.to_owned()))
            })
            .collect(),
        allocator_names: image
            .functions
            .iter()
            .filter_map(|(address, function)| {
                let name = function.name.as_ref()?;
                if super::super::provenance::allocation_is_reallocated(name).is_some() {
                    Some((*address, name.clone()))
                } else {
                    None
                }
            })
            .collect(),
        function_returns: function_returns(program),
        import_returns: import_prototypes
            .iter()
            .map(|(slot, _, prototype)| (*slot, prototype.ret.clone()))
            .collect(),
        import_slots: image
            .imports
            .iter()
            .map(|(address, name)| {
                let name = match vlk_prototypes::prototypes::variable(name, image) {
                    Some(variable) => format!("data_{}", variable.name),
                    None => name.clone(),
                };
                (*address, name)
            })
            .collect(),
        import_addends: image
            .import_addends
            .iter()
            .map(|(slot, addend)| (*slot, *addend))
            .collect(),
        library_variables: image
            .data_symbols
            .iter()
            .filter_map(|(address, name)| {
                vlk_prototypes::prototypes::variable(name, image)
                    .map(|variable| (*address, variable))
            })
            .collect(),
        data: image
            .data_symbols
            .iter()
            .map(|(address, name)| (*address, name.clone()))
            .chain(
                go_type_names
                    .into_iter()
                    .filter(|(address, _)| !image.data_symbols.contains_key(address)),
            )
            .collect(),
        data_sizes: image.data_sizes.clone(),
        undefined: image.undefined.clone(),
        ..Symbols::default()
    };
    super::super::classes::name_tables(image, &mut symbols);
    symbols.constant_names = vlk_loader::tables::names(image).into_iter().collect();
    if image.isa == vlk_base::target::Isa::Arm32 {
        symbols.thumb_functions = image
            .functions
            .keys()
            .copied()
            .filter(|&address| image.arm_mode(address) == vlk_loader::loader::ArmMode::Thumb)
            .collect();
    }
    if import_wrappers {
        // The printed names of the stubs are not those the runtime declares.
        for (address, name) in &symbols.functions {
            if let Some(prototype) = vlk_analysis::analysis::runtime::imported(image, *address) {
                let prototype = prototype.clone();
                symbols.library_prototypes.insert(name.clone(), prototype);
            }
        }
    }
    reserve_names(image, &named, &mut symbols);
    symbols
}

/// A named function: its address, the function, the C identifier made
/// from its name, and the name without its parameter list.
type Named<'image> = (u64, &'image Function, String, String);

fn named_functions(image: &Image, import_wrappers: bool) -> Vec<Named<'_>> {
    let macho = image.format == vlk_base::target::Format::MachO;
    let base_name = |function: &Function, name: &str, short: &str| {
        let base = sanitize(short);
        if import_wrappers && function.is_import_stub() {
            format!("{base}_plt")
        } else if !function.is_import_stub()
            && vlk_prototypes::prototypes::runtime_symbol(name, macho).is_none()
            && vlk_prototypes::prototypes::for_image(name, image).is_some()
        {
            // A defined body may implement a stub with a different signature.
            // Keep its recovered types without redeclaring a header's identifier.
            format!("{base}_{:x}", function.addr)
        } else {
            base
        }
    };
    let with_names: Vec<(u64, &Function, &str)> = image
        .functions
        .iter()
        .filter_map(|(&address, function)| {
            function
                .name
                .as_deref()
                .map(|name| (address, function, name))
        })
        .collect();
    vlk_base::parallel::map(&with_names, |&(address, function, name)| {
        let short = vlk_types::types::short_name(name);
        let base = base_name(function, name, &short);
        (address, function, base, short)
    })
}

/// The identifiers the imports are printed by, called through a slot or a stub. A function
/// of the image that its own stubs reach is none, though another module may replace it.
fn printed_imports(image: &Image, named: &[Named<'_>], import_wrappers: bool) -> FxHashSet<String> {
    let own: FxHashSet<&str> = image
        .local_stubs
        .values()
        .filter_map(|target| image.functions.get(target)?.name.as_deref())
        .collect();
    let imported: FxHashSet<&str> = image
        .imports
        .values()
        .map(String::as_str)
        .filter(|name| !own.contains(name))
        .filter(|name| vlk_prototypes::prototypes::variable(name, image).is_none())
        .collect();
    let stubs = named.iter().filter(|(_, function, ..)| {
        !import_wrappers
            && function.is_import_stub()
            && function
                .name
                .as_deref()
                .is_some_and(|name| imported.contains(name))
    });
    imported
        .iter()
        .map(|name| sanitize(name))
        .chain(stubs.map(|(_, _, base, _)| base.clone()))
        .collect()
}

/// The name each function goes by: its identifier, with its address
/// appended where another function has the same identifier. A function of the image that
/// is named like one it imports is another function: a static one. A symbol may also be
/// named as one without a name at another address is printed.
fn distinct_names(
    named: &[Named<'_>],
    imports: &FxHashSet<String>,
    import_wrappers: bool,
) -> FxHashMap<u64, String> {
    let mut bases: FxHashMap<&str, usize> = FxHashMap::default();
    for (_, function, base, _) in named {
        if !import_wrappers && function.is_import_stub() {
            continue;
        }
        *bases.entry(base.as_str()).or_default() += 1;
    }
    let mut used = FxHashSet::default();
    named
        .iter()
        .map(|(address, function, base, _)| {
            if !import_wrappers && function.is_import_stub() {
                return (*address, base.clone());
            }
            let mut name = base.clone();
            let unnamed = base
                .strip_prefix("sub_")
                .and_then(|digits| u64::from_str_radix(digits, 16).ok())
                .is_some_and(|other| other != *address && *base == format!("sub_{other:x}"));
            if bases.get(base.as_str()) != Some(&1) || imports.contains(base) || unnamed {
                let candidate = format!("{base}_{address:x}");
                name = candidate.clone();
                let mut suffix = 2usize;
                while bases.contains_key(name.as_str())
                    || imports.contains(&name)
                    || used.contains(&name)
                {
                    name = format!("{candidate}_{suffix}");
                    suffix += 1;
                }
            }
            used.insert(name.clone());
            (*address, name)
        })
        .collect()
}

fn method_names(image: &Image) -> FxHashMap<u64, String> {
    image
        .functions
        .iter()
        .filter_map(|(addr, function)| {
            let source = function.name.as_deref()?;
            if let Some(decorated) = source.strip_prefix('?')
                && let Some((method, _)) = decorated.split_once('@')
                && !method.is_empty()
                && sanitize(method) == method
                && !vlk_types::types::reserved_identifier(method)
            {
                return Some((*addr, format!("{method}()")));
            }
            let (head, tail) = source.split_once('(')?;
            let (_, method) = head.rsplit_once("::")?;
            Some((*addr, format!("{method}({tail}")))
        })
        .collect()
}

fn function_returns(program: &Program) -> FxHashMap<u64, vlk_types::types::CType> {
    let image = program.image();
    image
        .functions
        .iter()
        .filter_map(|(address, function)| {
            let name = function.name.as_deref()?;
            let prototype = if function.is_import_stub() {
                vlk_prototypes::prototypes::for_image(name, image)
            } else {
                vlk_analysis::analysis::runtime::declaration(program, *address)
            };
            let prototype = prototype?;
            Some((*address, prototype.ret.clone()))
        })
        .collect()
}

/// Reserves every name the program already uses, so that no generated
/// name collides with one.
fn reserve_names(image: &Image, named: &[Named<'_>], symbols: &mut Symbols) {
    let mut reserved: FxHashSet<String> = symbols
        .library_variables
        .values()
        .map(|variable| variable.name.clone())
        .collect();
    for (_, function, _, short) in named {
        if let Some(name) = &function.name {
            reserve_shortened(&mut reserved, name, short);
        }
    }
    for name in image
        .functions
        .values()
        .flat_map(|function| &function.aliases)
        .chain(image.imports.values())
        .chain(image.data_symbols.values())
    {
        reserve_name(&mut reserved, name);
    }
    if image.format == vlk_base::target::Format::MachO {
        symbols.use_macho_c_names();
    }
    for name in symbols
        .functions
        .values()
        .chain(symbols.import_slots.values())
        .chain(symbols.data.values())
        .chain(symbols.constant_names.values())
    {
        reserve_name(&mut reserved, name);
    }
    symbols.reserved_names = reserved;
}
