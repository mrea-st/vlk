mod signatures;

use std::borrow::Cow;
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::error::Result;
use crate::ir::FunctionIr;
use crate::loader::{Function, Image};
use crate::render::listing::Listing;
use crate::render::{Given, Symbols, Variable, Write};
use crate::types::{CType, Convention, DebugLocal};

use super::types::{Layout, Types};
use super::{Annotation, Project, Storage, Target, error};

impl Project {
    pub(crate) fn classify(&self, image: &mut Image) -> Result<()> {
        for entry in &self.annotations {
            if let Target::Classification { address } = entry.target {
                if image.read_vaddr(address, 1).is_none() {
                    return Err(error(
                        "invalid_address",
                        format!("classification at unmapped address 0x{address:x}"),
                    ));
                }
                if entry.text.as_deref() == Some("data") {
                    image.functions.remove(&address);
                } else {
                    image.functions.entry(address).or_insert(Function {
                        addr: address,
                        size: None,
                        size_estimated: true,
                        name: None,
                        aliases: Vec::new(),
                        library: None,
                        sources: Vec::new(),
                    });
                }
            }
        }
        Ok(())
    }

    /// The annotations that decide what is a function and what is data, by address.
    pub(crate) fn classifications(&self) -> Vec<&Annotation> {
        let mut found: Vec<_> = self
            .annotations
            .iter()
            .filter_map(|entry| match entry.target {
                Target::Classification { address } => Some((address, entry)),
                _ => None,
            })
            .collect();
        found.sort_by_key(|(address, _)| *address);
        found.into_iter().map(|(_, entry)| entry).collect()
    }

    /// The names the annotations give functions and data, by address.
    pub(crate) fn names(&self) -> BTreeMap<u64, &str> {
        self.annotations
            .iter()
            .filter_map(|entry| match entry.target {
                Target::Function { address } | Target::Global { address } => {
                    Some((address, entry.name.as_deref()?))
                }
                _ => None,
            })
            .collect()
    }

    /// Reads the declarations for a target of `layout` and names the functions and
    /// data of `symbols`: what the annotations change for every function alike.
    pub(crate) fn prepare(&self, layout: Layout, symbols: &Symbols) -> Result<Prepared> {
        let types = Types::new(self, layout)?;
        let mut symbols = symbols.clone();
        let mut globals = Vec::new();
        let mut names = SymbolNames::of(&symbols);
        for name in &types.ordinary_names {
            if names.0.contains_key(name) {
                return Err(error(
                    "name_collision",
                    format!("declaration name is already used by a symbol: {name}"),
                ));
            }
        }
        for definition in &types.definitions {
            symbols.user_definitions.insert(definition.name.clone());
        }
        for entry in self.annotations.iter().filter(|entry| entry.name.is_some()) {
            match entry.target {
                Target::Function { address } => names.release(Named::Function(address), &symbols),
                Target::Global { address } => names.release(Named::Data(address), &symbols),
                _ => {}
            }
        }
        for entry in &self.annotations {
            match entry.target {
                Target::Function { address } => {
                    if let Some(name) = &entry.name {
                        let name = names.give(name, Named::Function(address), &types, &symbols);
                        rename_function(name, address, &mut symbols);
                    }
                }
                Target::Global { address } => {
                    if let Some(name) = &entry.name {
                        let name = names.give(name, Named::Data(address), &types, &symbols);
                        symbols.constant_names.remove(&address);
                        symbols.data.insert(address, name);
                    }
                    if let Some(ty) = &entry.c_type {
                        let ty = types.parse(ty)?;
                        let (size, _) = types.layout(&ty)?;
                        globals.push((address, ty, size));
                    }
                }
                _ => {}
            }
        }
        symbols.renamed();
        Ok(Prepared {
            types,
            symbols,
            globals,
        })
    }

    /// Applies the annotations to `ir`. `symbols` start as those of `prepared` and
    /// take the names of the function's own parameters and locals. Gives those for
    /// variables that the function does not have.
    pub(crate) fn apply(
        &self,
        prepared: &Prepared,
        ir: &mut FunctionIr,
        symbols: &mut Cow<'_, Symbols>,
    ) -> Result<Vec<&Annotation>> {
        let types = &prepared.types;
        for definition in &types.definitions {
            if let Some(tag) = definition.name.strip_prefix("struct ")
                && ir
                    .types
                    .structures
                    .iter()
                    .any(|structure| structure.name == tag)
            {
                return Err(error(
                    "name_collision",
                    format!(
                        "function at 0x{:x}: {} is an inferred layout; choose a distinct declaration name and bind it to the parameter or local",
                        ir.addr, definition.name
                    ),
                ));
            }
            ir.types
                .definitions
                .retain(|old| old.name != definition.name);
            ir.types.members.retain(|old| {
                Some(old.structure.as_str()) != definition.name.strip_prefix("struct ")
            });
            ir.types.definitions.push(definition.clone());
        }
        ir.types.members.extend(types.members.clone());
        for (address, ty, size) in &prepared.globals {
            ir.types.debug_globals.retain(|(old, _, _)| old != address);
            ir.types.debug_globals.push((*address, ty.clone(), *size));
        }
        if self
            .get(&Target::Function { address: ir.addr })
            .is_some_and(|entry| entry.name.is_some())
        {
            ir.name = prepared.symbols.functions.get(&ir.addr).cloned();
        }
        let signatures = self
            .annotations
            .iter()
            .filter(|entry| matches!(entry.target, Target::Signature { .. }));
        let others = self
            .annotations
            .iter()
            .filter(|entry| !matches!(entry.target, Target::Signature { .. }));
        let ty = |entry: &Annotation| -> Result<Option<CType>> {
            entry
                .c_type
                .as_deref()
                .map(|ty| types.parse(ty))
                .transpose()
        };
        let mut missing = Vec::new();
        for entry in signatures.chain(others) {
            let is_there = match &entry.target {
                Target::Parameter { function, storage } if *function == ir.addr => {
                    annotate_parameter(entry, ty(entry)?, storage, ir, symbols)?
                }
                Target::Local { function, storage } if *function == ir.addr => match storage {
                    Storage::Stack { offset } => {
                        annotate_stack_local(entry, ty(entry)?, *offset, types, ir, symbols)?
                    }
                    _ => annotate_register_local(entry, ty(entry)?, storage, ir, symbols)?,
                },
                Target::Signature { function } => {
                    signatures::apply(
                        types,
                        entry.text.as_deref().unwrap_or_default(),
                        function,
                        ir,
                        symbols,
                    )?;
                    true
                }
                _ => true,
            };
            if !is_there {
                missing.push(entry);
            }
        }
        if self.annotations.iter().any(|entry| {
            matches!(entry.target, Target::Parameter { function, .. } | Target::Signature { function } if function == ir.addr)
        }) {
            name_parameters_apart(ir, symbols);
        }
        Ok(missing)
    }

    pub(crate) fn validate_names(&self, unit: &crate::render::Unit) -> Result<()> {
        for entry in &self.annotations {
            if let Target::Declaration { name } = &entry.target
                && let Some(tag) = name
                    .strip_prefix("struct ")
                    .or_else(|| name.strip_prefix("enum "))
                && unit.defines(tag)
            {
                return Err(error(
                    "name_collision",
                    format!("declaration tag is already used by generated support code: {tag}"),
                ));
            }
        }
        if let Some((name, other)) = &unit.conflict {
            return Err(error(
                "name_collision",
                format!("{name} and {other} name one variable"),
            ));
        }
        Ok(())
    }

    /// The comment for each annotated write of `ir`, should it stand for no printed variable.
    pub(crate) fn write_comments(&self, ir: &FunctionIr) -> Vec<(Write, String)> {
        let locals = self
            .annotations
            .iter()
            .filter_map(|entry| match &entry.target {
                Target::Local { function, storage } if *function == ir.addr => {
                    Some((entry, storage))
                }
                _ => None,
            });
        let comments = locals.filter_map(|(entry, storage)| {
            Some((write_at(ir, storage)?, missing_comment(entry, ir)))
        });
        comments.collect()
    }

    pub(crate) fn comments(&self, ir: &FunctionIr) -> String {
        let mut text = String::new();
        for entry in &self.annotations {
            if let Target::Comment { address } = entry.target
                && (address == ir.addr
                    || address
                        .checked_sub(ir.addr)
                        .is_some_and(|offset| offset < ir.size))
            {
                let comment = entry
                    .text
                    .as_deref()
                    .unwrap_or_default()
                    .replace("*/", "* /")
                    .replace('?', "? ")
                    .replace(
                        |c: char| c == '\\' || c.is_control() && c != '\n' && c != '\t',
                        " ",
                    );
                text.push_str(&format!("/* 0x{address:x}: {comment} */\n"));
            }
        }
        text
    }
}

/// The comment that `entry` is for a variable the function `ir` does not have.
pub(crate) fn missing_comment(entry: &Annotation, ir: &FunctionIr) -> String {
    let (kind, storage) = match &entry.target {
        Target::Parameter { storage, .. } => ("parameter", storage),
        Target::Local { storage, .. } => ("local", storage),
        _ => unreachable!("only variables can be missing"),
    };
    let given = entry.name.as_ref().or(entry.c_type.as_ref());
    let unnamed = format!("sub_{:x}", ir.addr);
    let text = format!(
        "`{}` is not applied: {} at 0x{:x} has no {kind} at {}",
        given.map_or("", String::as_str),
        ir.name.as_ref().unwrap_or(&unnamed),
        ir.addr,
        serde_json::json!(storage),
    );
    format!("/* {} */\n", vlk_base::text::in_comment(&text))
}

/// A project read for one binary.
pub(crate) struct Prepared {
    types: Types,
    /// The symbols of the binary with the names the project gives them.
    pub(crate) symbols: Symbols,
    /// The type and the size of the data the project types, by address.
    globals: Vec<(u64, CType, u64)>,
}

impl Prepared {
    pub(crate) fn declarations(&self) -> Option<String> {
        let declarations = &self.types.declarations;
        (!declarations.is_empty()).then(|| declarations.join("\n"))
    }
}

/// Whether each integer or pointer argument of the convention is one place.
fn scalar_convention(convention: Convention) -> bool {
    matches!(
        convention,
        Convention::SysV
            | Convention::Win64
            | Convention::Aapcs64
            | Convention::AppleArm64
            | Convention::WindowsArm64
            | Convention::Lp64
            | Convention::N64
    )
}

fn resolve_local_storage(ir: &FunctionIr, storage: &Storage) -> Result<Option<RegisterIndex>> {
    let register = match storage {
        Storage::Register { register } | Storage::Definition { register, .. } => *register,
        Storage::Stack { .. } => unreachable!(),
    };
    let used: FxHashSet<_> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| {
            let (writes, reads) = crate::ir::visit::statement_registers(stmt);
            writes.into_iter().chain(reads)
        })
        .collect();
    let mut candidates = used
        .into_iter()
        .filter(|index| {
            ir.code
                .variable_registers
                .get(index)
                .copied()
                .unwrap_or(*index)
                == register
                && !ir.declaration.params.iter().any(|p| p.index == *index)
        })
        .filter(|index| match storage {
            Storage::Definition {
                block, statement, ..
            } => ir
                .code
                .blocks
                .iter()
                .flat_map(|block| {
                    block
                        .stmts
                        .iter()
                        .enumerate()
                        .map(move |(position, stmt)| (block.start, position, stmt))
                })
                .find(|(_, _, stmt)| crate::ir::visit::statement_writes_register(stmt, *index))
                .is_some_and(|(start, position, _)| start == *block && position == *statement),
            _ => true,
        });
    match (candidates.next(), candidates.next()) {
        (index, None) => Ok(index),
        _ => Err(error(
            "ambiguous_storage",
            format!("multiple locals at {storage:?}; select a definition origin"),
        )),
    }
}

/// The writes of the locals of `ir` in registers, and where each is. A call also writes the
/// registers it leaves undefined, of which only the first write has a place.
fn writes(ir: &FunctionIr) -> Vec<(Write, Storage)> {
    let mut found = Vec::new();
    let mut seen = FxHashSet::default();
    let params = &ir.declaration.params;
    for block in &ir.code.blocks {
        for (statement, stmt) in block.stmts.iter().enumerate() {
            let named: FxHashSet<_> = crate::ir::visit::statement_destinations(stmt)
                .map(|dest| dest.index)
                .collect();
            let mut here = Vec::new();
            for index in crate::ir::visit::statement_writes(stmt) {
                let register = ir
                    .code
                    .variable_registers
                    .get(&index)
                    .copied()
                    .unwrap_or(index);
                if register == crate::arch::stack_pointer(ir.isa) {
                    continue;
                }
                let block = block.start;
                let storage = Storage::Definition {
                    register,
                    block,
                    statement,
                };
                let write = Write {
                    variable: index,
                    at: stmt.at,
                    // A parameter's variable is the parameter.
                    is_first: !params.iter().any(|param| param.index == index)
                        && seen.insert(index),
                };
                if write.is_first || named.contains(&index) {
                    here.push((write, storage));
                }
            }
            // Of a register and the variable that came from it, the variable is meant, but the
            // first write of either before a later one.
            let rank = |write: &Write| (write.is_first, write.variable);
            let kept = here.iter().filter(|(write, storage)| {
                let mut same = here.iter().filter(|(_, other)| other == storage);
                write.is_first || same.all(|(other, _)| rank(other) <= rank(write))
            });
            found.extend(kept.cloned());
        }
    }
    found
}

/// The write of a local of `ir` that is at `storage`.
fn write_at(ir: &FunctionIr, storage: &Storage) -> Option<Write> {
    if !matches!(storage, Storage::Definition { .. }) {
        return None;
    }
    let mut writes = writes(ir).into_iter();
    writes.find_map(|(write, at)| (at == *storage).then_some(write))
}

/// The storage of a local the function only reads, where it is the only one in its register.
fn never_written(ir: &FunctionIr, index: RegisterIndex) -> Option<Storage> {
    let registers = &ir.code.variable_registers;
    let register = registers.get(&index).copied().unwrap_or(index);
    let storage = Storage::Register { register };
    let is_only = matches!(resolve_local_storage(ir, &storage), Ok(Some(found)) if found == index);
    is_only.then_some(storage)
}

/// What annotates each of the `variables` that `ir` is printed with, by its name. Registers
/// that share a name are those of one parameter, or no annotation names all of them.
pub(crate) fn targets(ir: &FunctionIr, listing: &Listing) -> BTreeMap<String, Target> {
    let function = ir.addr;
    let variables = &listing.names;
    let printed: FxHashSet<_> = variables.iter().map(|(_, variable)| *variable).collect();
    let is_printed = |index| printed.contains(&Variable::Register(index));
    let mut definitions = FxHashMap::default();
    for (write, storage) in writes(ir) {
        if let Some(variable) = listing.written.variable(write, is_printed) {
            definitions.entry(variable).or_insert(storage);
        }
    }
    let mut found: BTreeMap<String, Vec<Target>> = BTreeMap::new();
    for (name, variable) in variables {
        let target = match *variable {
            Variable::Register(register) => {
                let mut params = ir.declaration.params.iter();
                if params.any(|param| param.index == register) {
                    let storage = Storage::Register { register };
                    Some(Target::Parameter { function, storage })
                } else {
                    let storage = definitions.get(&register).cloned();
                    let storage = storage.or_else(|| never_written(ir, register));
                    storage.map(|storage| Target::Local { function, storage })
                }
            }
            Variable::Argument(offset) => {
                let storage = Storage::Stack { offset };
                Some(Target::Parameter { function, storage })
            }
            Variable::Local(offset) => {
                let storage = Storage::Stack { offset };
                Some(Target::Local { function, storage })
            }
        };
        let targets = found.entry(name.clone()).or_default();
        targets.extend(target.filter(|target| !targets.contains(target)));
    }
    let one = |(name, mut targets): (String, Vec<Target>)| {
        let of_parameter = |target: &Target| matches!(target, Target::Parameter { .. });
        let at = match targets.iter().position(of_parameter) {
            Some(at) => at,
            None => (targets.len() == 1).then_some(0)?,
        };
        Some((name, targets.swap_remove(at)))
    };
    found.into_iter().filter_map(one).collect()
}

#[must_use]
pub fn origins(ir: &FunctionIr) -> Vec<serde_json::Value> {
    use serde_json::json;
    let mut result = Vec::new();
    for param in &ir.declaration.params {
        result.push(json!({"target": Target::Parameter { function: ir.addr, storage: Storage::Register { register: param.index } }, "name": param.name, "c_type": param.ty.to_string()}));
    }
    for param in &ir.declaration.stack_params {
        result.push(json!({"target": Target::Parameter { function: ir.addr, storage: Storage::Stack { offset: param.offset } }, "name": param.name, "c_type": param.ty.to_string()}));
    }
    for (_, storage) in writes(ir).into_iter().filter(|(write, _)| write.is_first) {
        result.push(json!({"target": Target::Local { function: ir.addr, storage }}));
    }
    for (offset, name, ty, _) in crate::render::project_locals(ir) {
        result.push(json!({"target": Target::Local { function: ir.addr, storage: Storage::Stack { offset } }, "name": name, "c_type": ty.to_string()}));
    }
    result
}

pub(crate) fn scalar_parameters(ir: &FunctionIr) -> Result<Vec<(String, CType)>> {
    if ir.declaration.variadic || !scalar_convention(ir.declaration.convention) {
        return Err(error(
            "unsupported_signature",
            "override requires a nonvariadic scalar ABI",
        ));
    }
    let count = ir
        .declaration
        .params
        .len()
        .saturating_add(ir.declaration.stack_params.len());
    let mut registers = ir.declaration.params.iter();
    let mut parameters = Vec::new();
    for position in 0..count {
        let mut stack = ir
            .declaration
            .stack_params
            .iter()
            .filter(|param| param.position == position);
        let (name, ty) = match (stack.next(), stack.next()) {
            (Some(param), None) => (&param.name, &param.ty),
            (None, None) => match registers.next() {
                Some(param) => (&param.name, &param.ty),
                None => {
                    return Err(error(
                        "unsupported_signature",
                        "incomplete parameter storage mapping",
                    ));
                }
            },
            _ => {
                return Err(error(
                    "unsupported_signature",
                    "ambiguous stack parameter positions",
                ));
            }
        };
        if !ty.is_pointer() && ty.integer().is_none() {
            return Err(error(
                "unsupported_signature",
                "only integer and pointer parameters are supported",
            ));
        }
        parameters.push((name.clone(), ty.clone()));
    }
    if registers.next().is_some()
        || ir
            .declaration
            .stack_params
            .iter()
            .any(|param| param.position >= count)
    {
        return Err(error(
            "unsupported_signature",
            "incomplete parameter storage mapping",
        ));
    }
    Ok(parameters)
}

/// What a symbol names.
#[derive(Clone, Copy, PartialEq)]
enum Named {
    Function(u64),
    Data(u64),
    Import(u64),
}

/// The names of symbols as identifiers of C, and what has each.
struct SymbolNames(FxHashMap<String, Vec<Named>>);

impl SymbolNames {
    fn of(symbols: &Symbols) -> Self {
        let functions = symbols.functions.iter();
        let functions = functions.map(|(at, name)| (Named::Function(*at), name));
        let data = symbols.data.iter();
        let data = data.map(|(at, name)| (Named::Data(*at), name));
        let imports = symbols.import_slots.iter();
        let imports = imports.map(|(at, name)| (Named::Import(*at), name));
        let mut names = FxHashMap::<String, Vec<Named>>::default();
        for (named, name) in functions.chain(data).chain(imports) {
            let holders = names.entry(crate::types::sanitize(name)).or_default();
            holders.push(named);
        }
        Self(names)
    }

    fn symbol(named: Named, symbols: &Symbols) -> Option<&String> {
        match named {
            Named::Function(at) => symbols.functions.get(&at),
            Named::Data(at) => symbols.data.get(&at),
            Named::Import(at) => symbols.import_slots.get(&at),
        }
    }

    /// Takes the name of the file from what an annotation names.
    fn release(&mut self, named: Named, symbols: &Symbols) {
        if let Some(name) = Self::symbol(named, symbols)
            && let Some(holders) = self.0.get_mut(&crate::types::sanitize(name))
        {
            holders.retain(|holder| *holder != named);
        }
    }

    /// `name` for what an annotation names, with a suffix where a symbol, a declaration or
    /// a known library function has it: the library's rules hold for its own function alone.
    fn give(&mut self, name: &str, named: Named, types: &Types, symbols: &Symbols) -> String {
        let kept = Self::symbol(named, symbols).is_some_and(|symbol| symbol == name);
        let taken = |name: &str| {
            types.ordinary_names.contains(name)
                || self.0.get(name).is_some_and(|holders| !holders.is_empty())
                || crate::prototypes::of(name, false).is_some()
                || crate::prototypes::runtime(name).is_some()
        };
        let given = if kept && !types.ordinary_names.contains(name) {
            name.to_owned()
        } else {
            vacant(name, taken)
        };
        self.0.entry(given.clone()).or_default().push(named);
        given
    }
}

/// `name`, or `name` with the first numeric suffix that is not `taken`.
fn vacant(name: &str, taken: impl Fn(&str) -> bool) -> String {
    let suffixed = (2u64..).map(|suffix| format!("{name}_{suffix}"));
    std::iter::once(name.to_owned())
        .chain(suffixed)
        .find(|name| !taken(name))
        .expect("a suffix is free")
}

fn rename_function(name: String, address: u64, symbols: &mut Symbols) {
    if !symbols.functions.contains_key(&address) {
        symbols.unnamed_functions.insert(address);
    }
    let original = symbols
        .functions
        .insert(address, name)
        .unwrap_or_else(|| format!("sub_{address:x}"));
    symbols.original_functions.insert(address, original);
}

/// Gives a suffix to each parameter of `ir` whose name another parameter or a symbol has.
fn name_parameters_apart(ir: &mut FunctionIr, symbols: &mut Cow<'_, Symbols>) {
    let mut names = FxHashSet::default();
    let symbol = |name: &str, symbols: &Symbols| {
        let functions = symbols.functions.values();
        functions
            .chain(symbols.data.values())
            .chain(symbols.import_slots.values())
            .any(|symbol| symbol == name)
    };
    let registers = ir
        .declaration
        .params
        .iter_mut()
        .map(|param| (&mut param.name, Some(param.index)));
    let stack = ir
        .declaration
        .stack_params
        .iter_mut()
        .map(|param| (&mut param.name, None));
    for (name, register) in registers.chain(stack) {
        let given = vacant(name, |name| names.contains(name) || symbol(name, symbols));
        names.insert(given.clone());
        if given == *name {
            continue;
        }
        if let Some(register) = register {
            symbols
                .to_mut()
                .variable_names
                .insert((ir.addr, register), given.clone());
        }
        *name = given;
    }
}

/// Whether the declared signature passes a structure, or nothing tells how it passes what it does.
fn passes_aggregate(ir: &FunctionIr) -> bool {
    let signature = ir.declaration.signature.as_ref();
    signature.is_some_and(|signature| match &signature.abi {
        Ok(abi) => abi
            .arguments
            .iter()
            .chain(&abi.result)
            .any(|value| value.aggregate),
        Err(_) => true,
    })
}

/// Gives the parameter of `ir` at `storage` the name and the type of the
/// annotation; false where there is none. The type must be an integer or a pointer, and where there
/// is one, the declared signature must pass no aggregate.
fn annotate_parameter(
    entry: &Annotation,
    ty: Option<CType>,
    storage: &Storage,
    ir: &mut FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<bool> {
    if ty.is_some() && passes_aggregate(ir) {
        return Err(error(
            "unsupported_signature",
            "parameter storage has an aggregate or unresolved source ABI",
        ));
    }
    let function = ir.addr;
    let param = match storage {
        Storage::Register { register } => ir
            .declaration
            .params
            .iter_mut()
            .find(|p| p.index == *register)
            .map(|p| (&mut p.name, &mut p.ty)),
        Storage::Stack { offset } => ir
            .declaration
            .stack_params
            .iter_mut()
            .find(|p| p.offset == *offset)
            .map(|p| (&mut p.name, &mut p.ty)),
        Storage::Definition { .. } => None,
    };
    let Some((name, param_type)) = param else {
        return Ok(false);
    };
    if let Some(given) = &entry.name {
        *name = given.clone();
        if let Storage::Register { register } = storage {
            symbols
                .to_mut()
                .variable_names
                .insert((function, *register), given.clone());
        }
    }
    if let Some(ty) = ty {
        if !ty.is_pointer() && ty.integer().is_none() {
            return Err(error(
                "unsupported_type",
                "register and stack parameters require integer or pointer types",
            ));
        }
        *param_type = ty;
    }
    Ok(true)
}

/// Gives the local of `ir` at stack `offset` the name and the type of the
/// annotation; false where there is none. The type must fill one existing local exactly.
fn annotate_stack_local(
    entry: &Annotation,
    ty: Option<CType>,
    offset: i64,
    types: &Types,
    ir: &mut FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<bool> {
    let locals = crate::render::project_locals(ir);
    if !locals.iter().any(|(slot, _, _, _)| *slot == offset) {
        return Ok(false);
    }
    if let Some(name) = &entry.name {
        symbols
            .to_mut()
            .stack_names
            .insert((ir.addr, offset), name.clone());
    }
    let Some(ty) = ty else {
        return Ok(true);
    };
    let (size, _) = types.layout(&ty)?;
    if !locals
        .iter()
        .any(|(slot, _, _, available)| *slot == offset && *available == size)
    {
        return Err(error(
            "unsupported_stack_type",
            "stack type must fit one existing storage object exactly",
        ));
    }
    if ty.is_pointer() || ty.integer().is_some() {
        symbols
            .to_mut()
            .stack_types
            .insert((ir.addr, offset), ty.clone());
    }
    let name = entry
        .name
        .clone()
        .or_else(|| {
            ir.frame
                .debug_locals
                .iter()
                .find(|local| local.slot == offset)
                .map(|local| local.name.clone())
        })
        .unwrap_or_else(|| format!("stack_{:x}", offset.unsigned_abs()));
    ir.frame.debug_locals.retain(|local| local.slot != offset);
    ir.frame.debug_locals.push(DebugLocal {
        name,
        ty,
        slot: offset,
        size,
    });
    Ok(true)
}

/// Gives the local of `ir` that `storage` holds in a register the name and
/// the type of the annotation; false where there is none. The type must be an integer or a
/// pointer.
fn annotate_register_local(
    entry: &Annotation,
    ty: Option<CType>,
    storage: &Storage,
    ir: &FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<bool> {
    let index = resolve_local_storage(ir, storage)?;
    let write = write_at(ir, storage);
    if index.is_none() && write.is_none() {
        return Ok(false);
    }
    if ty
        .as_ref()
        .is_some_and(|ty| !ty.is_pointer() && ty.integer().is_none())
    {
        return Err(error(
            "unsupported_type",
            "register locals require integer or pointer types",
        ));
    }
    let symbols = symbols.to_mut();
    let name = entry.name.clone();
    if let Some(write) = write {
        symbols.written.push(Given { write, name, ty });
    } else if let Some(index) = index {
        let variable = (ir.addr, index);
        symbols
            .variable_names
            .extend(name.map(|name| (variable, name)));
        symbols.variable_types.extend(ty.map(|ty| (variable, ty)));
    }
    Ok(true)
}
