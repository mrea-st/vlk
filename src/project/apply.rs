mod signatures;

use std::borrow::Cow;
use std::collections::BTreeMap;

use rustc_hash::FxHashSet;

use crate::error::Result;
use crate::ir::FunctionIr;
use crate::loader::{Function, Image};
use crate::render::Symbols;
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
        for name in &types.ordinary_names {
            if symbols
                .functions
                .values()
                .chain(symbols.data.values())
                .chain(symbols.import_slots.values())
                .any(|symbol| crate::types::sanitize(symbol) == *name)
            {
                return Err(error(
                    "name_collision",
                    format!("declaration name is already used by a symbol: {name}"),
                ));
            }
        }
        for definition in &types.definitions {
            symbols.user_definitions.insert(definition.name.clone());
        }
        for entry in &self.annotations {
            match entry.target {
                Target::Function { address } => {
                    if let Some(name) = &entry.name {
                        rename_function(name, address, &types, &mut symbols)?;
                    }
                }
                Target::Global { address } => {
                    if let Some(name) = &entry.name {
                        name_global(name, address, &types, &mut symbols)?;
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
        Ok(Prepared {
            types,
            symbols,
            globals,
        })
    }

    /// Applies the annotations to `ir`. `symbols` start as those of `prepared` and
    /// take the names of the function's own parameters and locals.
    pub(crate) fn apply(
        &self,
        prepared: &Prepared,
        ir: &mut FunctionIr,
        symbols: &mut Cow<'_, Symbols>,
    ) -> Result<()> {
        let types = &prepared.types;
        for definition in &types.definitions {
            if let Some(tag) = definition.name.strip_prefix("struct ")
                && ir.structures.iter().any(|structure| structure.name == tag)
            {
                return Err(error(
                    "name_collision",
                    format!(
                        "function at 0x{:x}: {} is an inferred layout; choose a distinct declaration name and bind it to the parameter or local",
                        ir.addr, definition.name
                    ),
                ));
            }
            ir.definitions.retain(|old| old.name != definition.name);
            ir.members.retain(|old| {
                Some(old.structure.as_str()) != definition.name.strip_prefix("struct ")
            });
            ir.definitions.push(definition.clone());
        }
        ir.members.extend(types.members.clone());
        for (address, ty, size) in &prepared.globals {
            ir.debug_globals.retain(|(old, _, _)| old != address);
            ir.debug_globals.push((*address, ty.clone(), *size));
        }
        if let Some(name) = self
            .get(&Target::Function { address: ir.addr })
            .and_then(|entry| entry.name.clone())
        {
            ir.name = Some(name);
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
        for entry in signatures.chain(others) {
            match &entry.target {
                Target::Parameter { function, storage } if *function == ir.addr => {
                    annotate_parameter(entry, ty(entry)?, storage, ir, symbols)?;
                }
                Target::Local { function, storage } if *function == ir.addr => match storage {
                    Storage::Stack { offset } => {
                        annotate_stack_local(entry, ty(entry)?, *offset, types, ir, symbols)?;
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
                }
                _ => {}
            }
        }
        let mut parameter_names = FxHashSet::default();
        if self.annotations.iter().any(|entry| matches!(entry.target, Target::Parameter { function, .. } | Target::Signature { function } if function == ir.addr)) {
            let names = ir.params.iter().map(|parameter| &parameter.name).chain(ir.stack_params.iter().map(|parameter| &parameter.name));
            for name in names {
                if !parameter_names.insert(name) || symbols.functions.values().chain(symbols.data.values()).chain(symbols.import_slots.values()).any(|symbol| symbol == name) {
                    return Err(error("name_collision", format!("parameter name is already used: {name}")));
                }
            }
        }
        Ok(())
    }

    pub(crate) fn validate_rendered_names(&self, code: &str) -> Result<()> {
        for entry in &self.annotations {
            if let Target::Declaration { name } = &entry.target
                && let Some(tag) = name
                    .strip_prefix("struct ")
                    .or_else(|| name.strip_prefix("enum "))
            {
                let prefixes = [
                    format!("struct {tag} {{"),
                    format!("union {tag} {{"),
                    format!("enum {tag} {{"),
                ];
                if code.lines().any(|line| {
                    prefixes
                        .iter()
                        .any(|prefix| line.trim_start().starts_with(prefix))
                }) {
                    return Err(error(
                        "name_collision",
                        format!("declaration tag is already used by generated support code: {tag}"),
                    ));
                }
            }
        }
        Ok(())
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
                    .replace(['\r', '\0', '\\'], " ");
                text.push_str(&format!("/* 0x{address:x}: {comment} */\n"));
            }
        }
        text
    }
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
    pub(crate) fn declarations(&self) -> String {
        if self.types.declarations.is_empty() {
            return String::new();
        }
        crate::render::project_section(&self.types.declarations.join("\n"))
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
            | Convention::Lp64
            | Convention::N64
    )
}

fn resolve_local_storage(ir: &FunctionIr, storage: &Storage) -> Result<u16> {
    let register = match storage {
        Storage::Register { register } | Storage::Definition { register, .. } => *register,
        Storage::Stack { .. } => unreachable!(),
    };
    let used: FxHashSet<_> = ir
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
            ir.variable_registers.get(index).copied().unwrap_or(*index) == register
                && !ir.params.iter().any(|p| p.index == *index)
        })
        .filter(|index| match storage {
            Storage::Definition {
                block, statement, ..
            } => ir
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
        (Some(index), None) => Ok(index),
        (None, _) => Err(error(
            "unknown_storage",
            format!("no local at {storage:?} in 0x{:x}", ir.addr),
        )),
        _ => Err(error(
            "ambiguous_storage",
            format!("multiple locals at {storage:?}; select a definition origin"),
        )),
    }
}

#[must_use]
pub fn origins(ir: &FunctionIr) -> Vec<serde_json::Value> {
    use serde_json::json;
    let mut result = Vec::new();
    for param in &ir.params {
        result.push(json!({"target": Target::Parameter { function: ir.addr, storage: Storage::Register { register: param.index } }, "name": param.name, "c_type": param.ty.to_string()}));
    }
    for param in &ir.stack_params {
        result.push(json!({"target": Target::Parameter { function: ir.addr, storage: Storage::Stack { offset: param.offset } }, "name": param.name, "c_type": param.ty.to_string()}));
    }
    let mut seen = FxHashSet::default();
    for block in &ir.blocks {
        for (statement, stmt) in block.stmts.iter().enumerate() {
            for index in crate::ir::visit::statement_writes(stmt) {
                if !seen.insert(index) || ir.params.iter().any(|p| p.index == index) {
                    continue;
                }
                let register = ir.variable_registers.get(&index).copied().unwrap_or(index);
                if register == crate::arch::stack_pointer(ir.isa) {
                    continue;
                }
                result.push(json!({"target": Target::Local { function: ir.addr, storage: Storage::Definition { register, block: block.start, statement } }}));
            }
        }
    }
    for (offset, name, ty, _) in crate::render::project_locals(ir) {
        result.push(json!({"target": Target::Local { function: ir.addr, storage: Storage::Stack { offset } }, "name": name, "c_type": ty.to_string()}));
    }
    result
}

pub(crate) fn scalar_parameters(ir: &FunctionIr) -> Result<Vec<(String, CType)>> {
    if ir.variadic || !scalar_convention(ir.convention) {
        return Err(error(
            "unsupported_signature",
            "override requires a nonvariadic scalar ABI",
        ));
    }
    let count = ir.params.len().saturating_add(ir.stack_params.len());
    let mut registers = ir.params.iter();
    let mut parameters = Vec::new();
    for position in 0..count {
        let mut stack = ir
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
    if registers.next().is_some() || ir.stack_params.iter().any(|param| param.position >= count) {
        return Err(error(
            "unsupported_signature",
            "incomplete parameter storage mapping",
        ));
    }
    Ok(parameters)
}

/// Names the function at `address`. A name of a known library function, of
/// a declaration or of another symbol is refused.
fn rename_function(name: &str, address: u64, types: &Types, symbols: &mut Symbols) -> Result<()> {
    let existing = symbols.functions.get(&address).map(String::as_str);
    if (crate::prototypes::of(name, false).is_some() || crate::prototypes::runtime(name).is_some())
        && existing != Some(name)
    {
        return Err(error(
            "name_collision",
            format!("name is reserved for a known library function: {name}"),
        ));
    }
    if types.ordinary_names.contains(name)
        || (existing != Some(name)
            && symbols
                .import_slots
                .values()
                .any(|symbol| crate::types::sanitize(symbol) == *name))
        || symbols
            .functions
            .iter()
            .any(|(other, existing)| *other != address && crate::types::sanitize(existing) == *name)
        || symbols
            .data
            .values()
            .any(|existing| crate::types::sanitize(existing) == *name)
    {
        return Err(error(
            "name_collision",
            format!("symbol name is already used: {name}"),
        ));
    }
    if !symbols.functions.contains_key(&address) {
        symbols.unnamed_functions.insert(address);
    }
    let original = symbols
        .functions
        .get(&address)
        .cloned()
        .unwrap_or_else(|| format!("sub_{address:x}"));
    symbols.original_functions.insert(address, original);
    symbols.functions.insert(address, name.to_owned());
    symbols.renamed();
    Ok(())
}

/// Names the data at `address`. A name of a declaration or of another symbol is
/// refused.
fn name_global(name: &str, address: u64, types: &Types, symbols: &mut Symbols) -> Result<()> {
    if types.ordinary_names.contains(name)
        || symbols
            .import_slots
            .values()
            .any(|symbol| crate::types::sanitize(symbol) == *name)
        || symbols
            .data
            .iter()
            .any(|(other, existing)| *other != address && crate::types::sanitize(existing) == *name)
        || symbols
            .functions
            .values()
            .any(|existing| crate::types::sanitize(existing) == *name)
    {
        return Err(error(
            "name_collision",
            format!("symbol name is already used: {name}"),
        ));
    }
    symbols.constant_names.remove(&address);
    symbols.data.insert(address, name.to_owned());
    symbols.renamed();
    Ok(())
}

/// Gives the parameter of `ir` at `storage` the name and the type of the
/// annotation. The type must be an integer or a pointer, and the declared
/// signature must pass no aggregate.
fn annotate_parameter(
    entry: &Annotation,
    ty: Option<CType>,
    storage: &Storage,
    ir: &mut FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<()> {
    if ir
        .declared_signature
        .as_ref()
        .is_some_and(|signature| match &signature.abi {
            Ok(abi) => abi
                .arguments
                .iter()
                .chain(&abi.result)
                .any(|value| value.aggregate),
            Err(_) => true,
        })
    {
        return Err(error(
            "unsupported_signature",
            "parameter storage has an aggregate or unresolved source ABI",
        ));
    }
    let function = ir.addr;
    let param = match storage {
        Storage::Register { register } => ir
            .params
            .iter_mut()
            .find(|p| p.index == *register)
            .map(|p| (&mut p.name, &mut p.ty)),
        Storage::Stack { offset } => ir
            .stack_params
            .iter_mut()
            .find(|p| p.offset == *offset)
            .map(|p| (&mut p.name, &mut p.ty)),
        Storage::Definition { .. } => None,
    };
    let Some((name, param_type)) = param else {
        return Err(error(
            "unknown_storage",
            format!("no parameter at {storage:?} in 0x{function:x}"),
        ));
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
    Ok(())
}

/// Gives the local of `ir` at stack `offset` the name and the type of the
/// annotation. The type must fill one existing local exactly.
fn annotate_stack_local(
    entry: &Annotation,
    ty: Option<CType>,
    offset: i64,
    types: &Types,
    ir: &mut FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<()> {
    let function = ir.addr;
    let locals = crate::render::project_locals(ir);
    if !locals.iter().any(|(slot, _, _, _)| *slot == offset) {
        return Err(error(
            "unknown_storage",
            format!("no local at stack offset {offset} in 0x{function:x}"),
        ));
    }
    if let Some(name) = &entry.name {
        symbols
            .to_mut()
            .stack_names
            .insert((ir.addr, offset), name.clone());
    }
    let Some(ty) = ty else {
        return Ok(());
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
            ir.debug_locals
                .iter()
                .find(|local| local.slot == offset)
                .map(|local| local.name.clone())
        })
        .unwrap_or_else(|| format!("stack_{:x}", offset.unsigned_abs()));
    ir.debug_locals.retain(|local| local.slot != offset);
    ir.debug_locals.push(DebugLocal {
        name,
        ty,
        slot: offset,
        size,
    });
    Ok(())
}

/// Gives the local of `ir` that `storage` holds in a register the name and
/// the type of the annotation. The type must be an integer or a pointer.
fn annotate_register_local(
    entry: &Annotation,
    ty: Option<CType>,
    storage: &Storage,
    ir: &FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<()> {
    let index = resolve_local_storage(ir, storage)?;
    if let Some(name) = &entry.name {
        symbols
            .to_mut()
            .variable_names
            .insert((ir.addr, index), name.clone());
    }
    if let Some(ty) = ty {
        if !ty.is_pointer() && ty.integer().is_none() {
            return Err(error(
                "unsupported_type",
                "register locals require integer or pointer types",
            ));
        }
        symbols.to_mut().variable_types.insert((ir.addr, index), ty);
    }
    Ok(())
}
