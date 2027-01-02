mod signatures;

use std::borrow::Cow;
use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::error::Result;
use crate::ir::{BinOp, ConstantTable, Expr, FunctionIr};
use crate::loader::{Function, Image};
use crate::render::listing::Listing;
use crate::render::{Given, Symbols, Variable, Write};
use crate::target::Format;
use crate::types::{CType, Convention, DebugLocal, StackParam, vacant};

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

    /// The annotations that decide what recovered structures are called.
    pub(crate) fn structure_names(&self) -> impl Iterator<Item = &Annotation> {
        self.annotations.iter().filter(|entry| {
            matches!(
                entry.target,
                Target::Function { .. }
                    | Target::Structure { .. }
                    | Target::Member { .. }
                    | Target::Declaration { .. }
            )
        })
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
                }
                _ => {}
            }
        }
        symbols.renamed();
        Ok(Prepared { types, symbols })
    }

    /// Applies the annotations to `ir`. `symbols` start as those of `prepared` and
    /// take the names of the function's own parameters and locals. Gives those that the
    /// function cannot follow, by their numbers, each with the reason.
    pub(crate) fn apply(
        &self,
        prepared: &Prepared,
        ir: &mut FunctionIr,
        symbols: &mut Cow<'_, Symbols>,
    ) -> Result<Vec<(usize, String)>> {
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
        let declares = self.annotations.iter().any(|entry| {
            matches!(entry.target, Target::Parameter { function, .. } | Target::Signature { function } if function == ir.addr)
        });
        let is_main = declares
            && crate::passes::signature::standard_main(
                ir,
                (prepared.symbols)
                    .original_or_printed_function_name(ir.addr)
                    .map(String::as_str),
                prepared.symbols.target_format == Some(Format::MachO),
            );
        if self
            .get(&Target::Function { address: ir.addr })
            .is_some_and(|entry| entry.name.is_some())
        {
            ir.name = prepared.symbols.functions.get(&ir.addr).cloned();
        }
        let mut entries: Vec<_> = self.annotations.iter().enumerate().collect();
        entries.sort_by_key(|(_, entry)| !matches!(entry.target, Target::Signature { .. }));
        let mut unapplied = Vec::new();
        for (number, entry) in entries {
            let ty = match entry.c_type.as_deref().map(|ty| types.parse(ty)) {
                None => None,
                Some(Ok(ty)) => Some(ty),
                Some(Err(reason)) => {
                    unapplied.push((number, reason));
                    None
                }
            };
            let reason = match &entry.target {
                Target::Parameter { function, storage } if *function == ir.addr => {
                    annotate_parameter(entry, ty, storage, is_main, ir, symbols)
                }
                Target::Local { function, storage } if *function == ir.addr => match storage {
                    Storage::Stack { offset } => {
                        annotate_stack_local(entry, ty, *offset, types, ir, symbols)
                    }
                    _ => annotate_register_local(number, entry, ty, storage, ir, symbols)?,
                },
                Target::Global { address } => {
                    ty.and_then(|ty| type_datum(*address, ty, types, ir, &prepared.symbols))
                }
                Target::Signature { function } => signatures::apply(
                    types,
                    entry.text.as_deref().unwrap_or_default(),
                    *function,
                    is_main,
                    ir,
                    symbols,
                )?,
                _ => None,
            };
            unapplied.extend(reason.map(|reason| (number, reason)));
        }
        if declares {
            name_parameters_apart(ir, symbols);
        }
        Ok(unapplied)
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

    /// Those that the function `called` does not follow, which are `refused`, each with the
    /// reason, or for writes of no printed variable, as sentences.
    pub(crate) fn unapplied(
        &self,
        refused: Vec<(usize, String)>,
        unprinted: &[usize],
        called: &str,
    ) -> Vec<(usize, String)> {
        let unprinted = unprinted.iter();
        let unprinted = unprinted.map(|at| (*at, missing(&self.annotations[*at], called)));
        let all = refused.into_iter().chain(unprinted);
        all.map(|(number, reason)| {
            let entry = &self.annotations[number];
            let given = [&entry.c_type, &entry.name, &entry.text]
                .into_iter()
                .flatten();
            let given = given.map(String::as_str).next().unwrap_or_default();
            (number, format!("`{given}` is not applied: {reason}"))
        })
        .collect()
    }

    /// The comments on instructions of `ir`, each with the address.
    pub(crate) fn comments(&self, ir: &FunctionIr) -> Vec<(u64, String)> {
        let mut comments = Vec::new();
        for entry in &self.annotations {
            if let Target::Comment { address } = entry.target
                && (address == ir.addr
                    || address
                        .checked_sub(ir.addr)
                        .is_some_and(|offset| offset < ir.size))
            {
                // A backslash, also written as a trigraph, joins what the next line begins with.
                let comment = entry
                    .text
                    .as_deref()
                    .unwrap_or_default()
                    .replace("*/", "* /")
                    .replace("*\\", "* \\")
                    .replace("*?", "* ?")
                    .replace(|c: char| c.is_control() && c != '\n' && c != '\t', " ");
                comments.push((address, comment));
            }
        }
        comments
    }
}

/// That `function` has no variable where `entry` names one.
pub(crate) fn missing(entry: &Annotation, function: &str) -> String {
    let (kind, storage) = match &entry.target {
        Target::Parameter { storage, .. } => ("parameter", storage),
        Target::Local { storage, .. } => ("local", storage),
        _ => unreachable!("only variables can be missing"),
    };
    format!("{function} has no {kind} at {}", serde_json::json!(storage))
}

/// The name and the address of the function `ir`.
pub(crate) fn called(ir: &FunctionIr) -> String {
    let name = ir.name.clone();
    let name = name.unwrap_or_else(|| format!("sub_{:x}", ir.addr));
    format!("{name} at 0x{:x}", ir.addr)
}

/// Where a parameter is and whether C declares it, which bounds the types it can have.
#[derive(Clone, Copy)]
struct Room {
    pointer: u8,
    is_main: bool,
    /// The bytes of it that the function uses, where it is on the stack.
    on_stack: Option<u64>,
}

fn stack_use(ir: &FunctionIr, param: &StackParam) -> u64 {
    crate::render::stack_bytes_used(ir, param.offset, param.size)
}

impl Room {
    /// Gives what is called `name` and has the type `held` the type `given`, or tells why not.
    /// The type it had is returned where C no longer reads the same values without it.
    fn retype(
        self,
        given: CType,
        name: &str,
        held: &mut CType,
    ) -> std::result::Result<Option<CType>, String> {
        let is_same = given.canonical() == held.canonical();
        if self.is_main {
            let reason = || format!("C declares `{name}` of `main` as `{held}`");
            return is_same.then_some(None).ok_or_else(reason);
        }
        let (size, room) = (given.size(self.pointer), held.size(self.pointer));
        let is_narrow = (self.on_stack.zip(size))
            .is_some_and(|(used, size)| used <= u64::from(size))
            && !given.is_bool()
            && given.integer().is_some()
            && held.integer().is_some();
        if !is_narrow && !given.keeps(held, self.pointer) {
            return Err(crate::render::loses(held, name));
        }
        if self.on_stack.is_some() && size > room {
            return Err(format!("`{name}` has the place of a `{held}` on the stack"));
        }
        if self.on_stack.is_none() && !is_same && size > Some(self.pointer) {
            return Err(format!(
                "the register of `{name}` has {} bytes",
                self.pointer
            ));
        }
        let extends = given.extends(held, self.pointer);
        let held = std::mem::replace(held, given);
        Ok((!extends).then_some(held))
    }
}

/// Declares the datum at `address` with the type `ty`, that of an element where `ir` indexes
/// it, or tells why not.
fn type_datum(
    address: u64,
    ty: CType,
    types: &Types,
    ir: &mut FunctionIr,
    symbols: &Symbols,
) -> Option<String> {
    let Some((mut size, _)) = types.object(&ty) else {
        return Some(format!("nothing tells that the datum holds a `{ty}`"));
    };
    let (mut is_used, mut is_array) = (false, false);
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        for operand in stmt.operands() {
            walk(operand, &mut |expr| {
                is_used |= (expr.place()).is_some_and(|at| at.wrapping_sub(address) < size);
                if let Expr::Bin { op: BinOp::Add, .. } = expr {
                    let mut terms = Vec::new();
                    crate::ir::visit::sum_terms(expr, false, &mut terms);
                    is_array |= terms.iter().any(|(term, _)| term.place() == Some(address))
                        && terms
                            .iter()
                            .any(|(term, _)| !matches!(term, Expr::Const(..)));
                }
            });
        }
    }
    if !is_used {
        return None;
    }
    if let Some(variable) = symbols.library_variables.get(&address) {
        return (variable.ty.canonical() != ty.canonical())
            .then(|| format!("a header declares `{}` as `{}`", variable.name, variable.ty));
    }
    let tables = ir.code.constant_tables.iter();
    let mut tables = tables.filter(|table| table.address == address).peekable();
    if tables.peek().is_some() {
        let width = |table: &ConstantTable| u64::from(table.width);
        let Some(table) = tables.find(|table| ty.integer().is_some() && width(table) == size)
        else {
            return Some(format!(
                "the values of the array are printed as integers of the width they are read in, and `{ty}` is none"
            ));
        };
        size *= table.values.len() as u64;
        is_array = true;
    } else if is_array && let Some(known) = symbols.data_sizes.get(&address) {
        size = size.max(*known);
    }
    let apart = |(start, _, bytes): &(u64, CType, u64)| {
        start.saturating_add(*bytes) <= address || address.saturating_add(size) <= *start
    };
    ir.types.debug_globals.retain(apart);
    ir.types.data.retain(apart);
    let ty = if is_array {
        CType::Array(Box::new(ty))
    } else {
        ty
    };
    ir.types.data.push((address, ty, size));
    None
}

fn walk<'a>(expr: &'a Expr, see: &mut impl FnMut(&'a Expr)) {
    see(expr);
    for child in crate::ir::visit::children(expr) {
        walk(child, see);
    }
}

/// A project read for one binary.
pub(crate) struct Prepared {
    types: Types,
    /// The symbols of the binary with the names the project gives them.
    pub(crate) symbols: Symbols,
}

impl Prepared {
    /// Whether a declaration of the project or of a header has the tag `tag`.
    pub(crate) fn declares(&self, tag: &str) -> bool {
        let is_tag = |name: &str| name.split_once(' ').is_some_and(|(_, known)| known == tag);
        let mut definitions = self.types.definitions.iter();
        definitions.any(|definition| is_tag(&definition.name))
            || self.types.layout.declares(&format!("struct {tag}"))
            || self.types.layout.declares(&format!("union {tag}"))
    }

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

pub(super) fn resolve_local_storage(
    ir: &FunctionIr,
    storage: &Storage,
) -> Result<Option<RegisterIndex>> {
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
pub(super) fn writes(ir: &FunctionIr) -> Vec<(Write, Storage)> {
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
pub(super) fn never_written(ir: &FunctionIr, index: RegisterIndex) -> Option<Storage> {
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

/// A variable that an annotation can name.
#[derive(serde::Serialize)]
pub struct Origin {
    pub target: Target,
    #[serde(flatten)]
    pub declared: Option<Declared>,
}

/// How a variable is declared without an annotation.
#[derive(serde::Serialize)]
pub struct Declared {
    pub name: String,
    pub c_type: String,
}

#[must_use]
pub fn origins(ir: &FunctionIr) -> Vec<Origin> {
    let function = ir.addr;
    let declared = |target, name: &str, ty: &CType| Origin {
        target,
        declared: Some(Declared {
            name: name.to_owned(),
            c_type: ty.to_string(),
        }),
    };
    let parameter = |storage| Target::Parameter { function, storage };
    let local = |storage| Target::Local { function, storage };
    let registers = ir.declaration.params.iter().map(|param| {
        let storage = Storage::Register {
            register: param.index,
        };
        declared(parameter(storage), &param.name, &param.ty)
    });
    let stacked = ir.declaration.stack_params.iter().map(|param| {
        let storage = Storage::Stack {
            offset: param.offset,
        };
        declared(parameter(storage), &param.name, &param.ty)
    });
    let first_writes = writes(ir).into_iter().filter(|(write, _)| write.is_first);
    let written = first_writes.map(|(_, storage)| Origin {
        target: local(storage),
        declared: None,
    });
    let locals = crate::render::project_locals(ir).into_iter();
    let locals =
        locals.map(|(offset, name, ty, _)| declared(local(Storage::Stack { offset }), &name, &ty));
    (registers.chain(stacked).chain(written).chain(locals)).collect()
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

fn rename_function(name: String, address: u64, symbols: &mut Symbols) {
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

/// Gives the parameter of `ir` at `storage` the name and the type of the annotation, or tells
/// why not.
fn annotate_parameter(
    entry: &Annotation,
    ty: Option<CType>,
    storage: &Storage,
    is_main: bool,
    ir: &mut FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Option<String> {
    let room = Room {
        pointer: crate::arch::pointer_bytes(ir.isa),
        is_main,
        on_stack: match storage {
            Storage::Stack { offset } => {
                let mut params = ir.declaration.stack_params.iter();
                let param = params.find(|param| param.offset == *offset);
                param.map(|param| stack_use(ir, param))
            }
            _ => None,
        },
    };
    let has_aggregates = passes_aggregate(ir);
    let function = ir.addr;
    let declaration = &mut ir.declaration;
    let param = match storage {
        Storage::Register { register } => {
            let mut params = declaration.params.iter_mut();
            let param = params.find(|param| param.index == *register);
            param.map(|param| (&mut param.name, &mut param.ty))
        }
        Storage::Stack { offset } => {
            let mut params = declaration.stack_params.iter_mut();
            let param = params.find(|param| param.offset == *offset);
            param.map(|param| (&mut param.name, &mut param.ty))
        }
        Storage::Definition { .. } => None,
    };
    let Some((name, held)) = param else {
        return Some(missing(entry, &called(ir)));
    };
    if let Some(given) = &entry.name {
        name.clone_from(given);
        if let Storage::Register { register } = storage {
            let names = &mut symbols.to_mut().variable_names;
            names.insert((function, *register), given.clone());
        }
    }
    let ty = ty?;
    if has_aggregates {
        return Some("the function takes or returns a structure by value".to_owned());
    }
    match room.retype(ty, name, held) {
        Ok(Some(held)) => {
            if let Storage::Register { register } = storage {
                symbols.to_mut().held.insert((function, *register), held);
            }
            None
        }
        Ok(None) => None,
        Err(reason) => Some(reason),
    }
}

/// Gives the local of `ir` at stack `offset` the name and the type of the annotation, or
/// tells why not. The type must fill one existing local exactly.
fn annotate_stack_local(
    entry: &Annotation,
    ty: Option<CType>,
    offset: i64,
    types: &Types,
    ir: &mut FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Option<String> {
    let locals = crate::render::project_locals(ir);
    let mut here = locals
        .iter()
        .filter(|(slot, ..)| *slot == offset)
        .peekable();
    let Some((_, name, held, room)) = here.peek() else {
        return Some(missing(entry, &called(ir)));
    };
    let reason = match room {
        0 => format!("the function uses the bytes of `{name}` as several types"),
        _ => format!("the local is a `{held}` of {room} bytes"),
    };
    if let Some(name) = &entry.name {
        symbols
            .to_mut()
            .stack_names
            .insert((ir.addr, offset), name.clone());
    }
    let name = entry.name.as_ref().unwrap_or(name).clone();
    let ty = ty?;
    let Some((size, _)) = types
        .object(&ty)
        .filter(|(size, _)| here.any(|(.., room)| room == size))
    else {
        return Some(reason);
    };
    let is_scalar = ty.is_pointer() || ty.integer().is_some() || ty.precision().is_some();
    if is_scalar {
        let types = &mut symbols.to_mut().stack_types;
        types.insert((ir.addr, offset), ty.clone());
    }
    let holds = |(slot, _, _, room): &(i64, String, CType, u64)| {
        *slot < offset && slot.saturating_add_unsigned(*room) > offset
    };
    if locals.iter().any(holds) {
        return (!is_scalar).then(|| "the local is a part of another".to_owned());
    }
    ir.frame.debug_locals.retain(|local| local.slot != offset);
    ir.frame.debug_locals.push(DebugLocal {
        name,
        ty,
        slot: offset,
        size,
    });
    None
}

/// Gives the local of `ir` that `storage` holds in a register the name and the type of the
/// annotation `number`, or tells why not.
fn annotate_register_local(
    number: usize,
    entry: &Annotation,
    ty: Option<CType>,
    storage: &Storage,
    ir: &FunctionIr,
    symbols: &mut Cow<'_, Symbols>,
) -> Result<Option<String>> {
    let index = resolve_local_storage(ir, storage)?;
    let name = entry.name.clone();
    if let Some(write) = write_at(ir, storage) {
        let given = Given {
            number,
            write,
            name,
            ty,
        };
        symbols.to_mut().written.push(given);
        return Ok(None);
    }
    let Some(index) = index else {
        return Ok(Some(missing(entry, &called(ir))));
    };
    let symbols = symbols.to_mut();
    let variable = (ir.addr, index);
    symbols
        .variable_names
        .extend(name.map(|name| (variable, name)));
    let Some(ty) = ty else {
        return Ok(None);
    };
    // It has what the caller left in the register.
    if !ty.keeps(&CType::U64, 8) {
        return Ok(Some("the function reads the whole register".to_owned()));
    }
    symbols.variable_types.insert(variable, ty);
    Ok(None)
}
