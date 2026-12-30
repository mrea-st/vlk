use std::collections::BTreeMap;
use vlk_arch::arch::RegisterIndex;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::render::Symbols;
use crate::render::names::{Known, Names, vacant_name};
use crate::render::places::{Key, key};
use crate::render::structure::Node;
use vlk_ir::ir::{BinOp, Call, Expr, FunctionIr, Stmt, StmtKind};
use vlk_types::types::CType;

#[derive(Clone, PartialEq, Eq)]
pub(in crate::render) enum NamedPlace {
    Register(RegisterIndex),
    Slot(Expr),
}

fn reads(expr: &Expr, counter: &NamedPlace) -> bool {
    match (counter, expr) {
        (NamedPlace::Register(index), Expr::Reg { index: read, .. }) => index == read,
        (NamedPlace::Slot(addr), Expr::Load { addr: read, .. }) if addr == read.as_ref() => true,
        _ => vlk_ir::ir::visit::children(expr)
            .into_iter()
            .any(|child| reads(child, counter)),
    }
}

fn loop_counter(init: &Stmt, looped: &Node) -> Option<NamedPlace> {
    match looped {
        Node::While {
            prefix,
            lhs,
            rhs,
            body,
            ..
        } if prefix.is_empty() => counted_name(init, lhs, rhs, body),
        Node::DoWhile { lhs, rhs, body, .. } => counted_name(init, lhs, rhs, body),
        Node::If { then, els, .. } if els.is_empty() => {
            let [looped @ Node::DoWhile { .. }] = then.as_slice() else {
                return None;
            };
            loop_counter(init, looped)
        }
        _ => None,
    }
}

pub(in crate::render) fn counted(
    init: &Stmt,
    lhs: &Expr,
    rhs: &Expr,
    body: &[Node],
) -> Option<NamedPlace> {
    let Some((Node::Stmt(step), _)) = body.split_last() else {
        return None;
    };
    let counter = match &init.kind {
        StmtKind::Assign { dest, .. } => NamedPlace::Register(dest.index),
        StmtKind::Store { addr, .. } => NamedPlace::Slot(addr.clone()),
        _ => return None,
    };
    let steps = match (&counter, step) {
        (
            NamedPlace::Register(index),
            Stmt {
                kind: StmtKind::Assign { dest, value, .. },
                ..
            },
        ) => dest.index == *index && reads(value, &counter),
        (
            NamedPlace::Slot(addr),
            Stmt {
                kind:
                    StmtKind::Store {
                        addr: written,
                        value,
                        ..
                    },
                ..
            },
        ) => written == addr && reads(value, &counter),
        _ => false,
    };
    (steps && (reads(lhs, &counter) || reads(rhs, &counter))).then_some(counter)
}

fn counted_name(init: &Stmt, lhs: &Expr, rhs: &Expr, body: &[Node]) -> Option<NamedPlace> {
    let counter = counted(init, lhs, rhs, body)?;
    let Some(Node::Stmt(step)) = body.last() else {
        return None;
    };
    let (StmtKind::Assign { value, .. } | StmtKind::Store { value, .. }) = &step.kind else {
        return None;
    };
    if non_counting_step(value, &counter) || reads(lhs, &counter) == reads(rhs, &counter) {
        return None;
    }
    Some(counter)
}

fn non_counting_step(value: &Expr, counter: &NamedPlace) -> bool {
    match value {
        Expr::SignExtend { value, .. } => non_counting_step(value, counter),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if is_width_mask(rhs) => non_counting_step(lhs, counter),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            ..
        } => matches_place(lhs, counter),
        Expr::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => matches_place(lhs, counter) && shifted_counter(rhs, counter),
        _ => false,
    }
}

fn shifted_counter(expr: &Expr, counter: &NamedPlace) -> bool {
    match expr {
        Expr::SignExtend { value, .. } => shifted_counter(value, counter),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if is_width_mask(rhs) => shifted_counter(lhs, counter),
        Expr::Bin {
            op: BinOp::Shr,
            lhs,
            ..
        } => matches_place(lhs, counter),
        _ => false,
    }
}

fn matches_place(expr: &Expr, place: &NamedPlace) -> bool {
    match (place, expr) {
        (NamedPlace::Register(index), Expr::Reg { index: read, .. }) => index == read,
        (NamedPlace::Slot(addr), Expr::Load { addr: read, .. }) => addr == read.as_ref(),
        (_, Expr::SignExtend { value, .. }) => matches_place(value, place),
        (
            _,
            Expr::Bin {
                op: BinOp::And,
                lhs,
                ..
            },
        ) => matches_place(lhs, place),
        _ => false,
    }
}

fn is_width_mask(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(mask, _)
        if *mask == u64::MAX || mask.checked_add(1).is_some_and(u64::is_power_of_two))
}

#[derive(Default)]
pub(in crate::render) struct Roles {
    registers: FxHashMap<RegisterIndex, String>,
    slots: FxHashMap<Expr, String>,
}

impl Roles {
    fn suggest_first(&mut self, place: NamedPlace, name: impl Into<String>) {
        match place {
            NamedPlace::Register(index) => {
                self.registers.entry(index).or_insert_with(|| name.into());
            }
            NamedPlace::Slot(addr) => {
                self.slots.entry(addr).or_insert_with(|| name.into());
            }
        }
    }

    fn prefer(&mut self, other: Self) {
        self.registers.extend(other.registers);
        self.slots.extend(other.slots);
    }

    pub(in crate::render) fn register(&self, index: RegisterIndex) -> Option<&str> {
        self.registers.get(&index).map(String::as_str)
    }

    pub(in crate::render) fn slot(&self, addr: &Expr) -> Option<&str> {
        self.slots.get(addr).map(String::as_str)
    }
}

fn named_place(expr: &Expr) -> Option<NamedPlace> {
    match expr {
        Expr::Reg { index, .. } => Some(NamedPlace::Register(*index)),
        Expr::Load { addr, .. } => Some(NamedPlace::Slot(addr.as_ref().clone())),
        Expr::SignExtend { value, .. } => named_place(value),
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if is_width_mask(rhs) => named_place(lhs),
        _ => None,
    }
}

fn integer_or_unknown(
    ir: &FunctionIr,
    symbols: &Symbols,
    types: &std::collections::BTreeMap<RegisterIndex, CType>,
    slot_types: &mut Option<FxHashMap<Key, CType>>,
    place: &NamedPlace,
) -> bool {
    match place {
        NamedPlace::Register(index) => {
            if let Some(param) = ir
                .declaration
                .params
                .iter()
                .find(|param| param.index == *index)
            {
                return param.ty.integer().is_some();
            }
            match types.get(index) {
                Some(ty) => ty.integer().is_some(),
                None => true,
            }
        }
        NamedPlace::Slot(addr) => {
            let slot_types =
                slot_types.get_or_insert_with(|| crate::render::locals::stored_types(ir, symbols));
            key(addr, vlk_arch::arch::stack_pointer(ir.isa))
                .and_then(|key| slot_types.get(&key))
                .is_none_or(|ty| ty.integer().is_some())
        }
    }
}

fn suggest_loop_names(
    nodes: &[Node],
    depth: usize,
    candidates: &mut Vec<(NamedPlace, &'static str)>,
) {
    for (position, node) in nodes.iter().enumerate() {
        if let Node::Stmt(init) = node
            && let Some(looped) = nodes.get(position + 1)
            && let Some(counter) = loop_counter(init, looped)
            && !candidates.iter().any(|(place, _)| *place == counter)
        {
            candidates.push((counter, ["i", "j", "k"][depth.min(2)]));
        }
        let depth = match node {
            Node::While { .. } | Node::DoWhile { .. } | Node::Forever { .. } => {
                depth.saturating_add(1)
            }
            _ => depth,
        };
        for body in node.bodies() {
            suggest_loop_names(body, depth, candidates);
        }
    }
}

pub(in crate::render) fn infer(ir: &FunctionIr, symbols: &Symbols) -> Roles {
    infer_with_nodes(ir, symbols, &crate::render::structure_best(ir), None)
}

/// The same for the code `nodes` of `ir`, with the `types` of its variables where they are
/// known.
pub(in crate::render) fn infer_with_nodes(
    ir: &FunctionIr,
    symbols: &Symbols,
    nodes: &[Node],
    types: Option<&BTreeMap<RegisterIndex, CType>>,
) -> Roles {
    let mut roles = Roles::default();
    let mut writes = BTreeMap::<RegisterIndex, usize>::new();
    let mut returned = Vec::new();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        if let StmtKind::Assign { dest, .. } = &stmt.kind {
            *writes.entry(dest.index).or_default() += 1;
        }
        if let StmtKind::Ret { value: expr, .. } = &stmt.kind {
            returned.push(named_place(expr));
        }
        let Some(Call {
            target,
            through,
            args,
            outputs,
            convention,
            ..
        }) = stmt.call()
        else {
            continue;
        };
        let name = target
            .and_then(|address| symbols.original_or_printed_function_name(address))
            .or_else(|| {
                let slot = vlk_prototypes::prototypes::pointer_slot(ir.isa, through.as_ref()?)?;
                symbols.import_name(&slot)
            });
        let signature = target
            .and_then(|target| ir.callee(target))
            .and_then(|callee| callee.signature.as_ref().or(callee.method.as_ref()));
        let callee = name.map(|name| name.strip_prefix('_').unwrap_or(name));
        let prototype = callee.and_then(|name| symbols.library_prototype(name));
        let hints = callee.and_then(vlk_prototypes::prototypes::effects::lookup);
        let naming = hints.and_then(|effects| effects.naming.as_ref());
        if let Some(args) = args {
            for (position, arg) in args.iter().enumerate() {
                if let Some(counter) = named_place(arg) {
                    let source_name = signature
                        .and_then(|signature| signature.params.get(position))
                        .map(|(name, _)| name.as_str())
                        .and_then(usable_parameter_name)
                        .or_else(|| {
                            naming
                                .and_then(|naming| naming.parameters.get(position))
                                .copied()
                                .and_then(usable_parameter_name)
                        })
                        .or_else(|| {
                            prototype
                                .and_then(|prototype| prototype.parameter_names.get(position))
                                .map(String::as_str)
                                .and_then(usable_parameter_name)
                        });
                    if let Some(name) = source_name {
                        roles.suggest_first(counter, name);
                    }
                }
            }
        }
        if let Some(name) = naming.and_then(|naming| naming.result) {
            for output in outputs {
                if convention.results().first() == Some(&output.register) {
                    roles.suggest_first(NamedPlace::Register(output.dest.index), name);
                }
            }
        }
    }
    if let Some(Some(counter)) = returned.first()
        && returned.iter().all(|other| other.as_ref() == Some(counter))
    {
        let assigned = match counter {
            NamedPlace::Register(index) => {
                if ir.code.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
                    stmt.call_outputs()
                        .iter()
                        .any(|output| output.dest.index == *index)
                }) {
                    0
                } else {
                    writes.get(index).copied().unwrap_or(0)
                }
            }
            NamedPlace::Slot(addr) => ir
                .code.blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .filter(|stmt| matches!(&stmt.kind, StmtKind::Store { addr: written, .. } if written == addr))
                .count(),
        };
        if assigned > 1 {
            roles.suggest_first(counter.clone(), "result");
        }
    }
    let mut candidates = Vec::new();
    suggest_loop_names(nodes, 0, &mut candidates);
    let found = std::cell::LazyCell::new(|| vlk_analysis::types::variables::types(ir));
    let mut slot_types = None;
    let mut counters = Roles::default();
    for (counter, name) in candidates {
        if integer_or_unknown(
            ir,
            symbols,
            types.unwrap_or_else(|| &found),
            &mut slot_types,
            &counter,
        ) {
            counters.suggest_first(counter, name);
        }
    }
    roles.prefer(counters);
    roles
}

fn usable_parameter_name(name: &str) -> Option<&str> {
    // A header spells its parameters in the identifiers C reserves for the
    // implementation; the code that passes the value takes the plain name.
    let name = if name.starts_with("__")
        || name
            .strip_prefix('_')
            .is_some_and(|rest| rest.starts_with(|character: char| character.is_ascii_uppercase()))
    {
        name.trim_start_matches('_')
    } else {
        name
    };
    if crate::render::globals::identifier(name) != name
        || name.strip_prefix('a').is_some_and(|suffix| {
            !suffix.is_empty() && suffix.chars().all(|character| character.is_ascii_digit())
        })
        || name.strip_prefix('v').is_some_and(|suffix| {
            !suffix.is_empty() && suffix.chars().all(|character| character.is_ascii_digit())
        })
        || name.strip_prefix("local_").is_some_and(|suffix| {
            !suffix.is_empty() && suffix.chars().all(|character| character.is_ascii_digit())
        })
    {
        return None;
    }
    Some(name)
}

/// Has the parameters of `ir` give way to the data it names, which are called the same in
/// every function.
pub(in crate::render) fn yield_to_data(ir: &mut FunctionIr, symbols: &Symbols) {
    fn visit(value: &Expr, base: &super::super::globals::Base, taken: &mut FxHashSet<String>) {
        if let Some(address) = value.place() {
            taken.extend(base.names_at(address));
        }
        for child in vlk_ir::ir::visit::children(value) {
            visit(child, base, taken);
        }
    }
    let base = symbols.globals();
    let mut data = FxHashSet::default();
    for operand in (ir.code.blocks.iter())
        .flat_map(|block| &block.stmts)
        .flat_map(|stmt| stmt.operands())
    {
        visit(operand, &base, &mut data);
    }
    let declaration = &mut ir.declaration;
    let registers = declaration.params.iter_mut().map(|param| &mut param.name);
    let stack = declaration.stack_params.iter_mut();
    let mut names: Vec<&mut String> = registers
        .chain(stack.map(|param| &mut param.name))
        .collect();
    let mut taken: FxHashSet<String> = names.iter().map(|name| (**name).clone()).collect();
    taken.extend(data.iter().cloned());
    for name in &mut names {
        if data.contains(name.as_str()) {
            **name = vacant_name(name, &mut taken);
        }
    }
}

/// The names the variables of `ir` may not have before any is chosen: those of the
/// program, of the parameters, of the function and its callees, and of its types.
pub(in crate::render) fn reserved<'symbols>(
    ir: &FunctionIr,
    symbols: &'symbols Symbols,
) -> Names<'symbols> {
    let others = [symbols.data_names(), Known::Set(&symbols.reserved_names)];
    let mut names = Names::over(
        symbols.code_names().into_iter().chain(others),
        ir.declaration
            .params
            .iter()
            .map(|param| param.name.clone())
            .chain(
                ir.declaration
                    .stack_params
                    .iter()
                    .map(|param| param.name.clone()),
            ),
    );
    // Also when a datum has the name, which gives way to it.
    names.extend([match &ir.name {
        Some(name) => vlk_types::types::sanitize(name),
        None => format!("sub_{:x}", ir.addr),
    }]);
    names.extend(
        ir.code
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StmtKind::Call(call)
                    if let Call {
                        target: Some(target),
                        through: None,
                        ..
                    } = &**call
                        && !symbols.functions.contains_key(target) =>
                {
                    Some(format!("sub_{target:x}"))
                }
                _ => None,
            }),
    );
    names.add_types(
        ir.types
            .value_types
            .values()
            .chain(ir.declaration.params.iter().map(|param| &param.ty))
            .chain(ir.declaration.stack_params.iter().map(|param| &param.ty))
            .chain(ir.types.members.iter().map(|member| &member.ty))
            .chain(
                ir.types
                    .structures
                    .iter()
                    .flat_map(|structure| structure.fields.iter().map(|(_, ty)| ty)),
            )
            .chain(std::iter::once(&ir.declaration.ret_type)),
    );
    for definition in &ir.types.definitions {
        names.add_type(&definition.name);
    }
    names
}

/// Names the parameters that still have the name of their position after what `nodes`,
/// the function's code, uses them for.
pub(in crate::render) fn name_parameters(
    ir: &mut FunctionIr,
    symbols: &Symbols,
    nodes: &[Node],
    types: Option<&BTreeMap<RegisterIndex, CType>>,
    names: &mut Names<'_>,
) {
    // A source declaration owns its parameter names, including names like a0.
    if ir.declaration.signature.is_some()
        || !ir
            .declaration
            .params
            .iter()
            .enumerate()
            .any(|(position, param)| param.name == format!("a{position}"))
    {
        return;
    }
    let roles = infer_with_nodes(ir, symbols, nodes, types);
    // A parameter's variable plays the parameter's role.
    let variables = vlk_analysis::passes::parameters::parameter_variables(ir);
    for (position, param) in ir.declaration.params.iter_mut().enumerate() {
        if param.name == format!("a{position}")
            && let Some(role) = roles.register(param.index).or_else(|| {
                variables
                    .iter()
                    .find(|(_, parameter)| **parameter == param.index)
                    .and_then(|(variable, _)| roles.register(*variable))
            })
        {
            param.name = crate::render::vacant_name(role, names);
        }
    }
}

#[cfg(test)]
mod tests;
