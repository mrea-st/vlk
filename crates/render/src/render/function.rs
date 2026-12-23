mod declarations;
mod definitions;
mod layouts;
mod output;
mod prototypes;
mod register_names;
mod signature;
mod types;

use definitions::{debug_definitions, union_views};
pub use definitions::{element_size, structure_definition};
use register_names::{
    debug_register_names, entry_names, exception_providers, function_reservations, machine_names,
    name_incoming_bytes, name_segment_bases, project_names, resolve_logical_names,
    return_slot_provider, role_names, variable_reservations,
};
pub(crate) use signature::declaration;
use signature::{definition_heading, union_declaration, unused_signature};
use types::{
    StructureMembers, body_variable_types, capture_declaration, declared, declared_types,
    float_registers, local_element_types, local_floats, local_pointer_types, local_structures,
    machine_registers, plain_char_names, readonly_floats, register_element_types,
    register_pointer_types, scaled_locals, scaled_registers, signed_locals, structure_layouts,
    structure_members, type_machine_integers,
};

use super::{
    CType, Call, Ctx, Expr, FunctionIr, FunctionSymbols, FxHashMap, Locals, Node, Reference,
    Rendered, SegmentBase, SegmentBaseRead, Stmt, StmtKind, Symbols, abi, calls, expr, globals,
    naming, narrow_registers, render_expr, render_nodes, stack_bytes, stack_pointer, type_of,
    variables,
};
use vlk_prototypes::prototypes::headers::Platform;
// A reviewed function names this path.
use super::interface::Interface;
use super::lines::Body;
pub(super) use super::names::vacant_name;
use vlk_ir::ir::MachineInstruction;
use vlk_types::types::sanitize;
use vlk_types::types::unions::MemberIndex;

#[must_use]
pub fn render(
    ir: &FunctionIr,
    references: &[Reference],
    symbols: &Symbols,
    data_ranges: &[(u64, u64)],
) -> String {
    render_with_dependencies(ir, references, symbols, data_ranges).code
}

/// Print entry segment reads as external providers without choosing their values.
#[must_use]
pub fn render_with_dependencies(
    ir: &FunctionIr,
    references: &[Reference],
    symbols: &Symbols,
    data_ranges: &[(u64, u64)],
) -> Rendered {
    render_with_symbols(ir, references, &FunctionSymbols::new(symbols), data_ranges)
}

pub fn render_with_symbols(
    ir: &FunctionIr,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
) -> Rendered {
    let mut rendered = render_unannotated(ir, references, symbols, data_ranges);
    // The comments of calls printed as something else follow the function.
    for text in symbols.call_comments.values().flatten() {
        let comment = format!("/* {text} */");
        if !rendered.code.contains(&comment) {
            rendered.code.push_str(&comment);
            rendered.code.push('\n');
        }
    }
    rendered
}

fn render_unannotated(
    ir: &FunctionIr,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
) -> Rendered {
    vlk_base::timing::scope!("render/function::render_with_dependencies");
    if symbols.import_thunks.contains(&ir.addr) {
        let name = symbols
            .functions
            .get(&ir.addr)
            .map(String::as_str)
            .unwrap_or("function");
        let code = match symbols.library_prototypes.get(name).or_else(|| {
            vlk_prototypes::prototypes::of(
                name,
                symbols.target_format == Some(vlk_base::target::Format::MachO),
            )
        }) {
            Some(prototype) => {
                let declaration = super::support::prototype(name, prototype, symbols.target_format);
                super::prelude::combine(&format!(
                    "{}{}",
                    super::support::definitions(&declaration, Platform::of(symbols.target_format)),
                    super::prelude::section(&declaration)
                ))
            }
            None => String::new(),
        };
        return Rendered {
            code,
            segment_bases: Vec::new(),
            inline_functions: Vec::new(),
        };
    }
    if let Some(code) = super::forwarding::render(ir, symbols) {
        return Rendered {
            code: super::prelude::combine(&format!(
                "{}{code}",
                super::support::definitions(&code, Platform::of(symbols.target_format))
            )),
            segment_bases: Vec::new(),
            inline_functions: Vec::new(),
        };
    }
    let Some(merged) = super::structure::merge_exits::merged(ir) else {
        return prepare_function(ir, references, symbols).render(
            references,
            symbols,
            data_ranges,
            Variables::Split,
        );
    };
    // Either function is rendered twice, so each is structured only once.
    let original = prepare_function(ir, references, symbols);
    let original_code = original
        .render(references, symbols, data_ranges, Variables::Merged)
        .code;
    let mut candidate = prepare_function(&merged, references, symbols);
    candidate.merged = vlk_analysis::passes::step("render::structure::merge_exits", ir, &merged);
    let candidate_code = candidate
        .render(references, symbols, data_ranges, Variables::Merged)
        .code;
    let lines = candidate_code.lines().count();
    let gotos = candidate_code.matches("goto ").count();
    let original_lines = original_code.lines().count();
    let original_gotos = original_code.matches("goto ").count();
    if lines <= original_lines
        && gotos <= original_gotos
        && (lines < original_lines || gotos < original_gotos)
    {
        drop(original);
        candidate.render(references, symbols, data_ranges, Variables::Split)
    } else {
        drop(candidate);
        original.render(references, symbols, data_ranges, Variables::Split)
    }
}

#[derive(Clone, Copy)]
enum Variables {
    Merged,
    Split,
}

/// A function made ready to render: everything before its variables are
/// merged or split, for the folded function and for the copy-folding
/// candidate if there is one.
struct PreparedFunction {
    baseline: Prepared,
    candidate: Option<Prepared>,
    /// The rewrite that made the function prepared from the one analyzed, for the
    /// checker.
    merged: Option<vlk_analysis::passes::Step>,
}

fn prepare_function(
    ir: &FunctionIr,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
) -> PreparedFunction {
    let keeps_target = |ir: &FunctionIr, call: &vlk_ir::ir::Stmt| {
        super::virtual_calls::keeps_target(ir, call, symbols)
    };
    let prototypes = |ir: &FunctionIr| variables::prototypes(ir, symbols);
    let call_names = super::locals::call_names(symbols);
    let takes_list = |call: &vlk_ir::ir::Stmt| super::variadic::takes_list(call, symbols);
    let inputs = vlk_analysis::passes::printing::Inputs {
        format: symbols.target_format,
        name: symbols
            .original_or_printed_function_name(ir.addr)
            .map(String::as_str),
        keeps_target: &keeps_target,
        va_list: super::variadic::facts(ir, symbols, &takes_list),
        prototypes: &prototypes,
        variable_types: symbols
            .variable_types
            .iter()
            .filter(|((addr, _), _)| *addr == ir.addr)
            .map(|((_, index), ty)| (*index, ty.clone()))
            .collect(),
        call_names: &call_names,
    };
    let prepared = vlk_analysis::passes::printing::prepare(ir, &inputs);
    PreparedFunction {
        baseline: prepare(ir, prepared.baseline, references, symbols),
        candidate: prepared
            .candidate
            .map(|candidate| prepare(ir, candidate, references, symbols)),
        merged: None,
    }
}

impl PreparedFunction {
    fn render(
        &self,
        references: &[Reference],
        symbols: &FunctionSymbols<'_>,
        data_ranges: &[(u64, u64)],
        variables: Variables,
    ) -> Rendered {
        let baseline = self
            .baseline
            .render(references, symbols, data_ranges, variables);
        let (chosen, rendered) = match &self.candidate {
            None => (&self.baseline, baseline),
            Some(candidate) => {
                let rendered = candidate.render(references, symbols, data_ranges, variables);
                if super::cost::casts(&rendered.code) <= super::cost::casts(&baseline.code)
                    && rendered.code.lines().count() <= baseline.code.lines().count()
                    && rendered.code.matches("goto ").count()
                        <= baseline.code.matches("goto ").count()
                {
                    (candidate, rendered)
                } else {
                    (&self.baseline, baseline)
                }
            }
        };
        // The variables are split only for what is printed.
        if matches!(variables, Variables::Split) {
            vlk_analysis::passes::printed(
                chosen.folded.addr,
                self.merged.iter().chain(&chosen.steps),
            );
        }
        rendered
    }
}

struct Prepared {
    folded: FunctionIr,
    /// The variant of `folded` the structure was found for, when it is
    /// not `folded` itself.
    structured: Option<FunctionIr>,
    nodes: Vec<Node>,
    trimmed_calls: Vec<(vlk_ir::ir::Stmt, vlk_ir::ir::Stmt)>,
    block_addresses: rustc_hash::FxHashSet<u64>,
    locals: Locals,
    logical: Option<abi::Plan>,
    incoming: Option<stack_bytes::Plan>,
    float_entries: rustc_hash::FxHashSet<u16>,
    variadic: Option<super::variadic::Plan>,
    /// The rewrites that made `folded`, for the checker.
    steps: Vec<vlk_analysis::passes::Step>,
}

fn prepare(
    original: &FunctionIr,
    variant: vlk_analysis::passes::printing::Variant,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
) -> Prepared {
    let vlk_analysis::passes::printing::Variant {
        ir: mut folded,
        float_entries,
        plan,
        incoming,
        frame,
        steps,
    } = variant;
    let (mut nodes, structured) = super::structure::best_structure(&folded);
    let mut structured = match structured {
        std::borrow::Cow::Borrowed(_) => None,
        std::borrow::Cow::Owned(structured) => Some(structured),
    };
    naming::roles::name_parameters(&mut folded, symbols, &nodes);
    for param in &mut folded.params {
        if let Some(name) = symbols.variable_names.get(&(folded.addr, param.index)) {
            param.name = name.clone();
        }
    }
    stack_bytes::protect_parameter_names(&mut folded);
    if let Some(structured) = &mut structured {
        structured.params.clone_from(&folded.params);
        structured.stack_params.clone_from(&folded.stack_params);
    }
    let variadic = super::variadic::plan(&folded, symbols);
    let logical = plan.map(|plan| abi::Plan::named(plan, &folded, symbols));
    let interface = Interface::new(&folded, logical.as_ref());
    let incoming = incoming.map(stack_bytes::Plan::new);
    let ir = &folded;
    let structured_ir = structured.as_ref().unwrap_or(ir);
    let strings: FxHashMap<u64, &str> = references
        .iter()
        .filter_map(|reference| Some((reference.addr, reference.text.as_deref()?)))
        .collect();
    let trimmed_calls = super::calls::formats::trim(&mut nodes, ir, &strings);
    super::locals::fold_returns(ir, &mut nodes);
    let block_addresses = structured_ir
        .blocks
        .iter()
        .map(|block| block.start)
        .collect();
    let variable_types = vlk_analysis::analysis::variables::variable_types(
        ir,
        &narrow_registers(ir),
        interface.ret_type.precision(),
        vlk_analysis::analysis::variables::MixedAccess::Untyped,
    );
    let roles = naming::roles::infer_with_nodes(ir, symbols, &nodes);
    let mut locals =
        super::locals::stack_locals_with_roles(ir, &frame, &variable_types, symbols, &roles);
    locals.bind_register_tops(original);
    Prepared {
        nodes,
        trimmed_calls,
        block_addresses,
        locals,
        logical,
        incoming,
        float_entries,
        variadic,
        structured,
        folded,
        steps,
    }
}

impl Prepared {
    fn render(
        &self,
        references: &[Reference],
        symbols: &FunctionSymbols<'_>,
        data_ranges: &[(u64, u64)],
        variables: Variables,
    ) -> Rendered {
        let variadic = self.variadic.as_ref();
        let structured_ir = self.structured.as_ref().unwrap_or(&self.folded);
        let mut nodes = self.nodes.clone();
        let mut logical = self.logical.clone();
        let mut incoming = self.incoming.clone();
        let locals = self.locals.clone();
        let (mut split, split_locations) = match variables {
            Variables::Merged => (self.folded.clone(), None),
            Variables::Split => {
                match super::structure::lower::split_variables_before_copy_coalescing(
                    structured_ir,
                    &mut nodes,
                ) {
                    Some((split, locations)) => (split, Some(locations)),
                    None => (structured_ir.clone(), None),
                }
            }
        };
        let prototypes = variables::prototypes(&split, symbols);
        let placement = match variables {
            Variables::Merged => super::initializers::Placement::Assignments,
            Variables::Split => super::initializers::Placement::Scoped,
        };
        let returned = logical
            .as_ref()
            .map_or(&split.ret_type, abi::Plan::ret_type)
            .precision();
        let variable_types =
            vlk_analysis::passes::printed_variables::types(&mut split, &prototypes, returned);
        if let Some(locations) = split_locations {
            super::structure::lower::coalesce_render_variables(
                &mut split,
                &mut nodes,
                &locations,
                &variable_types,
            );
        }
        let ir = &split;
        let roles = naming::roles::infer_with_nodes(ir, symbols, &nodes);
        if let Some(logical) = &mut logical {
            resolve_logical_names(logical, ir, &locals, &variable_types);
        }
        let interface = Interface::new(ir, logical.as_ref());
        if let Some(incoming) = &mut incoming {
            name_incoming_bytes(incoming, ir, &interface, symbols, &locals, &variable_types);
        }
        render_with(
            ir,
            references,
            locals,
            symbols,
            data_ranges,
            EntryStorage {
                variadic,
                logical: logical.as_ref(),
                incoming: incoming.as_ref(),
                interface: &interface,
                float_entries: self.float_entries.clone(),
            },
            PreparedBody {
                nodes,
                trimmed_calls: self.trimmed_calls.clone(),
                roles,
                block_addresses: self.block_addresses.clone(),
                landing_pads: self.folded.landing_pads.clone(),
                placement,
            },
        )
    }
}

struct EntryStorage<'a> {
    variadic: Option<&'a super::variadic::Plan>,
    logical: Option<&'a abi::Plan>,
    incoming: Option<&'a stack_bytes::Plan>,
    interface: &'a Interface,
    float_entries: rustc_hash::FxHashSet<u16>,
}

struct PreparedBody {
    nodes: Vec<Node>,
    trimmed_calls: Vec<(vlk_ir::ir::Stmt, vlk_ir::ir::Stmt)>,
    block_addresses: rustc_hash::FxHashSet<u64>,
    landing_pads: Vec<(u64, Vec<(u64, u64)>)>,
    roles: naming::roles::Roles,
    placement: super::initializers::Placement,
}

fn render_with(
    ir: &FunctionIr,
    references: &[Reference],
    locals: Locals,
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
    entry: EntryStorage<'_>,
    body: PreparedBody,
) -> Rendered {
    let PreparedBody {
        mut nodes,
        trimmed_calls,
        roles,
        block_addresses,
        landing_pads,
        placement,
    } = body;
    let EntryStorage {
        variadic,
        logical,
        incoming,
        interface,
        float_entries,
    } = entry;
    let mut names = entry_names(ir, interface, incoming, logical);
    let parameter_variables = vlk_analysis::passes::parameters::parameter_variables(ir);
    for (variable, parameter) in &parameter_variables {
        if let Some(name) = names.get(parameter).copied() {
            names.insert(*variable, name);
        }
    }
    let wide_parameters: rustc_hash::FxHashSet<u16> = interface
        .params
        .iter()
        .filter(|param| !param.ty.is_narrow())
        .map(|param| param.index)
        .collect();
    let narrow_registers = narrow_registers(ir);
    let float_return = interface.ret_type.precision();
    let mut variable_types = body_variable_types(
        ir,
        interface,
        symbols,
        &narrow_registers,
        float_return,
        incoming,
        logical,
    );
    locals.type_char_reloads(ir, &mut variable_types);
    let (mut machine_reserved, variable_names) = variable_reservations(
        ir,
        interface,
        symbols,
        &names,
        &locals,
        &variable_types,
        logical,
    );
    // Any other machine register the body uses is a variable of its own;
    // Go keeps the running goroutine in r14.
    let (used_registers, written_registers) = machine_registers(ir);
    let readonly_floats = readonly_floats(ir, interface, &float_entries);
    let project_names = project_names(ir, symbols, &variable_types, &names, &mut machine_reserved);
    for (index, name) in &project_names {
        names.insert(*index, name);
    }
    let debug_names = debug_register_names(
        ir,
        interface,
        &variable_types,
        &names,
        &mut machine_reserved,
    );
    for (index, name) in &debug_names {
        names.insert(*index, name);
    }
    let role_names = role_names(&roles, &variable_types, &names, &mut machine_reserved);
    for (index, name) in &role_names {
        names.insert(*index, name);
    }
    let machine = machine_names(
        ir,
        symbols,
        &roles,
        used_registers,
        &names,
        &mut machine_reserved,
    );
    for (index, name) in &machine {
        names.insert(*index, name);
    }
    for (index, name) in &variable_names {
        names.entry(*index).or_insert(name);
    }
    type_machine_integers(
        ir,
        &machine,
        &written_registers,
        &narrow_registers,
        &mut variable_types,
    );
    variable_types.extend(
        symbols
            .variable_types
            .iter()
            .filter(|((addr, _), _)| *addr == ir.addr)
            .map(|((_, index), ty)| (*index, ty.clone())),
    );
    let original_word_types = variable_types
        .iter()
        .map(|(index, ty)| (*index, ty.clone()))
        .chain(
            interface
                .params
                .iter()
                .map(|param| (param.index, param.ty.clone())),
        )
        .collect::<FxHashMap<_, _>>();
    let go_groups =
        super::go_values::groups(ir, symbols, &mut variable_types, &mut machine_reserved);
    let vector_groups =
        super::vector_values::groups(ir, &mut variable_types, &mut machine_reserved);
    for group in &vector_groups {
        for (index, name) in &group.fields {
            names.insert(*index, name);
        }
    }
    for group in &go_groups {
        for (index, name, _) in &group.fields {
            names.insert(*index, name);
        }
    }
    // A field of a group is named as that field.
    let fields: rustc_hash::FxHashSet<u16> = vector_groups
        .iter()
        .flat_map(|group| group.fields.iter().map(|(index, _)| *index))
        .chain(
            go_groups
                .iter()
                .flat_map(|group| group.fields.iter().map(|(index, _, _)| *index)),
        )
        .collect();
    for (variable, parameter) in &parameter_variables {
        if !fields.contains(variable)
            && let Some(name) = names.get(parameter).copied()
        {
            names.insert(*variable, name);
        }
    }
    let mut declared_registers = declared_types(
        ir,
        interface,
        &variable_types,
        machine.iter().map(|(index, _)| *index),
    );
    for group in &go_groups {
        for (index, _, ty) in &group.fields {
            if let Some(ty) = declared(ty, false) {
                declared_registers.insert(*index, ty);
            }
        }
    }
    let floats = float_registers(ir, interface, &variable_types);
    let StructureMembers {
        members,
        member_views,
        array_members,
    } = structure_members(ir);
    let arrays = structure_layouts(ir);
    let scaled = scaled_registers(interface, &variable_types, &go_groups);
    let element_types = register_element_types(interface, &variable_types);
    let plain_chars = plain_char_names(ir, interface, &variable_types, &names, &locals);
    // With the names of every function and import slot, which the sets
    // made from these share with the whole binary.
    let shared_code = [&symbols.shared().functions, &symbols.shared().import_slots];
    let shared_all = [
        &symbols.shared().functions,
        &symbols.shared().import_slots,
        &symbols.reserved_names,
        &symbols.shared().data,
    ];
    let mut reserved = function_reservations(
        ir,
        interface,
        symbols,
        &names,
        &locals,
        &variable_types,
        logical,
    );
    let return_slot = return_slot_provider(ir, shared_all, &mut reserved);
    let segment_bases = name_segment_bases(
        ir,
        &names,
        shared_all,
        &mut reserved,
        &mut declared_registers,
    );
    for (_, index, _, snapshot) in &segment_bases {
        names.insert(*index, snapshot);
    }
    let mut call_reserved = super::names::Names::over(shared_all, reserved.iter().cloned());
    let mut call_outputs = calls::Outputs::new(ir, &machine, &mut call_reserved);
    for (from, to) in &trimmed_calls {
        call_outputs.same_call(from, to);
    }
    if !symbols.objc_selectors.is_empty() {
        call_outputs.find_selector_slots(ir);
    }
    if !call_outputs.temporary.is_empty() {
        reserved.push(call_outputs.temporary.clone());
    }
    reserved.extend(call_outputs.declarations.iter().cloned());
    let exception_providers = exception_providers(&mut call_reserved);
    for (index, expression, _) in &exception_providers {
        names.insert(*index, expression);
    }
    let mut value_bits = vlk_analysis::analysis::value_width::value_bits(ir);
    for index in &float_entries {
        value_bits.remove(index);
    }
    if let Some(logical) = logical {
        for capture in &logical.captures {
            if let Some(declared) = capture_declaration(interface, capture.register) {
                declared_registers.insert(capture.register, declared);
                value_bits.remove(&capture.register);
            }
        }
    }
    let caller_argument = locals.caller_argument;
    let results = super::results::count(ir, interface);
    let frame_origins = super::provenance::frame_origins(ir);
    let address_locals = super::provenance::address_locals(ir, &frame_origins);
    // Declared `uintptr_t`, they compute in the host's address width.
    for index in &address_locals {
        if let Some(declared) = declared_registers.get_mut(index)
            && !declared.param
            && declared.bits <= 32
        {
            declared.bits = 64;
            declared.signed = false;
        }
    }
    let mut ctx = Ctx {
        inline_functions: Default::default(),
        ir,
        interface,
        variadic,
        callee_signatures: ir.callee_signatures.clone(),
        go_word_types: go_groups
            .iter()
            .flat_map(|group| &group.fields)
            .filter_map(|(index, _, _)| {
                original_word_types
                    .get(index)
                    .map(|ty| (*index, ty.clone()))
            })
            .collect(),
        abi: logical,
        call_outputs,
        virtual_tables: super::virtual_calls::Tables::new(ir, symbols, &mut call_reserved),
        block_addresses,
        jump_provider: vacant_name("vlk_jump_target", &mut call_reserved),
        condition_provider: vacant_name("vlk_unknown_condition", &mut call_reserved),
        isa: ir.isa,
        results,
        void_return: interface.ret_type == CType::Void,
        float_return,
        readonly_floats,
        names,
        landing_pads: landing_pads.into_iter().collect(),
        strings: referenced_strings(references),
        places: locals.places,
        call_returns_used: Default::default(),
        fused: Default::default(),
        address_locals,
        frame_origins,
        frame_addresses: Vec::new(),
        local_widths: locals.widths,
        local_aggregates: super::aggregates::layouts(&locals.declarations),
        local_views: locals.views,
        local_pointer_types: local_pointer_types(&locals.declarations)
            .into_iter()
            .chain(
                interface
                    .stack_params
                    .iter()
                    .filter(|param| param.ty.is_pointer())
                    .map(|param| (param.name.clone(), param.ty.clone())),
            )
            .collect(),
        local_floats: local_floats(&locals.declarations)
            .into_iter()
            .chain(interface.stack_params.iter().filter_map(|param| {
                param
                    .ty
                    .precision()
                    .map(|precision| (param.name.clone(), precision))
            }))
            .collect(),
        signed_locals: signed_locals(&locals.declarations, ir),
        local_element_types: local_element_types(&locals.declarations, ir),
        local_structures: local_structures(&locals.declarations),
        local_scaled: scaled_locals(&locals.declarations),
        wide_parameters,
        parameter_variables,
        declared_bindings: incoming
            .iter()
            .map(|incoming| incoming.register())
            .chain(logical.iter().flat_map(|logical| logical.bound_registers()))
            .collect(),
        symbols,
        globals: {
            let mut globals = globals::Globals::new(symbols, shared_code, reserved);
            globals.add_types(ir, &arrays);
            globals.add_guids(references);
            globals
        },
        numbers: ir.numbers.clone(),
        data_ranges,
        members,
        member_views,
        index_constants: if array_members.is_empty() {
            FxHashMap::default()
        } else {
            vlk_analysis::analysis::index_constants(ir)
        },
        array_members,
        element_types,
        plain_chars,
        arrays,
        scaled_offsets: vlk_analysis::analysis::scales::address_register_scales(ir),
        narrow_registers,
        floats,
        scaled,
        returned: if results > 0 {
            declared(&CType::I64, false)
        } else {
            declared(&interface.ret_type, false)
        },
        declared: declared_registers,
        pointer_types: register_pointer_types(interface, &variable_types),
        return_pointer_type: (results == 0 && interface.ret_type.is_pointer())
            .then(|| interface.ret_type.clone()),
        return_type: interface.ret_type.to_string().trim_end().to_owned(),
        value_bits,
        read_once: Default::default(),
        exact_steps: vlk_analysis::analysis::counters::exact_steps(ir),
        transfer_values: super::transfers::single_use_loads(ir),
        extended_values: Default::default(),
        taken: Default::default(),
        memo: Default::default(),
    };
    super::go_values::bind_stack(&go_groups, &mut ctx);
    type_exception_registers(&mut ctx);
    if let Some(incoming) = incoming {
        bind_incoming_bytes(incoming, &mut ctx);
    }
    if let Some(provider) = &return_slot {
        super::locals::bind_return_slot(ir, provider, &mut ctx);
    }
    let mut output = output::Output {
        groups: super::go_values::definitions(&go_groups),
        ..Default::default()
    };
    let name = ir
        .name
        .clone()
        .unwrap_or_else(|| format!("sub_{:x}", ir.addr));
    output.comments = leading_comments(ir, references, &name, &ctx);
    let name = symbols.functions.get(&ir.addr).cloned().unwrap_or(name);
    output.structures = ir
        .structures
        .iter()
        .map(|structure| {
            let definition = structure_definition(
                structure,
                &ir.structures,
                vlk_arch::arch::pointer_bytes(ir.isa),
            );
            (structure.name.clone(), definition)
        })
        .collect();
    if uses_machine_instruction(ir, |instruction| {
        matches!(
            instruction,
            MachineInstruction::Cpuid
                | MachineInstruction::Xgetbv
                | MachineInstruction::Rdtsc
                | MachineInstruction::Rdtscp
                | MachineInstruction::ReadFlags
                | MachineInstruction::WriteFlags
        )
    }) {
        output.intrinsics = "#include <cpuid.h>\n\n#include <x86intrin.h>\n\n".to_owned();
    }
    if uses_machine_instruction(ir, |instruction| {
        matches!(instruction, MachineInstruction::Xgetbv)
    }) {
        output.attribute = "__attribute__((target(\"xsave\")))\n".to_owned();
    }
    output.heading = definition_heading(
        ir,
        interface,
        symbols,
        &name,
        results,
        logical,
        &mut call_reserved,
    );
    let decls = locals.declarations;
    ctx.extended_values = super::extended_values::join(ir, &mut nodes);
    for high in ctx.extended_values.values() {
        variable_types.insert(*high, CType::Named("long double".to_owned()));
    }
    // The body is rendered first so only slots it names get declared.
    let mut body = render_body(
        ir,
        &mut nodes,
        &mut ctx,
        &decls,
        &variable_types,
        &vector_groups,
    );
    let shared_call_values = ctx.call_outputs.shared_declaration(&mut body);
    // A function whose address the body takes is declared ahead of it,
    // with no type known for it.
    let own = sanitize(&name);
    let stack_name = vlk_ir::ir::reg_name(ir.isa, stack_pointer(ir.isa), 64);
    if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        super::frame_registers::drop_unused_adjustments(&mut body, &stack_name);
    }
    let mut lines = body;
    let body = lines.text();
    let mentions = variables::Mentions::new(&body);
    let code_names: rustc_hash::FxHashSet<&str> = code_names(&body).collect();
    let segment_bases: Vec<_> = segment_bases
        .iter()
        .filter(|(_, _, _, snapshot)| code_names.contains(snapshot.as_str()))
        .collect();
    let stack_provider = (!ctx.names.contains_key(&stack_pointer(ir.isa))
        && mentions.contains(&stack_name))
    .then(|| vacant_name("vlk_entry_stack_pointer", &mut call_reserved));
    output.prototypes = prototypes::callees(&prototypes::Input {
        ir,
        symbols,
        own: &own,
        mentions: &mentions,
        code_names: &code_names,
        taken: &ctx.taken.borrow(),
        call_returns_used: &ctx.call_returns_used.borrow(),
    });
    output.prototypes.push_str(&provider_prototypes(
        &Providers {
            stack: stack_provider.as_deref(),
            caller_argument: caller_argument.as_ref(),
            exceptions: &exception_providers,
            segment_bases: &segment_bases,
            return_slot: return_slot.as_deref(),
        },
        &ctx,
        &mentions,
        &code_names,
    ));
    output.tables = ctx.virtual_tables.declarations(&body);
    output.results = super::results::definitions(
        ir,
        results,
        |address| {
            let name = symbols.function_name(address);
            code_names.contains(name.as_str())
        },
        ctx.call_outputs
            .site_results()
            .filter(|count| body.contains(&super::results::type_name(*count))),
    );
    let declarations::Declarations {
        text: mut declarations,
        candidates,
    } = declarations::emit(declarations::Input {
        ctx: &ctx,
        mentions: &mentions,
        variadic,
        logical,
        incoming,
        stack_provider: stack_provider.as_deref(),
        stack_name: &stack_name,
        caller_argument: caller_argument.as_ref(),
        segment_bases: &segment_bases,
        machine: &machine,
        float_entries: &float_entries,
        shared_call_values: shared_call_values.as_deref(),
        go_groups: &go_groups,
        vector_groups: &vector_groups,
        variable_types: &variable_types,
        decls: &decls,
    });
    super::initializers::fold(
        &mut declarations,
        &mut lines,
        candidates.into_iter(),
        placement,
    );
    for group in &vector_groups {
        let declared = format!("struct vlk_vector {} = ", group.name);
        for line in &mut lines.lines {
            if let Some(value) = line.text.strip_prefix(&declared)
                && let Some(value) = value.strip_prefix("(struct vlk_vector)")
            {
                line.text = format!("{declared}{value}");
            }
        }
    }
    if !declarations.trim().is_empty() {
        output.declarations = declarations;
    }
    output.body = lines.text();
    output.drop_unused_structures();
    let (globals, accesses) = ctx.globals.finish(&body);
    output.globals = globals;
    output.declarations = accesses.written(&output.declarations);
    output.body = accesses.written(&output.body);
    output.debug_types = debug_definitions(ir, &output.text(), &ctx.arrays, symbols);
    output.lanes = super::vector_helpers::definitions(ir, &output.text());
    if names_x87_type(ir.isa, &output.text()) {
        output.type_check = X87_TYPE_CHECK.to_owned();
    }
    if vector_groups
        .iter()
        .any(|group| mentions.contains(&group.name))
    {
        output.machine.push_str(&super::prelude::section(
            super::vector_helpers::VALUE_DEFINITION,
        ));
    }
    if ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::ExceptionReturn))
    {
        output.machine.push_str(&super::prelude::section(
            super::machine::EXCEPTION_RETURN_DEFINITION,
        ));
    }
    if uses_machine_instruction(ir, |instruction| {
        matches!(instruction, MachineInstruction::ArmPacGeneric)
    }) {
        output
            .machine
            .push_str(&super::prelude::section(super::machine::PACGA_DEFINITION));
    }
    output.conversions =
        super::prelude::section(&super::float_conversions::definitions(ir, &output.text()));
    let out = output.text();
    let support = super::support::definitions(&out, Platform::of(symbols.target_format));
    let variable_arguments = if variadic.is_some() {
        super::prelude::section("#include <stdarg.h>\n")
    } else {
        String::new()
    };
    let mut code = super::prelude::combine_owned(format!("{variable_arguments}{support}{out}"));
    if symbols.addresses {
        code = super::lines::with_addresses(&code, &lines);
    }
    Rendered {
        inline_functions: ctx.inline_functions.take(),
        code,
        segment_bases: segment_bases
            .into_iter()
            .map(|(segment, _, provider, _)| SegmentBaseRead {
                segment: *segment,
                provider: provider.clone(),
            })
            .collect(),
    }
}

/// The text of each referenced string that is not reached through a
/// pointer, by address.
fn referenced_strings(references: &[Reference]) -> FxHashMap<u64, String> {
    references
        .iter()
        .filter(|reference| reference.pointer.is_none())
        .filter_map(|reference| reference.text.clone().map(|text| (reference.addr, text)))
        .collect()
}

fn type_exception_registers(ctx: &mut Ctx<'_>) {
    for index in [vlk_ir::ir::EXCEPTION, vlk_ir::ir::SELECTOR] {
        ctx.pointer_types.remove(&index);
        ctx.element_types.remove(&index);
        ctx.floats.remove(&index);
        ctx.declared
            .insert(index, declared(&CType::U64, false).expect("an integer"));
    }
}

fn bind_incoming_bytes(incoming: &stack_bytes::Plan, ctx: &mut Ctx<'_>) {
    ctx.pointer_types.insert(
        incoming.register(),
        CType::pointer_to(CType::Named("unsigned char".to_owned())),
    );
    for &(offset, width) in &incoming.incoming.accesses {
        let address = incoming.address(offset);
        let text = render_expr(&address, ctx);
        let Some(key) = super::places::key(&address, stack_pointer(ctx.isa)) else {
            continue;
        };
        ctx.places.at(key).parts.push(super::places::Part {
            width,
            address: text,
            read: None,
        });
    }
}

/// The comments ahead of the definition: its name and address, each
/// reference, and the fields seen through each pointer read as a structure.
fn leading_comments(
    ir: &FunctionIr,
    references: &[Reference],
    name: &str,
    ctx: &Ctx<'_>,
) -> String {
    let mut out = format!("/* vlk pseudo-C: {name} @ 0x{:x} */\n", ir.addr);
    for reference in references {
        out.push_str(&format!(
            "/* ref: {} */\n",
            reference.describe().replace("*/", "* /")
        ));
    }
    // A pointer read as one scalar is no structure, and one to a structure
    // the debug info names, or the result address to the object the body
    // returns, needs no note of its fields.
    for (access, line) in ir
        .accesses
        .iter()
        .zip(ir.access_lines_named(&ctx.interface.params))
    {
        if naming::element_pointer(&Expr::reg(access.register, 64), ctx).is_none()
            && !ctx.element_types.get(&access.register).is_some_and(
                |target| matches!(target, CType::Named(name) if name.starts_with("struct ")),
            )
            && !(ctx
                .abi
                .is_some_and(|abi| abi.result.as_ref().is_some_and(|result| result.indirect))
                && ir.convention.indirect_result() == Some(access.register))
        {
            out.push_str(&format!("/* struct: {line} */\n"));
        }
    }
    out
}

fn uses_machine_instruction(
    ir: &FunctionIr,
    wanted: impl Fn(&vlk_ir::ir::MachineInstruction) -> bool,
) -> bool {
    ir.blocks.iter().flat_map(|block| &block.stmts).any(
        |stmt| matches!(&stmt.kind, StmtKind::Machine { instruction, .. } if wanted(instruction)),
    )
}

/// The external functions and objects that stand for machine state the
/// body reads without defining it.
struct Providers<'a> {
    stack: Option<&'a str>,
    caller_argument: Option<&'a super::locals::CallerArgument>,
    exceptions: &'a [(u16, String, String)],
    segment_bases: &'a [&'a (SegmentBase, u16, String, String)],
    return_slot: Option<&'a str>,
}

fn provider_prototypes(
    providers: &Providers<'_>,
    ctx: &Ctx<'_>,
    mentions: &variables::Mentions<'_>,
    code_names: &rustc_hash::FxHashSet<&str>,
) -> String {
    let mut prototypes = String::new();
    if let Some(provider) = providers.stack {
        prototypes.push_str(&format!(
            "uint64_t {provider}(void); /* target entry stack pointer */\n"
        ));
    }
    if let Some(argument) = providers.caller_argument
        && mentions.contains(&argument.name)
    {
        prototypes.push_str(&format!(
            "extern uint8_t *{}; /* entry stack offset: 0x{:x} */\n",
            argument.provider, argument.offset
        ));
    }
    for (_, _, provider) in providers.exceptions {
        if code_names.contains(provider.as_str()) {
            prototypes.push_str(&format!("uint64_t {provider}(void);\n"));
        }
    }
    let provider = &ctx.call_outputs.dynamic_target;
    if !provider.is_empty() && code_names.contains(provider.as_str()) {
        prototypes.push_str(&format!("uint64_t {provider}(void);\n"));
    }
    if code_names.contains(ctx.jump_provider.as_str()) {
        prototypes.push_str(&format!("uint64_t {}(uint64_t);\n", ctx.jump_provider));
    }
    if code_names.contains(ctx.condition_provider.as_str()) {
        prototypes.push_str(&format!(
            "int {}(const char *condition);\n",
            ctx.condition_provider
        ));
    }
    for (_, _, provider, _) in providers.segment_bases {
        prototypes.push_str(&format!("uint64_t {provider}(void);\n"));
    }
    if let Some(provider) = providers
        .return_slot
        .filter(|provider| code_names.contains(provider))
    {
        prototypes.push_str(&format!(
            "uint64_t *{provider}(void); /* target frame's return-address slot */\n"
        ));
    }
    prototypes
}

fn render_body(
    ir: &FunctionIr,
    nodes: &mut Vec<Node>,
    ctx: &mut Ctx<'_>,
    decls: &[super::locals::Local],
    variable_types: &std::collections::BTreeMap<u16, CType>,
    vector_groups: &[super::vector_values::Group],
) -> Body {
    if let Some(text) = super::string_functions::render(nodes, ctx) {
        let mut body = Body::default();
        body.statement(0, &text, only_return(ir));
        return body;
    }
    let mut body = Body::default();
    // A function that returns nothing needs no return at its end, unless a
    // label stands before it or `va_end` goes with it.
    if ctx.void_return
        && ctx.variadic.is_none()
        && matches!(
            nodes.last(),
            Some(Node::Stmt(Stmt {
                kind: StmtKind::Ret { .. },
                ..
            }))
        )
        && !matches!(nodes.iter().rev().nth(1), Some(Node::Label(_)))
    {
        nodes.pop();
    }
    ctx.read_once = calls::read_once(nodes);
    {
        let _kept = ctx.memo.keep();
        render_nodes(nodes, 1, &mut body, ctx);
    }
    let mut folded = nodes.clone();
    if super::locals::fold_values(ir, &mut folded, ctx) {
        let original_functions = ctx.inline_functions.take();
        let mut candidate = Body::default();
        ctx.read_once = calls::read_once(&folded);
        {
            let _kept = ctx.memo.keep();
            render_nodes(&folded, 1, &mut candidate, ctx);
        }
        if candidate.casts() <= body.casts()
            && candidate.lines.len() <= body.lines.len()
            && candidate.gotos() <= body.gotos()
        {
            body = candidate;
        } else {
            ctx.inline_functions.replace(original_functions);
            ctx.read_once = calls::read_once(nodes);
        }
    }
    super::initializers::drop_unused_constants(
        &mut body,
        decls
            .iter()
            .filter(|local| local.size == 0 && local.fields.is_empty() && local.views.is_empty())
            .map(|local| local.name.clone())
            .chain(variable_types.iter().filter_map(|(index, ty)| {
                if ty.integer().is_none() && !ty.is_pointer() || ty.is_volatile() {
                    return None;
                }
                Some(ctx.register(*index, 64))
            })),
    );
    super::vector_values::whole_writes(&mut body, vector_groups);
    body
}

/// The instruction every path of the function returns by.
fn only_return(ir: &FunctionIr) -> Option<u64> {
    let mut returns = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(&stmt.kind, StmtKind::Ret { .. }))
        .map(Stmt::origin);
    let first = returns.next()??;
    returns.all(|at| at == Some(first)).then_some(first)
}

pub fn code_mentions(text: &str, name: &str) -> bool {
    text.contains(name) && code_names(text).any(|identifier| identifier == name)
}

pub(super) fn code_names(text: &str) -> impl Iterator<Item = &str> {
    let bytes = text.as_bytes();
    let mut at = 0;
    let mut member = false;
    std::iter::from_fn(move || {
        while at < bytes.len() {
            if bytes[at..].starts_with(b"//") {
                while at < bytes.len() && bytes[at] != b'\n' {
                    at += 1;
                }
            } else if bytes[at..].starts_with(b"/*") {
                at += 2;
                while at < bytes.len() && !bytes[at..].starts_with(b"*/") {
                    at += 1;
                }
                at = (at + 2).min(bytes.len());
            } else if matches!(bytes[at], b'\'' | b'"') {
                member = false;
                let quote = bytes[at];
                at += 1;
                while at < bytes.len() {
                    let next = bytes[at];
                    at += 1;
                    if next == b'\\' {
                        at = (at + 1).min(bytes.len());
                    } else if next == quote {
                        break;
                    }
                }
            } else if bytes[at..].starts_with(b"->") {
                member = true;
                at += 2;
            } else if bytes[at].is_ascii_alphabetic() || bytes[at] == b'_' {
                let start = at;
                while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                    at += 1;
                }
                let is_member = member;
                member = false;
                if !is_member {
                    return Some(&text[start..at]);
                }
            } else {
                if !bytes[at].is_ascii_whitespace() {
                    member = bytes[at] == b'.';
                }
                at += 1;
            }
        }
        None
    })
}

/// Elsewhere `long double` is another type, and the code would compute
/// something else without a word.
const X87_TYPE_CHECK: &str = "#if __LDBL_MANT_DIG__ != 64\n#error \"this code needs the 80-bit long double of x86: compile it for x86, not for Microsoft's compiler\"\n#endif\n\n";

/// Whether `code`, printed for a target whose `long double` is the x87 format,
/// uses that type.
pub(super) fn names_x87_type(isa: vlk_base::target::Isa, code: &str) -> bool {
    use vlk_base::target::Isa;
    matches!(isa, Isa::I386 | Isa::X86_64)
        && code_names(code)
            .zip(code_names(code).skip(1))
            .any(|(first, second)| {
                // `(long)(double)x` has both words too.
                let apart = second.as_ptr() as usize - first.as_ptr() as usize;
                (first, second) == ("long", "double") && apart == "long ".len()
            })
}
