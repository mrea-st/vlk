pub(super) mod declarations;
mod definitions;
mod layouts;
mod output;
mod prototypes;
mod register_names;
mod signature;
mod types;

use super::expr::Scales;
use super::host_addresses::{Addresses, Slot};
use super::names::Names;
use super::unit::{Definition, Unit, Variable};
use super::written::{Annotated, Written};
use definitions::{debug_definitions, union_views};
pub use definitions::{element_size, structure_definition};
use register_names::{
    ReceivedValue, SegmentValue, add_types, debug_register_names, entry_names, exception_providers,
    given_names, machine_names, name_segment_bases, project_names, return_slot_provider,
    role_names, variable_reservations,
};
pub(crate) use signature::declaration;
use signature::{definition_heading, union_declaration};
pub(super) use types::scales;
use types::{
    StructureMembers, capture_declaration, declare_types, declared, machine_registers,
    readonly_floats, structure_layouts, structure_members, type_machine_integers, typed_registers,
};
use vlk_arch::arch::RegisterIndex;

use super::interface::Interface;
use super::lines::Body;
pub(super) use super::names::vacant_name;
use super::{
    CType, Ctx, EntryRead, EntryState, Expr, FunctionIr, FunctionSymbols, FxHashMap, Locals, Node,
    Reference, Rendered, Stmt, StmtKind, Symbols, abi, calls, expr, globals, naming,
    registers_read_narrow, render_nodes, stack_bytes, stack_pointer, type_of, variables,
};
use rustc_hash::FxHashSet;
use std::cell::OnceCell;
use std::time::Instant;
use vlk_base::deadline::passed;
use vlk_base::error::Result;
use vlk_ir::ir::MachineInstruction;
use vlk_ir::ir::cfg::Liveness;
use vlk_prototypes::prototypes::headers::Platform;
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
    render_with_symbols(
        ir,
        references,
        &FunctionSymbols::new(symbols),
        data_ranges,
        None,
    )
    .expect("no deadline to pass")
    .rendered()
}

pub fn render_with_symbols(
    ir: &FunctionIr,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
    deadline: Option<Instant>,
) -> Result<Unit> {
    render_owned(ir.clone(), references, symbols, data_ranges, deadline)
}

/// [`render_with_symbols`] for a function nothing else reads, which it is printed from.
pub fn render_owned(
    ir: FunctionIr,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
    deadline: Option<Instant>,
) -> Result<Unit> {
    let mut unit = render_typed(ir, references, symbols, data_ranges, deadline)?;
    // The comments of calls printed as something else follow the function.
    for (call, comments) in &symbols.call_comments {
        if unit.commented.contains(call) {
            continue;
        }
        for text in comments {
            unit.after.push_str(&format!("/* {text} */\n"));
        }
    }
    Ok(unit)
}

/// The function with the types a project gives its variables. That the code has no variable for
/// one is known once it is printed, and then it is printed without that type.
fn render_typed(
    ir: FunctionIr,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
    deadline: Option<Instant>,
) -> Result<Unit> {
    let typed = symbols.written.iter().filter(|given| given.ty.is_some());
    let mut typed: Vec<usize> = typed.map(|given| given.number).collect();
    typed.retain(|number| !symbols.untyped.contains(number));
    if typed.is_empty() {
        return render_unannotated(ir, references, symbols, data_ranges, deadline);
    }
    let unit = render_unannotated(ir.clone(), references, symbols, data_ranges, deadline)?;
    typed.retain(|number| unit.unprinted.contains(number));
    if typed.is_empty() {
        return Ok(unit);
    }
    let mut symbols = symbols.clone();
    symbols.untyped.extend(typed);
    render_typed(ir, references, &symbols, data_ranges, deadline)
}

fn render_unannotated(
    ir: FunctionIr,
    references: &[Reference],
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
    deadline: Option<Instant>,
) -> Result<Unit> {
    vlk_base::timing::scope!("render/function::render_with_dependencies");
    let platform = Platform::of(symbols.target_format);
    if symbols.import_thunks.contains(&ir.addr) {
        let name = symbols
            .functions
            .get(&ir.addr)
            .map(String::as_str)
            .unwrap_or("function");
        let definitions = symbols
            .library_prototype(name)
            .map(|prototype| super::support::prototype(name, prototype, symbols.target_format));
        vlk_analysis::observer::printed(ir.addr, []);
        return Ok(Unit::new(
            definitions.into_iter().collect(),
            String::new(),
            platform,
        ));
    }
    if let Some((definitions, code)) = super::forwarding::render(&ir, symbols) {
        vlk_analysis::observer::printed(ir.addr, []);
        return Ok(Unit::new(definitions, code, platform));
    }
    let merged = super::structure::merge_exits::merged(&ir);
    // The rewrite that made the function printed from the one analyzed, for the checker.
    let merging = merged.as_ref().and_then(|merged| {
        vlk_analysis::observer::step("render::structure::merge_exits", &ir, merged)
    });
    let mut ir = merged.unwrap_or(ir);
    naming::roles::yield_to_data(&mut ir, symbols);
    passed(deadline)?;
    let (addr, isa) = (ir.addr, ir.isa);
    let keeps_target =
        |_: &FunctionIr, call: &vlk_ir::ir::Stmt| super::virtual_calls::keeps_target(call, symbols);
    let prototypes = |ir: &FunctionIr| variables::prototypes(ir, symbols);
    let call_names = super::locals::call_names(isa, symbols);
    let takes_list = |call: &vlk_ir::ir::Stmt| super::variadic::takes_list(call, isa, symbols);
    let inputs = vlk_analysis::passes::printing::Inputs {
        format: symbols.target_format,
        name: symbols
            .original_or_printed_function_name(addr)
            .map(String::as_str),
        keeps_target: &keeps_target,
        va_list: super::variadic::facts(&ir, symbols, &takes_list),
        prototypes: &prototypes,
        variable_types: symbols
            .variable_types
            .iter()
            .filter(|((of, _), _)| *of == addr)
            .map(|((_, index), ty)| (*index, ty.clone()))
            .collect(),
        call_names: &call_names,
    };
    let variants = vlk_analysis::passes::printing::prepare(ir, &inputs);
    let print = |variant| -> Result<_> {
        let prepared = prepare(variant, references, symbols, deadline)?;
        passed(deadline)?;
        Ok(prepared.render(references, symbols, data_ranges))
    };
    let baseline = print(variants.baseline)?;
    let candidate = variants
        .candidate
        .map(print)
        .transpose()?
        .filter(|(candidate, _)| candidate.cost().within(baseline.0.cost()));
    let (rendered, steps) = candidate.unwrap_or(baseline);
    vlk_analysis::observer::printed(addr, merging.iter().chain(&steps));
    Ok(rendered)
}

/// A variant of a function made ready to render: everything before its variables are
/// merged or split.
struct Prepared<'a> {
    folded: FunctionIr,
    /// The variant of `folded` the structure was found for, when it is
    /// not `folded` itself.
    structured: Option<FunctionIr>,
    nodes: Vec<Node>,
    block_addresses: rustc_hash::FxHashSet<u64>,
    locals: Locals,
    logical: Option<abi::Plan>,
    incoming: Option<stack_bytes::Plan>,
    float_entries: rustc_hash::FxHashSet<RegisterIndex>,
    variadic: Option<super::variadic::Plan>,
    /// The names in use before the variables have any.
    names: Names<'a>,
    /// The rewrites that made `folded`, for the checker.
    steps: Vec<vlk_analysis::observer::Step>,
}

fn prepare<'a>(
    variant: vlk_analysis::passes::printing::Variant,
    references: &[Reference],
    symbols: &'a FunctionSymbols<'_>,
    deadline: Option<Instant>,
) -> Result<Prepared<'a>> {
    let vlk_analysis::passes::printing::Variant {
        ir: mut folded,
        float_entries,
        mut plan,
        incoming,
        frame,
        types,
        steps,
    } = variant;
    let (mut nodes, structured) = super::structure::best_structure(&folded, deadline)?;
    let mut structured = match structured {
        std::borrow::Cow::Borrowed(_) => None,
        std::borrow::Cow::Owned(structured) => Some(structured),
    };
    let returned = plan
        .as_ref()
        .map_or(&folded.declaration.ret_type, |plan| &plan.ret)
        .held(folded.isa, folded.float_abi)
        .precision();
    let variable_types = types.unwrap_or_else(|| {
        vlk_analysis::types::variables::variable_types(
            &folded,
            &registers_read_narrow(&folded),
            returned,
            vlk_analysis::types::variables::MixedAccess::Untyped,
        )
    });
    // Those of the function itself, which may return another type than the plan has it return.
    let own_types = (returned == folded.held_result()).then_some(&variable_types);
    let mut names = naming::roles::reserved(&folded, symbols);
    naming::roles::name_parameters(&mut folded, symbols, &nodes, own_types, &mut names);
    for param in &mut folded.declaration.params {
        if let Some(name) = symbols.variable_names.get(&(folded.addr, param.index)) {
            param.name = name.clone();
            names.insert(name.clone());
        }
    }
    stack_bytes::protect_parameter_names(&mut folded, &mut names);
    if let Some(structured) = &mut structured {
        structured
            .declaration
            .params
            .clone_from(&folded.declaration.params);
        structured
            .declaration
            .stack_params
            .clone_from(&folded.declaration.stack_params);
    }
    let ir = &folded;
    let structured_ir = structured.as_ref().unwrap_or(ir);
    let strings: FxHashMap<u64, &str> = references
        .iter()
        .filter_map(|reference| Some((reference.addr, reference.text.as_deref()?)))
        .collect();
    super::calls::formats::trim(&mut nodes, ir, &strings);
    super::locals::fold_returns(ir, &mut nodes, own_types);
    let block_addresses = structured_ir
        .code
        .blocks
        .iter()
        .map(|block| block.start)
        .collect();
    if let Some(plan) = &mut plan {
        let mut taken = Names::default();
        taken.extend(super::locals::usual_names(&frame));
        taken.add_types(
            variable_types
                .values()
                .chain(ir.frame.debug_locals.iter().map(|local| &local.ty))
                .chain(ir.types.members.iter().map(|member| &member.ty))
                .chain(plan.params.iter().map(|(_, ty)| ty))
                .chain(plan.result.iter().map(|result| &result.ty))
                .chain(std::iter::once(&plan.ret)),
        );
        abi::name_parameters(plan, ir, &mut taken);
        names.extend(plan.params.iter().map(|(name, _)| name.clone()));
    }
    let roles = naming::roles::infer_with_nodes(ir, symbols, &nodes, own_types);
    let locals = super::locals::stack_locals_with_roles(
        ir,
        &frame,
        &variable_types,
        symbols,
        &roles,
        &mut names,
    );
    let logical = plan.map(|plan| abi::Plan::named(plan, ir, symbols, &mut names));
    let variadic = super::variadic::plan(ir, &mut names);
    let incoming = incoming.map(|incoming| stack_bytes::Plan::new(incoming, &mut names));
    for ir in [&mut folded].into_iter().chain(&mut structured) {
        ir.code.blocks.forget();
    }
    Ok(Prepared {
        nodes,
        block_addresses,
        locals,
        logical,
        incoming,
        float_entries,
        variadic,
        names,
        structured,
        folded,
        steps,
    })
}

impl Prepared<'_> {
    /// The printed function, and the rewrites that made what it was printed from.
    fn render(
        self,
        references: &[Reference],
        symbols: &FunctionSymbols<'_>,
        data_ranges: &[(u64, u64)],
    ) -> (Unit, Vec<vlk_analysis::observer::Step>) {
        let Self {
            folded,
            structured,
            mut nodes,
            block_addresses,
            locals,
            logical,
            incoming,
            float_entries,
            variadic,
            names,
            steps,
        } = self;
        let logical = logical.as_ref();
        let landing_pads = folded.code.landing_pads.clone();
        let structured = structured.unwrap_or(folded);
        let mut writes = (symbols.addresses || !symbols.written.is_empty()).then(Vec::new);
        let (mut split, split_locations) =
            match super::structure::lower::split_variables_before_copy_coalescing(
                &structured,
                &mut nodes,
                &mut writes,
            ) {
                Some((split, locations)) => {
                    drop(structured);
                    (split, Some(locations))
                }
                None => {
                    if let Some(writes) = &mut writes {
                        *writes = super::structure::lower::unsplit(&structured);
                    }
                    (structured, None)
                }
            };
        let prototypes = variables::prototypes(&split, symbols);
        let returned = logical
            .map_or(&split.declaration.ret_type, abi::Plan::ret_type)
            .held(split.isa, split.float_abi)
            .precision();
        let mut variable_types =
            vlk_analysis::passes::printed_variables::types(&mut split, &prototypes, returned);
        // A variable the declarations set is no copy of one the body sets.
        let declared = logical
            .iter()
            .flat_map(|plan| plan.declared.iter().copied())
            .chain(incoming.iter().map(stack_bytes::Plan::register));
        for register in declared {
            variable_types.remove(&register);
        }
        let split_from_nodes = split_locations.is_some();
        if let Some(locations) = split_locations {
            let coalesced = super::structure::lower::coalesce_render_variables(
                &mut split,
                &mut nodes,
                &locations,
                &variable_types,
                &mut writes,
            );
            // A variable may be read where only another part of it was set.
            super::structure::drop_unread_constants(&mut nodes, |variable| {
                variable_types
                    .get(&variable)
                    .is_some_and(CType::is_volatile)
            });
            if coalesced {
                variable_types = vlk_analysis::types::variables::variable_types(
                    &split,
                    &registers_read_narrow(&split),
                    returned,
                    vlk_analysis::types::variables::MixedAccess::Bytes,
                );
            }
        }
        if let Some(plan) = logical {
            for register in plan.outside_objects(&split) {
                variable_types.insert(register, CType::Named("uintptr_t".to_owned()));
            }
        }
        split.code.blocks.keep_nothing();
        let ir = &split;
        let printed = (!split_from_nodes).then(|| super::structure::lower::printed(ir, &nodes));
        let roles = naming::roles::infer_with_nodes(ir, symbols, &nodes, None);
        let interface = Interface::new(ir, logical);
        let unit = render_with(
            ir,
            references,
            locals,
            symbols,
            data_ranges,
            EntryStorage {
                variadic: variadic.as_ref(),
                logical,
                incoming: incoming.as_ref(),
                interface: &interface,
                float_entries,
            },
            PreparedBody {
                nodes,
                printed,
                variable_types,
                roles,
                names,
                block_addresses,
                landing_pads,
                written: writes.map(Written::new),
            },
        );
        (unit, steps)
    }
}

struct EntryStorage<'a> {
    variadic: Option<&'a super::variadic::Plan>,
    logical: Option<&'a abi::Plan>,
    incoming: Option<&'a stack_bytes::Plan>,
    interface: &'a Interface,
    float_entries: rustc_hash::FxHashSet<RegisterIndex>,
}

struct PreparedBody<'a> {
    nodes: Vec<Node>,
    /// The nodes as blocks, where the function rendered was not made from them.
    printed: Option<FunctionIr>,
    variable_types: std::collections::BTreeMap<RegisterIndex, CType>,
    block_addresses: rustc_hash::FxHashSet<u64>,
    landing_pads: Vec<(u64, Vec<(u64, u64)>)>,
    roles: naming::roles::Roles,
    names: Names<'a>,
    /// What the writes of variables are of, where it is asked for.
    written: Option<Written>,
}

fn render_with(
    ir: &FunctionIr,
    references: &[Reference],
    mut locals: Locals,
    symbols: &FunctionSymbols<'_>,
    data_ranges: &[(u64, u64)],
    entry: EntryStorage<'_>,
    body: PreparedBody<'_>,
) -> Unit {
    let PreparedBody {
        mut nodes,
        printed,
        mut variable_types,
        roles,
        names: mut taken,
        block_addresses,
        landing_pads,
        written,
    } = body;
    let EntryStorage {
        variadic,
        logical,
        incoming,
        interface,
        float_entries,
    } = entry;
    let mut names = entry_names(ir, interface, incoming);
    let parameter_variables = vlk_analysis::passes::parameters::parameter_variables(ir);
    for (variable, parameter) in &parameter_variables {
        if let Some(name) = names.get(parameter).copied() {
            names.insert(*variable, name);
        }
    }
    let registers_read_narrow = registers_read_narrow(ir);
    let params = &ir.declaration.params;
    let is_parameter = |index: &RegisterIndex| params.iter().any(|param| param.index == *index);
    // Any other machine register the body uses is a variable of its own;
    // Go keeps the running goroutine in r14.
    let (used_registers, written_registers) = machine_registers(ir);
    let mut annotated = Annotated::new(ir, symbols, written.as_ref(), |variable| {
        !is_parameter(&variable)
            && (variable_types.contains_key(&variable) || used_registers.contains(&variable))
    });
    let mut value_bits = vlk_analysis::types::value_width::value_bits(ir);
    annotated.check(
        &variable_types,
        &value_bits,
        vlk_arch::arch::pointer_bytes(ir.isa),
    );
    declare_types(
        ir,
        interface,
        &annotated,
        incoming,
        logical,
        &mut variable_types,
    );
    locals.type_char_reloads(ir, &mut variable_types);
    add_types(&mut taken, interface, &variable_types, &locals);
    let (variable_names, stack_name) = variable_reservations(ir, &variable_types, &mut taken);
    let readonly_floats = readonly_floats(ir, interface, &float_entries);
    let project_names = project_names(&annotated, &variable_types, &names, &mut taken);
    for (index, name) in &project_names {
        names.insert(*index, name);
    }
    let debug_names = debug_register_names(ir, interface, &variable_types, &names, &mut taken);
    for (index, name) in &debug_names {
        names.insert(*index, name);
    }
    let role_names = role_names(&roles, &variable_types, &names, &mut taken);
    for (index, name) in &role_names {
        names.insert(*index, name);
    }
    let machine = machine_names(ir, &annotated, &roles, used_registers, &names, &mut taken);
    for (index, name) in &machine {
        names.insert(*index, name);
    }
    for (index, name) in &variable_names {
        names.entry(*index).or_insert(name);
    }
    let sp = stack_pointer(ir.isa);
    let entry_stack_pointer = !names.contains_key(&sp);
    if entry_stack_pointer && stack_name != vlk_ir::ir::reg_name(ir.isa, sp, 64) {
        names.insert(sp, &stack_name);
    }
    type_machine_integers(
        ir,
        &machine,
        &written_registers,
        &registers_read_narrow,
        &mut variable_types,
    );
    let general = vlk_arch::arch::integer_registers(ir.isa);
    let on_entry: Vec<RegisterIndex> = (machine.iter().map(|(index, _)| *index))
        .filter(|index| general.contains(index) && !written_registers.contains(index))
        .filter(|index| ir.declaration.convention.goroutine() != Some(*index))
        .collect();
    variable_types.extend(vlk_analysis::types::variables::entry_types(
        ir,
        &registers_read_narrow,
        &on_entry,
    ));
    variable_types.extend(annotated.types.clone());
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
    // A value in several registers has the name of the first where that is no parameter.
    let given: FxHashMap<RegisterIndex, String> = (annotated.names.keys())
        .filter(|index| !is_parameter(index))
        .filter_map(|index| Some((*index, (*names.get(index)?).to_owned())))
        .collect();
    let go_groups = super::go_values::groups(ir, symbols, &given, &mut variable_types, &mut taken);
    let vector_groups = super::vector_values::groups(ir, &given, &mut variable_types, &mut taken);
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
    let fields: rustc_hash::FxHashSet<RegisterIndex> = vector_groups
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
    let mut registers = typed_registers(
        ir,
        interface,
        &variable_types,
        machine.iter().map(|(index, _)| *index),
        &go_groups,
    );
    for param in &interface.params {
        if ir.widened(param) && readonly_floats.contains_key(&param.index) {
            registers.at(param.index).single = Some(param.name.clone());
        }
    }
    for (index, constant) in readonly_floats {
        registers.at(index).constant = Some(constant);
    }
    let held = symbols.held.iter().filter(|((of, _), _)| *of == ir.addr);
    for (index, held) in held.map(|((_, index), held)| (index, held)) {
        registers.at(*index).held = Some(held.clone());
    }
    for (index, held) in &annotated.held {
        registers.at(*index).held = Some(held.clone());
    }
    for (variable, parameter) in parameter_variables {
        let held = registers.at(parameter).held.clone();
        let single = registers.at(parameter).single.clone();
        let known = registers.at(variable);
        known.parameter = Some(parameter);
        known.held = held.or(known.held.take());
        known.single = single.or(known.single.take());
    }
    for (index, _, _) in go_groups.iter().flat_map(|group| &group.fields) {
        registers.at(*index).go_word = original_word_types.get(index).cloned();
    }
    // Writing the low half of a parameter wider than that is a real truncation.
    for index in &registers_read_narrow {
        registers.at(*index).low = *index != 0
            && interface
                .params
                .iter()
                .all(|param| param.index != *index || param.ty.is_narrow());
    }
    let bound = incoming.iter().map(|incoming| incoming.register());
    for index in bound.chain(
        logical
            .iter()
            .flat_map(|plan| plan.declared.iter().copied()),
    ) {
        registers.at(index).bound = true;
    }
    let StructureMembers {
        members,
        member_views,
        array_members,
    } = structure_members(ir);
    let arrays = structure_layouts(ir);
    if !array_members.is_empty() {
        for (index, constant) in vlk_analysis::analysis::index_constants(ir) {
            registers.at(index).index_constant = Some(constant);
        }
    }
    // The names of data are those the globals have themselves.
    let shared_code = symbols.code_names();
    // Of the types and variables found since the first were taken.
    add_types(&mut taken, interface, &variable_types, &locals);
    taken.extend(
        variable_types
            .keys()
            .map(|index| vlk_ir::ir::reg_name(ir.isa, *index, 64)),
    );
    let return_slot = return_slot_provider(ir, &mut taken);
    let segment_bases = name_segment_bases(ir, &annotated, &names, &mut taken, &mut registers);
    for value in &segment_bases {
        names.insert(value.register, &value.name);
    }
    let goroutine = super::goroutine::Goroutine::of(ir, &mut taken);
    let liveness = OnceCell::new();
    let call_outputs = calls::Outputs::new(
        printed.as_ref().unwrap_or(ir),
        || match &printed {
            Some(printed) => Liveness::of(printed),
            None => liveness.get_or_init(|| Liveness::of(ir)).clone(),
        },
        &machine,
        goroutine.as_ref(),
        &mut taken,
    );
    let exception_providers = exception_providers(&mut taken);
    for value in &exception_providers {
        names.insert(value.register, &value.read);
    }
    let mut sign_extended = vlk_analysis::types::value_width::sign_extended(ir);
    for index in &float_entries {
        value_bits.remove(index);
    }
    if let Some(logical) = logical {
        for capture in &logical.captures {
            if let Some(mut declared) = capture_declaration(interface, capture.register) {
                declared.param = capture.extended();
                registers.at(capture.register).declared = Some(declared);
                value_bits.remove(&capture.register);
                sign_extended.remove(&capture.register);
            }
        }
    }
    let results = super::results::own(ir, interface);
    let frame_origins = super::provenance::frame_origins(ir);
    let pointers: Vec<RegisterIndex> = registers
        .iter()
        .filter(|(_, known)| known.pointer.is_some())
        .map(|(index, _)| index)
        .chain(frame_origins.keys().copied())
        .chain(incoming.iter().map(|incoming| incoming.register()))
        .chain(
            logical
                .iter()
                .flat_map(|plan| plan.pointers.iter().map(|pointer| pointer.register)),
        )
        .collect();
    let stack_pointer = vlk_arch::arch::stack_pointer(ir.isa);
    let words: FxHashSet<&str> = locals
        .declarations
        .iter()
        .filter(|local| {
            let integer = local.ty.as_ref().is_none_or(|ty| ty.integer().is_some());
            local.width == 4 && local.size == 0 && local.fields.is_empty() && integer
        })
        .map(|local| local.name.as_str())
        .collect();
    let slot = |address: &Expr| {
        let key = super::places::key(address, stack_pointer)?;
        let variable = locals.places.get(key)?.variable.as_ref()?;
        if variable.ty.is_pointer() {
            return Some(Slot::Pointer);
        }
        words.get(variable.name.as_str()).copied().map(Slot::Word)
    };
    let in_data = |address: u64| {
        data_ranges
            .iter()
            .any(|(start, size)| address.wrapping_sub(*start) < *size)
    };
    let addresses = Addresses::of(ir, pointers, &slot, &in_data);
    let widened = addresses
        .as_ref()
        .map(|addresses| addresses.widened(ir, &mut nodes));
    let computed = addresses.iter().flat_map(|addresses| addresses.registers());
    // Declared `uintptr_t`, they compute in the host's address width.
    let mut wrapping = FxHashSet::default();
    for index in super::provenance::address_locals(ir, &frame_origins)
        .into_iter()
        .chain(computed)
    {
        let known = registers.at(index);
        known.address = true;
        if let Some(declared) = &mut known.declared
            && !declared.param
            && declared.bits <= 32
        {
            declared.bits = 64;
            declared.signed = false;
            if value_bits.get(&index).is_none_or(|bits| *bits > 32) {
                wrapping.insert(index);
            }
        }
    }
    let holding: FxHashSet<String> = addresses
        .iter()
        .flat_map(|addresses| addresses.words())
        .map(str::to_owned)
        .collect();
    locals.hold_addresses(&holding);
    let argument_slots = locals.argument_slots;
    let caller_argument = locals.caller_argument;
    let scales = Scales::new(ir);
    let (ir, liveness) = match &widened {
        Some(widened) => (widened, OnceCell::new()),
        None => (ir, liveness),
    };
    let live = || liveness.get_or_init(|| Liveness::of(ir));
    // A register the body uses beyond the parameters holds what it holds on entry until the
    // body sets it.
    let entered = machine
        .iter()
        .map(|(index, _)| *index)
        .filter(|index| !variable_types.contains_key(index) || on_entry.contains(index))
        .filter(|index| !float_entries.contains(index))
        .filter(|index| !ir.code.blocks.is_empty() && live().enters(0, *index))
        .collect();
    let transfer_values = super::transfers::single_use_loads(ir, || live().clone());
    drop(liveness);
    for index in vlk_analysis::ssa::needed_as_words(ir, wrapping) {
        registers.at(index).wraps = true;
        value_bits.remove(&index);
    }
    let mut ctx = Ctx {
        inline_functions: Default::default(),
        opened: Default::default(),
        ir,
        interface,
        variadic,
        abi: logical,
        call_outputs,
        virtual_tables: super::virtual_calls::Tables::new(ir, symbols, &mut taken),
        block_addresses,
        jump_provider: vacant_name("vlk_jump_target", &mut taken),
        condition_provider: vacant_name("vlk_unknown_condition", &mut taken),
        goroutine,
        isa: ir.isa,
        stack_pointer_moves: written_registers.contains(&stack_pointer),
        unaligned: Default::default(),
        results: results.clone(),
        void_return: interface.ret_type == CType::Void,
        float_return: interface.ret_type.held(ir.isa, ir.float_abi).precision(),
        names,
        landing_pads: landing_pads.into_iter().collect(),
        strings: referenced_strings(references),
        string_objects: string_objects(references),
        places: locals.places,
        call_returns_used: Default::default(),
        fused: Default::default(),
        frame_origins,
        frame_addresses: FxHashMap::default(),
        local_aggregates: super::aggregates::layouts(&locals.declarations),
        symbols,
        globals: {
            let mut globals = globals::Globals::new(symbols, shared_code, taken.own().cloned());
            globals.add_types(ir, &arrays);
            globals.add_guids(references);
            globals
        },
        data_ranges,
        members,
        member_views,
        array_members,
        arrays,
        returned: if !results.is_empty() {
            declared(&CType::I64, false)
        } else {
            declared(&interface.ret_type, false)
        },
        registers,
        return_pointer_type: (results.is_empty() && interface.ret_type.is_pointer())
            .then(|| interface.ret_type.clone()),
        return_type: interface.ret_type.to_string().trim_end().to_owned(),
        value_bits,
        sign_extended,
        read_once: Default::default(),
        given: given_names(ir, &annotated),
        loops: Default::default(),
        slot_steps: Default::default(),
        scales,
        transfer_values,
        extended_values: Default::default(),
        taken: Default::default(),
        helpers: Default::default(),
        members_printed: Default::default(),
        memo: Default::default(),
    };
    ctx.unaligned = super::unaligned::bases(ir, |index| ctx.known(index).pointer.is_some());
    super::go_values::bind_stack(&go_groups, &mut ctx);
    type_exception_registers(&mut ctx);
    if let Some(incoming) = incoming {
        bind_incoming_bytes(incoming, &mut ctx);
    }
    if let Some(provider) = &return_slot {
        super::locals::bind_return_slot(ir, provider, &mut ctx);
    }
    let mut output = output::Output::default();
    output
        .definitions
        .extend(super::go_values::definitions(&go_groups));
    let name = ir
        .name
        .clone()
        .unwrap_or_else(|| format!("sub_{:x}", ir.addr));
    output.comments = leading_comments(ir, references, &name, &ctx);
    let name = symbols.functions.get(&ir.addr).cloned().unwrap_or(name);
    output.structures = ir
        .types
        .structures
        .iter()
        .map(|structure| {
            let definition = structure_definition(
                structure,
                &ir.types.structures,
                vlk_arch::arch::pointer_bytes(ir.isa),
            );
            let record = format!("struct {}", structure.name);
            let definition = Definition::record(&record, definition.trim_end(), [])
                .holding(structure.fields.iter().map(|(_, ty)| ty));
            (record, definition)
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
        output
            .definitions
            .extend(["cpuid.h", "x86intrin.h"].map(Definition::include));
    }
    if uses_machine_instruction(ir, |instruction| {
        matches!(instruction, MachineInstruction::Xgetbv)
    }) {
        output.attribute = "__attribute__((target(\"xsave\")))\n".to_owned();
    }
    output.heading = definition_heading(ir, interface, &name, &results, logical, &mut taken);
    let decls = locals.declarations;
    ctx.extended_values = super::extended_values::join(ir, &mut nodes, &|call| {
        super::calls::extended_outputs(call, &ctx)
            .map(|words| words.map(|output| output.dest.index))
    });
    for high in ctx.extended_values.values() {
        variable_types.insert(*high, CType::Named("long double".to_owned()));
    }
    // The body is rendered first so only slots it names get declared.
    let mut body = render_body(ir, nodes, &mut ctx, &decls, &variable_types, &vector_groups);
    // A function whose address the body takes is declared ahead of it,
    // with no type known for it.
    let own = sanitize(&name);
    if vlk_arch::arch::pointer_bytes(ir.isa) == 4 {
        super::frame_registers::drop_unused_adjustments(&mut body, &stack_name);
    }
    let mut lines = body;
    let body = lines.text();
    let mut code_names = rustc_hash::FxHashSet::default();
    let mentions = variables::Mentions::of(
        &body,
        identifiers(&body).filter_map(|(place, name)| {
            if place == Place::Name {
                code_names.insert(name);
            }
            (place != Place::Member).then_some(name)
        }),
    );
    let segment_bases: Vec<_> = segment_bases
        .iter()
        .filter(|value| code_names.contains(value.name.as_str()))
        .collect();
    let stack_provider = (entry_stack_pointer && mentions.contains(&stack_name))
        .then(|| vacant_name("vlk_entry_stack_pointer", &mut taken));
    let entry_reads: Vec<EntryRead> = [
        stack_provider
            .clone()
            .map(|provider| (EntryState::StackPointer, provider)),
        caller_argument
            .as_ref()
            .filter(|argument| mentions.contains(&argument.name))
            .map(|argument| {
                (
                    EntryState::Stack(argument.offset),
                    argument.provider.clone(),
                )
            }),
        return_slot
            .filter(|provider| code_names.contains(provider.as_str()))
            .map(|provider| (EntryState::ReturnSlot, provider)),
    ]
    .into_iter()
    .flatten()
    .map(|(state, provider)| EntryRead { state, provider })
    .collect();
    output
        .definitions
        .extend(prototypes::callees(&prototypes::Input {
            ir,
            symbols,
            own: &own,
            mentions: &mentions,
            code_names: &code_names,
            taken: &ctx.taken.borrow(),
            call_returns_used: &ctx.call_returns_used.borrow(),
        }));
    output.definitions.extend(provider_prototypes(
        &Providers {
            entry: &entry_reads,
            exceptions: &exception_providers,
            segment_bases: &segment_bases,
        },
        &ctx,
        &code_names,
    ));
    output
        .definitions
        .extend(ctx.virtual_tables.declarations(&body));
    output.definitions.extend(super::results::definitions(
        ir,
        &results,
        |address| {
            let import = symbols.import_name(&address);
            let name = import.map_or_else(
                || symbols.function_name(address),
                |name| vlk_types::types::sanitize(name),
            );
            code_names.contains(name.as_str())
        },
        ctx.call_outputs
            .site_results()
            .filter(|results| body.contains(&super::results::type_name(results)))
            .chain(
                code_names
                    .contains(super::calls::system::RESULTS)
                    .then(|| ctx.call_outputs.flagged_results()),
            ),
    ));
    output
        .definitions
        .extend(super::calls::system::definitions(|name| {
            code_names.contains(name)
        }));
    let (mut declarations, declared_registers) = declarations::emit(declarations::Input {
        ctx: &ctx,
        mentions: &mentions,
        variadic,
        logical,
        incoming,
        stack_provider: stack_provider.as_deref(),
        stack_name: &stack_name,
        argument_slots: &argument_slots,
        caller_argument: caller_argument.as_ref(),
        segment_bases: &segment_bases,
        machine: &machine,
        entered: &entered,
        float_entries: &float_entries,
        go_groups: &go_groups,
        vector_groups: &vector_groups,
        variable_types: &variable_types,
        decls: &decls,
    });
    super::initializers::fold(&mut declarations, &mut lines);
    if !declarations.is_empty() {
        output.declarations = declarations
            .iter()
            .map(|declaration| declaration.line())
            .collect();
        output.declarations.push('\n');
    }
    output.body = lines.text();
    let text = output.text();
    let mut places = text.clone();
    places.extend(ctx.opened.borrow().starts());
    let uses = ctx.globals.uses(&places);
    let held = uses.held();
    output.define_structures(&held);
    output
        .definitions
        .extend(debug_definitions(ir, &output.code(), &held, &ctx));
    output.definitions.extend(ctx.helpers.definitions(&text));
    if let Some(check) = long_double_check(ir.isa, symbols.long_double, &output.code()) {
        output.definitions.add(Definition::helper(check));
    }
    if vector_groups
        .iter()
        .any(|group| mentions.contains(&group.name))
    {
        output.definitions.add(Definition::record(
            "struct vlk_vector",
            super::vector_helpers::VALUE_DEFINITION.trim_end(),
            [],
        ));
    }
    if ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .any(|stmt| matches!(&stmt.kind, StmtKind::ExceptionReturn))
    {
        output.definitions.add(Definition::helper(
            super::machine::EXCEPTION_RETURN_DEFINITION.trim_end(),
        ));
    }
    if uses_machine_instruction(ir, |instruction| {
        matches!(instruction, MachineInstruction::ArmPacGeneric)
    }) {
        output.definitions.add(Definition::helper(
            super::machine::PACGA_DEFINITION.trim_end(),
        ));
    }
    let called: std::collections::BTreeMap<String, String> = ir
        .code
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter_map(|stmt| match &stmt.kind {
            StmtKind::Machine { instruction, .. } => super::machine::called_definition(instruction),
            _ => None,
        })
        .collect();
    output.definitions.extend(
        called
            .values()
            .map(|definition| Definition::helper(definition.trim_end())),
    );
    if variadic.is_some() {
        output.definitions.add(Definition::include("stdarg.h"));
    }
    let unread = signature::unread(ir, interface);
    let parameters: Vec<&CType> = match (unread, logical) {
        (Some(types), _) => types.iter().collect(),
        (None, Some(plan)) => plan.param_types().collect(),
        (None, None) => interface.parameters().map(|(_, ty)| ty).collect(),
    };
    output.definitions.name(parameters.iter().copied());
    let conflict = annotated.conflict.take();
    let unapplied = annotated.unapplied(&declared_registers, |variable| ctx.register(variable, 64));
    let mut unit = Unit::new(
        output.definitions,
        text,
        Platform::of(symbols.target_format),
    );
    unit.globals = uses;
    unit.open = ctx.opened.borrow_mut().take();
    let returned = if results.is_empty() {
        interface.ret_type.clone()
    } else {
        CType::Named(super::results::type_name(&results))
    };
    unit.declared_by(
        own,
        &output.heading,
        &returned,
        parameters,
        ir.declaration.variadic && unread.is_none(),
    );
    unit.before = output.comments;
    unit.jumps = lines.jumps();
    unit.origins = symbols.addresses.then(|| lines.origins());
    if !symbols.comments.is_empty() {
        let (comments, instructions) = (&symbols.comments, &symbols.instructions);
        unit.remarks = super::lines::remarks(comments, instructions, ir.addr, &lines);
    }
    if symbols.addresses {
        unit.variables = named_variables(&ctx, &variable_types, &decls);
        let vectors = vector_groups
            .iter()
            .map(|group| (&group.name, group.fields[0].0));
        let values = go_groups
            .iter()
            .filter_map(|group| Some((&group.name, group.fields.first()?.0)));
        let groups = vectors.chain(values);
        let groups = groups.filter(|(_, first)| !is_parameter(first));
        unit.variables
            .extend(groups.map(|(name, first)| (name.clone(), Variable::Register(first))));
        unit.written = written.unwrap_or_default();
    }
    unit.conflict = conflict;
    (unit.unprinted, unit.unapplied) = unapplied;
    unit.commented = lines.commented;
    unit.inline_functions = ctx.inline_functions.take();
    unit.entry_reads = entry_reads;
    unit.segment_bases = segment_bases
        .into_iter()
        .map(|value| value.base.clone())
        .collect();
    unit
}

/// The variables of the function and its parameters, by the names they are printed with.
fn named_variables(
    ctx: &Ctx<'_>,
    variable_types: &std::collections::BTreeMap<RegisterIndex, CType>,
    locals: &[super::locals::Local],
) -> Vec<(String, Variable)> {
    let unnamed = variable_types.keys();
    let unnamed = unnamed.filter(|index| !ctx.names.contains_key(index));
    let registers = ctx.names.keys().chain(unnamed);
    let registers = registers.map(|index| (ctx.register(*index, 64), Variable::Register(*index)));
    let arguments = ctx.interface.stack_params.iter();
    let arguments = arguments.map(|param| (param.name.clone(), Variable::Argument(param.offset)));
    let locals = locals.iter();
    let locals = locals.map(|local| (local.name.clone(), Variable::Local(local.slot)));
    registers.chain(arguments).chain(locals).collect()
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

/// The text of each referenced constant string object, by address.
fn string_objects(references: &[Reference]) -> FxHashMap<u64, String> {
    references
        .iter()
        .filter(|reference| reference.section == "__cfstring")
        .filter_map(|reference| reference.text.clone().map(|text| (reference.addr, text)))
        .collect()
}

fn type_exception_registers(ctx: &mut Ctx<'_>) {
    for (index, ty) in [
        (vlk_ir::ir::EXCEPTION, CType::pointer_to(CType::Void)),
        (vlk_ir::ir::SELECTOR, CType::U64),
    ] {
        let known = ctx.registers.at(index);
        known.element = None;
        known.float = None;
        known.declared = declared(&ty, false);
        known.pointer = ty.is_pointer().then_some(ty);
    }
}

fn bind_incoming_bytes(incoming: &stack_bytes::Plan, ctx: &mut Ctx<'_>) {
    ctx.registers.at(incoming.register()).pointer =
        Some(CType::pointer_to(CType::Named("unsigned char".to_owned())));
    for &(offset, width) in &incoming.incoming.accesses {
        let address = incoming.address(offset);
        let Some(key) = super::places::key(&address, stack_pointer(ctx.isa)) else {
            continue;
        };
        ctx.places.at(key).parts.push(super::places::Part {
            width,
            address: incoming.bytes(offset),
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
            vlk_base::text::in_comment(&reference.describe())
        ));
    }
    if let Some(arguments) = &ir.declaration.open_vector
        && (ir.declaration.ret_type.precision().is_some() || ir.declaration.ret_type == CType::Void)
    {
        let name = |register: &RegisterIndex| vlk_ir::ir::reg_name(ir.isa, *register, 64);
        let taken = arguments.iter().map(name).collect::<Vec<_>>().join(", ");
        let taken = match taken.as_str() {
            "" => String::new(),
            taken => format!(" and take those of {taken}"),
        };
        out.push_str(&format!(
            "/* vector: may return all 16 bytes of xmm0{taken}, not the low 8 alone */\n"
        ));
    }
    if let Some(register) = ir.declaration.second_word {
        let name = vlk_ir::ir::reg_name(ir.isa, register, 32);
        out.push_str(&format!(
            "/* leaves a word in {name} too, which may be the high one of a 64-bit result */\n"
        ));
    }
    // A pointer read as one scalar is no structure, and one to a structure
    // the debug info names, or the result address to the object the body
    // returns, needs no note of its fields.
    for (access, line) in ir
        .types
        .accesses
        .iter()
        .zip(ir.access_lines_named(&ctx.interface.params))
    {
        if naming::element_pointer(&Expr::reg(access.register, 64), ctx).is_none()
            && !(ctx.known(access.register).element.as_ref())
                .is_some_and(|target| target.structure().is_some())
            && !(ctx
                .abi
                .is_some_and(|abi| abi.result.as_ref().is_some_and(|result| result.indirect))
                && ir.declaration.convention.indirect_result() == Some(access.register))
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
    ir.code.blocks.iter().flat_map(|block| &block.stmts).any(
        |stmt| matches!(&stmt.kind, StmtKind::Machine { instruction, .. } if wanted(instruction)),
    )
}

/// The external functions and objects that stand for machine state the
/// body reads without defining it.
struct Providers<'a> {
    entry: &'a [EntryRead],
    exceptions: &'a [ReceivedValue],
    segment_bases: &'a [&'a SegmentValue],
}

fn provider_prototypes(
    providers: &Providers<'_>,
    ctx: &Ctx<'_>,
    code_names: &rustc_hash::FxHashSet<&str>,
) -> Vec<Definition> {
    let mut prototypes = Vec::new();
    for EntryRead { state, provider } in providers.entry {
        prototypes.push(match state {
            EntryState::StackPointer => Definition::helper(format!(
                "uint64_t {provider}(void); /* target entry stack pointer */"
            )),
            EntryState::ReturnSlot => Definition::helper(format!(
                "uint64_t *{provider}(void); /* target frame's return-address slot */"
            )),
            EntryState::Stack(offset) => Definition::object(
                None,
                format!("extern uint8_t *{provider}; /* entry stack offset: 0x{offset:x} */"),
            ),
        });
    }
    for value in providers.exceptions {
        let ReceivedValue { provider, .. } = value;
        if code_names.contains(provider.as_str()) {
            let ty = match value.register {
                vlk_ir::ir::EXCEPTION => "void *",
                _ => "uint64_t ",
            };
            prototypes.push(Definition::helper(format!("{ty}{provider}(void);")));
        }
    }
    let provider = &ctx.call_outputs.dynamic_target;
    if !provider.is_empty() && code_names.contains(provider.as_str()) {
        prototypes.push(Definition::helper(format!("uint64_t {provider}(void);")));
    }
    if code_names.contains(ctx.jump_provider.as_str()) {
        prototypes.push(Definition::helper(format!(
            "uint64_t {}(uint64_t);",
            ctx.jump_provider
        )));
    }
    if code_names.contains(ctx.condition_provider.as_str()) {
        prototypes.push(Definition::helper(format!(
            "int {}(const char *condition);",
            ctx.condition_provider
        )));
    }
    if let Some(goroutine) = &ctx.goroutine {
        for (name, declaration) in [
            (
                &goroutine.read,
                format!("uint64_t {}(void);", goroutine.read),
            ),
            (
                &goroutine.write,
                format!("void {}(uint64_t);", goroutine.write),
            ),
        ] {
            if code_names.contains(name.as_str()) {
                prototypes.push(Definition::helper(declaration));
            }
        }
    }
    for value in providers.segment_bases {
        let provider = &value.base.provider;
        prototypes.push(Definition::helper(format!("uint64_t {provider}(void);")));
    }
    prototypes
}

fn render_body(
    ir: &FunctionIr,
    mut nodes: Vec<Node>,
    ctx: &mut Ctx<'_>,
    decls: &[super::locals::Local],
    variable_types: &std::collections::BTreeMap<RegisterIndex, CType>,
    vector_groups: &[super::vector_values::Group],
) -> Body {
    let string_calls = super::string_functions::rewrite(ir, &mut nodes, ctx);
    super::rewrites::apply(&mut nodes, ctx);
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
    ctx.read_once = calls::read_once(&nodes);
    {
        let _kept = ctx.memo.keep();
        render_nodes(&nodes, 1, &mut body, ctx);
    }
    if super::locals::fold_values(ir, &mut nodes, ctx) {
        let original_functions = ctx.inline_functions.take();
        let mut candidate = Body::default();
        let read_once = std::mem::replace(&mut ctx.read_once, calls::read_once(&nodes));
        {
            let _kept = ctx.memo.keep();
            render_nodes(&nodes, 1, &mut candidate, ctx);
        }
        if candidate.cost().within(body.cost()) {
            body = candidate;
        } else {
            ctx.inline_functions.replace(original_functions);
            ctx.read_once = read_once;
        }
    }
    super::initializers::drop_unused_constants(
        &mut body,
        decls
            .iter()
            .filter(|local| local.size == 0 && local.fields.is_empty() && local.views.is_empty())
            .filter(|local| !local.ty.as_ref().is_some_and(CType::is_volatile))
            .map(|local| local.name.clone())
            .chain(variable_types.iter().filter_map(|(index, ty)| {
                if ty.integer().is_none() && !ty.is_pointer() || ty.is_volatile() {
                    return None;
                }
                Some(ctx.register(*index, 64))
            })),
    );
    super::vector_values::whole_writes(&mut body, vector_groups);
    ctx.inline_functions.borrow_mut().extend(string_calls);
    body
}

pub fn code_mentions(text: &str, name: &str) -> bool {
    text.contains(name) && code_names(text).any(|identifier| identifier == name)
}

pub(super) fn code_names(text: &str) -> impl Iterator<Item = &str> {
    identifiers(text).filter_map(|(place, name)| (place == Place::Name).then_some(name))
}

/// The identifiers of `text` that may name a variable: those of [`code_names`], and those
/// in comments, which speak of variables.
pub(super) fn mentioned_names(text: &str) -> impl Iterator<Item = &str> {
    identifiers(text).filter_map(|(place, name)| (place != Place::Member).then_some(name))
}

/// Where an identifier stands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Name,
    /// After `.` or `->`.
    Member,
    Comment,
}

/// Which bytes an identifier may hold.
const WORD: [bool; 256] = {
    let mut word = [false; 256];
    let mut byte = 0;
    while byte < word.len() {
        word[byte] = (byte as u8).is_ascii_alphanumeric() || byte as u8 == b'_';
        byte += 1;
    }
    word
};

/// The identifiers of `text` outside literals.
fn identifiers(text: &str) -> impl Iterator<Item = (Place, &str)> {
    let bytes = text.as_bytes();
    let word = |from: usize| {
        let mut at = from + 1;
        while bytes.get(at).is_some_and(|byte| WORD[usize::from(*byte)]) {
            at += 1;
        }
        at
    };
    let mut at = 0;
    let mut member = false;
    let mut comment = 0;
    std::iter::from_fn(move || {
        while let Some(&byte) = bytes.get(at) {
            if byte == b' ' {
                at += 1;
                continue;
            }
            let start = at;
            let next = bytes.get(at + 1).copied();
            match byte {
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    at = word(at);
                    let place = if start < comment {
                        Place::Comment
                    } else if std::mem::take(&mut member) {
                        Place::Member
                    } else {
                        Place::Name
                    };
                    return Some((place, &text[start..at]));
                }
                b'0'..=b'9' => {
                    at = word(at);
                    member = false;
                }
                byte if byte.is_ascii_whitespace() || at < comment => at += 1,
                b'/' if next == Some(b'/') => {
                    comment =
                        memchr::memchr(b'\n', &bytes[at..]).map_or(bytes.len(), |end| at + end);
                    at += 2;
                }
                b'/' if next == Some(b'*') => {
                    comment = memchr::memmem::find(&bytes[at + 2..], b"*/")
                        .map_or(bytes.len(), |end| at + end + 4);
                    at += 2;
                }
                quote @ (b'\'' | b'"') => {
                    member = false;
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
                }
                b'-' if next == Some(b'>') => {
                    member = true;
                    at += 2;
                }
                byte => {
                    member = byte == b'.';
                    at += 1;
                }
            }
        }
        None
    })
}

/// Stops a compiler whose `long double` is another type than the target's, with which
/// `code` would compute something else without a word, where it uses that type or the
/// library's functions on it.
pub(super) fn long_double_check(
    isa: vlk_base::target::Isa,
    format: Option<vlk_base::target::LongDouble>,
    code: &str,
) -> Option<&'static str> {
    use vlk_base::target::{Isa, LongDouble};
    let named = || {
        code.contains("double")
            && code_names(code)
                .zip(code_names(code).skip(1))
                .any(|(first, second)| {
                    // `(long)(double)x` has both words too.
                    let apart = second.as_ptr() as usize - first.as_ptr() as usize;
                    (first, second) == ("long", "double") && apart == "long ".len()
                })
    };
    let passed = |format| {
        let declared = |name| vlk_prototypes::prototypes::long_double_library(name, format);
        code_names(code).any(|name| declared(name).is_some())
    };
    if matches!(isa, Isa::I386 | Isa::X86_64) {
        named().then_some(
            "#if __LDBL_MANT_DIG__ != 64\n#error \"this code needs the 80-bit long double of x86: compile it for x86, not for Microsoft's compiler\"\n#endif",
        )
    } else {
        format
            .filter(|format| named() || passed(*format))
            .map(|format| match format {
                LongDouble::Quad => {
                    "#if __LDBL_MANT_DIG__ != 113\n#error \"this code needs a long double of 128 bits: compile it for a target that has one\"\n#endif"
                }
                LongDouble::Pair => {
                    "#if __LDBL_MANT_DIG__ != 106\n#error \"this code needs a long double made of two doubles: compile it for 64-bit PowerPC with one\"\n#endif"
                }
            })
    }
}
