use super::{
    CType, FunctionIr, FunctionSymbols, FxHashMap, MemberIndex, StmtKind, abi, expr, naming,
    stack_bytes, stack_pointer, union_views,
};
use crate::render::interface::Interface;
use crate::render::registers::Registers;
use vlk_arch::arch::RegisterIndex;

/// Whether C scales arithmetic on a pointer of this type: it points at
/// something wider than a byte.
pub(in crate::render) fn scales(ty: &CType) -> bool {
    ty.is_pointer() && !ty.is_void_pointer() && !ty.points_to_bytes()
}

/// How a register that captures an entry value is declared: as its
/// parameter's type, or as a 64-bit integer when it is no parameter;
/// `None` for a float, which reads as one.
pub(super) fn capture_declaration(
    interface: &Interface,
    register: RegisterIndex,
) -> Option<expr::Declared> {
    declared(
        &interface
            .params
            .iter()
            .find(|param| param.index == register)
            .map_or(CType::U64, |param| param.ty.clone()),
        false,
    )
}

/// The types of the variables the body declares, with the types the
/// project sets and without the registers the entry storage plans declare.
pub(super) fn body_variable_types(
    ir: &FunctionIr,
    interface: &Interface,
    symbols: &FunctionSymbols<'_>,
    registers_read_narrow: &rustc_hash::FxHashSet<RegisterIndex>,
    float_return: Option<vlk_types::types::Precision>,
    incoming: Option<&stack_bytes::Plan>,
    logical: Option<&abi::Plan>,
) -> std::collections::BTreeMap<RegisterIndex, CType> {
    let mut variable_types = vlk_analysis::types::variables::variable_types(
        ir,
        registers_read_narrow,
        float_return,
        vlk_analysis::types::variables::MixedAccess::Bytes,
    );
    variable_types.extend(
        symbols
            .variable_types
            .iter()
            .filter(|((addr, _), _)| *addr == ir.addr)
            .map(|((_, index), ty)| (*index, ty.clone())),
    );
    // A parameter's variable is the parameter, of the parameter's type.
    for (variable, parameter) in vlk_analysis::passes::parameters::parameter_variables(ir) {
        if let Some(param) = interface
            .params
            .iter()
            .find(|param| param.index == parameter)
        {
            let ty = if ir.widened(param) {
                param.ty.held(ir.isa, ir.float_abi)
            } else {
                param.ty.clone()
            };
            variable_types.insert(variable, ty);
        }
    }
    if let Some(incoming) = incoming {
        variable_types.remove(&incoming.register());
    }
    if let Some(logical) = logical {
        for capture in &logical.captures {
            variable_types.remove(&capture.register);
        }
        for pointer in &logical.pointers {
            variable_types.remove(&pointer.register);
        }
    }
    // A variable that holds what a qualified object did is itself set as any other.
    for ty in variable_types.values_mut() {
        if matches!(ty, CType::Named(_) | CType::Array(_)) {
            *ty = ty.unqualified();
        }
    }
    variable_types
}

/// The floating-point parameters whose register holds them wherever the
/// body reads it, with their names and precisions.
pub(super) fn readonly_floats(
    ir: &FunctionIr,
    interface: &Interface,
    float_entries: &rustc_hash::FxHashSet<RegisterIndex>,
) -> FxHashMap<RegisterIndex, (String, vlk_types::types::Precision)> {
    let replaced = vlk_analysis::passes::parameters::replaced(ir, float_entries);
    interface
        .params
        .iter()
        .filter(|param| float_entries.contains(&param.index) && !replaced.contains(&param.index))
        .filter(|param| param.ty.is_sse_float() && !param.ty.is_volatile())
        .filter_map(|param| {
            param
                .ty
                .precision()
                .map(|precision| (param.index, (param.name.clone(), precision)))
        })
        .collect()
}

pub(super) fn type_machine_integers(
    ir: &FunctionIr,
    machine: &[(RegisterIndex, String)],
    written_registers: &rustc_hash::FxHashSet<RegisterIndex>,
    registers_read_narrow: &rustc_hash::FxHashSet<RegisterIndex>,
    variable_types: &mut std::collections::BTreeMap<RegisterIndex, CType>,
) {
    // The printer introduces reads of physical call results not present as IR operands.
    let machine_integers = machine
        .iter()
        .map(|(index, _)| *index)
        .filter(|index| {
            written_registers.contains(index)
                && vlk_arch::arch::vector_half(ir.isa, *index).is_none()
                && !ir
                    .code
                    .blocks
                    .iter()
                    .flat_map(|block| &block.stmts)
                    .any(|stmt| {
                        stmt.call_outputs()
                            .iter()
                            .any(|output| output.register == *index)
                    })
        })
        .collect();
    let machine_widths = vlk_analysis::types::widths::narrow_variables(
        ir,
        &machine_integers,
        registers_read_narrow,
        &Default::default(),
    );
    for (index, width) in machine_widths {
        variable_types.insert(index, CType::int((width.bits().max(32) / 8) as u8, false));
    }
}

pub(super) fn structure_layouts(ir: &FunctionIr) -> FxHashMap<String, naming::Layout> {
    let mut arrays: FxHashMap<String, naming::Layout> = ir
        .types
        .structures
        .iter()
        .filter_map(|structure| {
            let size = structure.size?;
            let layout = naming::Layout { size };
            Some((structure.name.clone(), layout))
        })
        .collect();
    super::super::layouts::add_debug(ir, &mut arrays);
    arrays
}

pub(super) struct StructureMembers {
    pub(super) members: FxHashMap<(String, i64), vlk_types::types::Member>,
    pub(super) member_views: FxHashMap<(String, i64), Vec<vlk_types::types::Member>>,
    pub(super) array_members: FxHashMap<String, Vec<(i64, CType)>>,
}

pub(super) fn structure_members(ir: &FunctionIr) -> StructureMembers {
    // Each field of a recovered structure, and for the fields that share a
    // cell, the union member naming each.
    let mut member_views: FxHashMap<(String, i64), Vec<vlk_types::types::Member>> =
        FxHashMap::default();
    let mut members: FxHashMap<(String, i64), vlk_types::types::Member> = ir
        .types
        .members
        .iter()
        .cloned()
        .map(|member| ((member.structure.clone(), member.offset), member))
        .collect();
    let mut array_members: FxHashMap<String, Vec<(i64, CType)>> = FxHashMap::default();
    for structure in &ir.types.structures {
        for (start, size, fields) in vlk_types::types::unions::cells(
            &structure.fields,
            vlk_arch::arch::pointer_bytes(ir.isa),
        ) {
            let Ok(start) = i64::try_from(start) else {
                continue;
            };
            if let [(_, CType::Array(element))] = fields.as_slice() {
                array_members
                    .entry(structure.name.clone())
                    .or_default()
                    .push((start, element.as_ref().clone()));
                continue;
            }
            let name = format!("f_{start:x}");
            if let [(_, ty)] = fields.as_slice() {
                members.insert(
                    (structure.name.clone(), start),
                    vlk_types::types::Member {
                        structure: structure.name.clone(),
                        offset: start,
                        name,
                        ty: ty.clone(),
                        width: size,
                    },
                );
                continue;
            }
            let Ok(start_u64) = u64::try_from(start) else {
                continue;
            };
            let views = union_views(start_u64, &fields);
            for (offset, width, signed) in &views {
                let indexed = views
                    .iter()
                    .any(|(other, size, _)| size == width && *other != 0);
                let member = vlk_types::types::unions::member(
                    *width,
                    *signed,
                    *offset,
                    if indexed {
                        MemberIndex::Array
                    } else {
                        MemberIndex::Scalar
                    },
                );
                let at = start.saturating_add(*offset);
                member_views
                    .entry((structure.name.clone(), at))
                    .or_default()
                    .push(vlk_types::types::Member {
                        structure: structure.name.clone(),
                        offset: at,
                        name: format!("{name}.{member}"),
                        ty: CType::int(*width, *signed),
                        width: u64::from(*width),
                    });
            }
        }
    }
    let pointer = vlk_arch::arch::pointer_bytes(ir.isa);
    for member in members.values_mut() {
        if !super::layouts::called_by_name(ir.types.members.iter(), &member.structure) {
            member.ty = super::layouts::held(&member.ty, pointer);
        }
    }
    for (_, element) in array_members.values_mut().flatten() {
        *element = super::layouts::held(element, pointer);
    }
    StructureMembers {
        members,
        member_views,
        array_members,
    }
}

pub(super) fn machine_registers(
    ir: &FunctionIr,
) -> (
    std::collections::BTreeSet<RegisterIndex>,
    rustc_hash::FxHashSet<RegisterIndex>,
) {
    let general = vlk_arch::arch::integer_registers(ir.isa);
    let mut used = rustc_hash::FxHashSet::default();
    let mut written = rustc_hash::FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        written.extend(vlk_ir::ir::visit::statement_writes(stmt));
        for value in stmt.operands() {
            vlk_ir::ir::visit::collect_reads(value, &mut used);
        }
        if let StmtKind::Assign { dest, .. } = &stmt.kind {
            used.insert(dest.index);
        }
        used.extend(stmt.call_outputs().iter().map(|output| output.dest.index));
    }
    let used = used
        .into_iter()
        .filter(|index| {
            (general.contains(index)
                || matches!(
                    ir.isa,
                    vlk_base::target::Isa::PowerPc | vlk_base::target::Isa::PowerPc64
                ) && (vlk_arch::arch::powerpc::F0..vlk_arch::arch::powerpc::SLOTS)
                    .contains(index)
                || (ir.isa == vlk_base::target::Isa::Arm32
                    && (vlk_arch::arch::arm32::GE..=vlk_arch::arch::arm32::QC).contains(index))
                || vlk_arch::arch::vector_half(ir.isa, *index).is_some()
                || vlk_arch::arch::mask_registers(ir.isa).contains(index)
                || vlk_arch::arch::x87_registers(ir.isa).contains(index))
                && *index != stack_pointer(ir.isa)
        })
        .collect();
    (used, written)
}

/// The registers with the types of `variables`, which are declared, and of the parameters;
/// those of `machine` hold integers where nothing else is known.
pub(super) fn typed_registers(
    ir: &FunctionIr,
    interface: &Interface,
    variables: &std::collections::BTreeMap<RegisterIndex, CType>,
    machine: impl Iterator<Item = RegisterIndex>,
    go_groups: &[super::super::go_values::Group],
) -> Registers {
    let mut registers = Registers::default();
    for index in machine {
        registers.at(index).declared = declared(&CType::U64, false);
    }
    let parameters = interface.params.iter();
    for (index, ty, param) in parameters
        .map(|param| (param.index, &param.ty, true))
        .chain(variables.iter().map(|(index, ty)| (*index, ty, false)))
    {
        let known = registers.at(index);
        if let CType::Pointer(target) = ty {
            known.pointer = Some(ty.clone());
            known.element = Some(target.as_ref().clone());
        }
        known.scaled |= scales(ty);
        if !param {
            known.float = ty.precision();
            known.declared = declared(ty, false).or(known.declared);
        }
    }
    for param in &interface.params {
        let known = registers.at(param.index);
        known.declared = declared(&param.ty, true).or(known.declared);
        // A parameter holds a float only as its declaration types it.
        if vlk_arch::arch::vector_half(ir.isa, param.index).is_none() {
            known.float = param.ty.precision();
        }
    }
    for (variable, parameter) in vlk_analysis::passes::parameters::parameter_variables(ir) {
        if let Some(declared) = registers.at(parameter).declared {
            registers.at(variable).declared = Some(declared);
        }
    }
    for (index, _, ty) in go_groups.iter().flat_map(|group| &group.fields) {
        let known = registers.at(*index);
        known.scaled &= scales(ty);
        known.declared = declared(ty, false).or(known.declared);
    }
    registers
}

pub(super) fn declared(ty: &CType, param: bool) -> Option<expr::Declared> {
    match ty.integer() {
        Some((bits, signed)) => Some(expr::Declared {
            bits,
            signed,
            param,
            integer: true,
            truth: ty.is_bool(),
        }),
        None => ty.is_pointer().then_some(expr::Declared {
            bits: 64,
            signed: false,
            param,
            integer: false,
            truth: false,
        }),
    }
}
