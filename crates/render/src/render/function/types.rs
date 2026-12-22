use super::{
    CType, FunctionIr, FunctionSymbols, FxHashMap, Locals, MemberIndex, Stmt, abi, expr, naming,
    stack_bytes, stack_pointer, union_views,
};
use crate::render::interface::Interface;

/// Whether C scales arithmetic on a pointer of this type: it points at
/// something wider than a byte.
pub(super) fn scales(ty: &CType) -> bool {
    match ty {
        CType::Pointer(target) => {
            !matches!(target.as_ref(), CType::Void) && ty.pointee_size() != Some(1)
        }
        _ => false,
    }
}

/// How a register that captures an entry value is declared: as its
/// parameter's type, or as a 64-bit integer when it is no parameter;
/// `None` for a float, which reads as one.
pub(super) fn capture_declaration(interface: &Interface, register: u16) -> Option<expr::Declared> {
    declared(
        &interface
            .params
            .iter()
            .find(|param| param.index == register)
            .map_or(CType::U64, |param| param.ty.clone()),
        false,
    )
}

pub(super) fn register_pointer_types(
    interface: &Interface,
    variable_types: &std::collections::BTreeMap<u16, CType>,
) -> FxHashMap<u16, String> {
    interface
        .params
        .iter()
        .map(|param| (param.index, &param.ty))
        .chain(variable_types.iter().map(|(index, ty)| (*index, ty)))
        .filter(|(_, ty)| ty.is_pointer())
        .map(|(index, ty)| (index, ty.to_string().trim_end().to_owned()))
        .collect()
}

/// The types of the variables the body declares, with the types the
/// project sets and without the registers the entry storage plans declare.
pub(super) fn body_variable_types(
    ir: &FunctionIr,
    interface: &Interface,
    symbols: &FunctionSymbols<'_>,
    narrow_registers: &rustc_hash::FxHashSet<u16>,
    float_return: Option<vlk_types::types::Precision>,
    incoming: Option<&stack_bytes::Plan>,
    logical: Option<&abi::Plan>,
) -> std::collections::BTreeMap<u16, CType> {
    let mut variable_types = vlk_analysis::analysis::variables::variable_types(
        ir,
        narrow_registers,
        float_return,
        vlk_analysis::analysis::variables::MixedAccess::Bytes,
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
            variable_types.insert(variable, param.ty.clone());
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
    variable_types
}

/// The registers of `parameters` that some read finds without the value the
/// function is entered with: the body sets them, or reads them after a call
/// that may change them.
fn replaced(
    ir: &FunctionIr,
    parameters: &rustc_hash::FxHashSet<u16>,
) -> rustc_hash::FxHashSet<u16> {
    let mut found = rustc_hash::FxHashSet::default();
    if parameters.is_empty() {
        return found;
    }
    let exits = vlk_ir::ir::cfg::live_out(ir);
    for (block, mut live) in ir.blocks.iter().zip(exits) {
        for stmt in block.stmts.iter().rev() {
            let (writes, reads) = vlk_ir::ir::visit::statement_registers(stmt);
            for register in writes {
                let unnamed = matches!(stmt, Stmt::Call { outputs, .. }
                    if outputs.iter().all(|output| output.dest.index != register));
                if parameters.contains(&register) && (!unnamed || live.contains(&register)) {
                    found.insert(register);
                }
                live.remove(&register);
            }
            live.extend(reads);
        }
    }
    found
}

/// The floating-point parameters whose register holds them wherever the
/// body reads it, with their names and precisions.
pub(super) fn readonly_floats(
    ir: &FunctionIr,
    interface: &Interface,
    float_entries: &rustc_hash::FxHashSet<u16>,
) -> FxHashMap<u16, (String, vlk_types::types::Precision)> {
    let replaced = replaced(ir, float_entries);
    interface.params.iter()
        .filter(|param| float_entries.contains(&param.index) && !replaced.contains(&param.index))
        .filter(|param| matches!(&param.ty, CType::Named(name) if name.split_whitespace().all(|word| matches!(word, "const" | "float" | "double"))))
        .filter_map(|param| param.ty.precision().map(|precision| (param.index, (param.name.clone(), precision))))
        .collect()
}

pub(super) fn type_machine_integers(
    ir: &FunctionIr,
    machine: &[(u16, String)],
    written_registers: &rustc_hash::FxHashSet<u16>,
    narrow_registers: &rustc_hash::FxHashSet<u16>,
    variable_types: &mut std::collections::BTreeMap<u16, CType>,
) {
    // The printer introduces reads of physical call results not present as IR operands.
    let machine_integers = machine
        .iter()
        .map(|(index, _)| *index)
        .filter(|index| {
            written_registers.contains(index)
                && vlk_arch::arch::vector_half(ir.isa, *index).is_none()
                && !ir.blocks.iter().flat_map(|block| &block.stmts).any(|stmt| {
                    stmt.call_outputs()
                        .iter()
                        .any(|output| output.register == *index)
                })
        })
        .collect();
    let machine_widths = vlk_analysis::analysis::widths::narrow_variables(
        ir,
        &machine_integers,
        narrow_registers,
        &Default::default(),
    );
    for (index, width) in machine_widths {
        variable_types.insert(index, CType::int((width.bits().max(32) / 8) as u8, false));
    }
}

pub(super) fn float_registers(
    ir: &FunctionIr,
    interface: &Interface,
    variable_types: &std::collections::BTreeMap<u16, CType>,
) -> FxHashMap<u16, vlk_types::types::Precision> {
    let precision = |ty: &CType| match ty.to_string().as_str() {
        "double" => Some(vlk_types::types::Precision::Double),
        "float" => Some(vlk_types::types::Precision::Single),
        _ => None,
    };
    let mut floats: FxHashMap<_, _> = variable_types
        .iter()
        .filter_map(|(index, ty)| Some((*index, precision(ty)?)))
        .collect();
    // A parameter holds a float only as its declaration types it.
    for param in &interface.params {
        if vlk_arch::arch::vector_half(ir.isa, param.index).is_some() {
            continue;
        }
        match precision(&param.ty) {
            Some(precision) => floats.insert(param.index, precision),
            None => floats.remove(&param.index),
        };
    }
    floats
}

pub(super) fn structure_layouts(ir: &FunctionIr) -> FxHashMap<String, naming::Layout> {
    let mut arrays: FxHashMap<String, naming::Layout> = ir
        .structures
        .iter()
        .filter_map(|structure| {
            let Some(size) = structure.size else {
                return None;
            };
            let layout = naming::Layout { size };
            Some((structure.name.clone(), layout))
        })
        .collect();
    super::super::layouts::add_debug(ir, &mut arrays);
    arrays
}

pub(super) fn scaled_registers(
    interface: &Interface,
    variable_types: &std::collections::BTreeMap<u16, CType>,
    go_groups: &[super::super::go_values::Group],
) -> rustc_hash::FxHashSet<u16> {
    let mut scaled: rustc_hash::FxHashSet<u16> = interface
        .params
        .iter()
        .map(|param| (param.index, &param.ty))
        .chain(variable_types.iter().map(|(index, ty)| (*index, ty)))
        .filter(|(_, ty)| scales(ty))
        .map(|(index, _)| index)
        .collect();
    for group in go_groups {
        for (index, _, ty) in &group.fields {
            if !scales(ty) {
                scaled.remove(index);
            }
        }
    }
    scaled
}

pub(super) fn register_element_types(
    interface: &Interface,
    variable_types: &std::collections::BTreeMap<u16, CType>,
) -> FxHashMap<u16, CType> {
    interface
        .params
        .iter()
        .map(|param| (param.index, &param.ty))
        .chain(variable_types.iter().map(|(index, ty)| (*index, ty)))
        .filter_map(|(index, ty)| match ty {
            CType::Pointer(target) => Some((index, target.as_ref().clone())),
            _ => None,
        })
        .collect()
}

pub(super) fn plain_char_names(
    ir: &FunctionIr,
    interface: &Interface,
    variable_types: &std::collections::BTreeMap<u16, CType>,
    names: &FxHashMap<u16, &str>,
    locals: &Locals,
) -> rustc_hash::FxHashSet<String> {
    // `char` alone, which is neither `signed char` nor `unsigned char`.
    let plain_char = |ty: &CType| match ty {
        CType::Pointer(target) => match target.as_ref() {
            CType::Named(name) => name
                .split_whitespace()
                .filter(|word| !matches!(*word, "const" | "volatile"))
                .eq(["char"]),
            _ => false,
        },
        _ => false,
    };
    let mut plain_chars: rustc_hash::FxHashSet<String> = interface
        .params
        .iter()
        .filter(|param| plain_char(&param.ty))
        .map(|param| param.name.clone())
        .collect();
    plain_chars.extend(
        variable_types
            .iter()
            .filter(|(_, ty)| plain_char(ty))
            .map(|(index, _)| match names.get(index) {
                Some(name) => (*name).to_owned(),
                None => vlk_ir::ir::reg_name(ir.isa, *index, 64),
            }),
    );
    plain_chars.extend(
        locals
            .declarations
            .iter()
            .flat_map(|local| local.named())
            .filter(|local| local.ty.as_ref().is_some_and(plain_char))
            .map(|local| local.name.clone()),
    );
    plain_chars
}

pub(super) fn local_pointer_types(
    locals: &[super::super::locals::Local],
) -> FxHashMap<String, String> {
    locals
        .iter()
        .flat_map(|local| local.named())
        .filter_map(|local| {
            let Some(ty) = local.ty.as_ref().filter(|ty| ty.is_pointer()) else {
                return None;
            };
            Some((local.name.clone(), ty.to_string().trim_end().to_owned()))
        })
        .collect()
}

/// What the locals and the parameters on the stack that are pointers point at.
pub(super) fn local_element_types(
    locals: &[super::super::locals::Local],
    ir: &FunctionIr,
) -> FxHashMap<String, CType> {
    let locals = locals
        .iter()
        .flat_map(|local| local.named())
        .filter_map(|local| Some((&local.name, local.ty.as_ref()?)));
    let parameters = ir.stack_params.iter().map(|param| (&param.name, &param.ty));
    locals
        .chain(parameters)
        .filter_map(|(name, ty)| match ty {
            CType::Pointer(target) => Some((name.clone(), target.as_ref().clone())),
            _ => None,
        })
        .collect()
}

pub(super) fn scaled_locals(
    locals: &[super::super::locals::Local],
) -> rustc_hash::FxHashSet<String> {
    locals
        .iter()
        .flat_map(|local| local.named())
        .filter(|local| local.ty.as_ref().is_some_and(scales))
        .map(|local| local.name.clone())
        .collect()
}

pub(super) fn local_floats(
    locals: &[super::super::locals::Local],
) -> FxHashMap<String, vlk_types::types::Precision> {
    locals
        .iter()
        .flat_map(|local| local.named())
        .filter_map(|local| {
            let Some(ty) = &local.ty else {
                return None;
            };
            let precision = match ty.to_string().as_str() {
                "double" => vlk_types::types::Precision::Double,
                "float" => vlk_types::types::Precision::Single,
                _ => return None,
            };
            Some((local.name.clone(), precision))
        })
        .collect()
}

/// The locals, parameters on the stack and fields of these that C reads with
/// a sign.
pub(super) fn signed_locals(
    locals: &[super::super::locals::Local],
    ir: &FunctionIr,
) -> rustc_hash::FxHashSet<String> {
    let signed = |ty: &CType| ty.integer().is_some_and(|(_, signed)| signed);
    let mut names: rustc_hash::FxHashSet<String> = locals
        .iter()
        .flat_map(|local| local.named())
        .filter(|local| local.ty.as_ref().map_or(local.signed, signed))
        .map(|local| local.name.clone())
        .collect();
    for param in &ir.stack_params {
        if signed(&param.ty) {
            names.insert(param.name.clone());
        }
        let spelling = param.ty.to_string();
        let structure = ir
            .structures
            .iter()
            .find(|structure| format!("struct {}", structure.name) == spelling);
        for (offset, ty) in structure.iter().flat_map(|structure| &structure.fields) {
            if signed(ty) {
                names.insert(format!("{}.f_{offset:x}", param.name));
            }
        }
    }
    names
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
        .members
        .iter()
        .cloned()
        .map(|member| ((member.structure.clone(), member.offset), member))
        .collect();
    let mut array_members: FxHashMap<String, Vec<(i64, CType)>> = FxHashMap::default();
    for structure in &ir.structures {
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
        if !super::layouts::called_by_name(ir.members.iter(), &member.structure) {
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
) -> (std::collections::BTreeSet<u16>, rustc_hash::FxHashSet<u16>) {
    let general = match ir.isa {
        vlk_base::target::Isa::I386 => 0..8,
        vlk_base::target::Isa::X86_64 => 0..16,
        vlk_base::target::Isa::AArch64 => 0..31,
        vlk_base::target::Isa::Arm32 => 0..15,
        vlk_base::target::Isa::RiscV32 | vlk_base::target::Isa::RiscV64 => 0..31,
        vlk_base::target::Isa::Mips32 | vlk_base::target::Isa::Mips64 => 0..33,
        // And the condition register bits.
        vlk_base::target::Isa::PowerPc | vlk_base::target::Isa::PowerPc64 => {
            0..vlk_arch::arch::powerpc::SLOTS
        }
        // The transfer registers, the stack pointer, the locals and the
        // operand stack.
        vlk_base::target::Isa::Wasm32 => 0..vlk_arch::arch::wasm::LOCAL_END,
        vlk_base::target::Isa::Unsupported => 0..0,
    };
    let mut used = rustc_hash::FxHashSet::default();
    let mut written = rustc_hash::FxHashSet::default();
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        written.extend(vlk_ir::ir::visit::statement_writes(stmt));
        for value in stmt.operands() {
            vlk_ir::ir::visit::expr_reads(value, &mut used);
        }
        if let Stmt::Assign { dest, .. } = stmt {
            used.insert(dest.index);
        }
        used.extend(stmt.call_outputs().iter().map(|output| output.dest.index));
    }
    let used = used
        .into_iter()
        .filter(|index| {
            (general.contains(index)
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

pub(super) fn declared_types(
    ir: &FunctionIr,
    interface: &Interface,
    variables: &std::collections::BTreeMap<u16, CType>,
    machine: impl Iterator<Item = u16>,
) -> FxHashMap<u16, expr::Declared> {
    let mut types: FxHashMap<u16, expr::Declared> = machine
        .map(|index| (index, declared(&CType::U64, false).expect("an integer")))
        .collect();
    for (index, ty) in variables {
        types.extend(declared(ty, false).map(|declared| (*index, declared)));
    }
    for param in &interface.params {
        types.extend(declared(&param.ty, true).map(|declared| (param.index, declared)));
    }
    for (variable, parameter) in vlk_analysis::passes::parameters::parameter_variables(ir) {
        if let Some(declared) = types.get(&parameter).copied() {
            types.insert(variable, declared);
        }
    }
    types
}

pub(super) fn declared(ty: &CType, param: bool) -> Option<expr::Declared> {
    match ty.integer() {
        Some((bits, signed)) => Some(expr::Declared {
            bits,
            signed,
            param,
            integer: true,
            truth: matches!(ty, CType::Named(name)
                if name.split_whitespace().any(|word| matches!(word, "bool" | "_Bool"))),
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

pub(super) fn local_structures(
    locals: &[super::super::locals::Local],
) -> FxHashMap<String, (String, CType)> {
    let mut found = FxHashMap::default();
    for local in locals {
        let Some(ty @ CType::Named(name)) = &local.ty else {
            continue;
        };
        if local.size <= 0 || !name.starts_with("struct ") {
            continue;
        }
        let first = local
            .fields
            .iter()
            .filter(|field| field.slot == local.slot)
            .map(|field| format!("&{}", field.name));
        for address in [
            format!("&{}", local.name),
            format!("(uint8_t *)&{}", local.name),
        ]
        .into_iter()
        .chain(first)
        {
            found.insert(address, (local.name.clone(), ty.clone()));
        }
    }
    found
}

#[cfg(test)]
mod tests;
