use super::{Annotated, CType, FunctionIr, FxHashMap, Locals, declared, naming, stack_bytes};
use crate::render::interface::Interface;
use crate::render::names::{Names, vacant_name, variable_name};
use crate::render::{SegmentBase, SegmentBaseRead};
use vlk_arch::arch::RegisterIndex;

/// Adds the names in the types the function is printed with.
pub(super) fn add_types(
    taken: &mut Names<'_>,
    interface: &Interface,
    variable_types: &std::collections::BTreeMap<RegisterIndex, CType>,
    locals: &Locals,
) {
    taken.add_types(
        interface
            .params
            .iter()
            .map(|param| &param.ty)
            .chain(interface.stack_params.iter().map(|param| &param.ty))
            .chain(variable_types.values())
            .chain(
                locals
                    .declarations
                    .iter()
                    .flat_map(|local| local.named())
                    .filter_map(|local| local.ty.as_ref()),
            )
            .chain(std::iter::once(&interface.ret_type)),
    );
}

pub(super) fn project_names(
    annotated: &Annotated,
    variable_types: &std::collections::BTreeMap<RegisterIndex, CType>,
    names: &FxHashMap<RegisterIndex, &str>,
    reserved: &mut impl super::super::names::Taken,
) -> Vec<(RegisterIndex, String)> {
    annotated
        .names
        .iter()
        .filter(|(index, _)| variable_types.contains_key(index) && !names.contains_key(index))
        .map(|(index, name)| (*index, vacant_name(name, reserved)))
        .collect()
}

pub(super) fn role_names(
    roles: &naming::roles::Roles,
    variable_types: &std::collections::BTreeMap<RegisterIndex, CType>,
    names: &FxHashMap<RegisterIndex, &str>,
    reserved: &mut impl super::super::names::Taken,
) -> Vec<(RegisterIndex, String)> {
    variable_types
        .keys()
        .copied()
        .filter(|index| !names.contains_key(index))
        .filter_map(|index| {
            roles
                .register(index)
                .map(|role| (index, vacant_name(role, reserved)))
        })
        .collect()
}

/// Names the external function that stands for the frame's return-address
/// slot, under the conventions whose bodies may address that slot.
pub(super) fn return_slot_provider(ir: &FunctionIr, reserved: &mut Names<'_>) -> Option<String> {
    if ir.isa != vlk_base::target::Isa::X86_64
        || !matches!(
            ir.declaration.convention,
            vlk_types::types::Convention::GoAmd64
                | vlk_types::types::Convention::GoAbi0
                | vlk_types::types::Convention::Win64
        )
    {
        return None;
    }
    Some(vacant_name("vlk_return_address_slot", reserved))
}

/// For each register a landing pad receives: its index, the call that
/// reads it in the body, and the name of the external function called.
/// A value a landing pad receives, which a function of the caller gives.
pub(super) struct ReceivedValue {
    pub(super) register: RegisterIndex,
    pub(super) provider: String,
    /// The call that reads it.
    pub(super) read: String,
}

pub(super) fn exception_providers(
    reserved: &mut impl super::super::names::Taken,
) -> Vec<ReceivedValue> {
    [
        (vlk_ir::ir::EXCEPTION, "vlk_exception_value"),
        (vlk_ir::ir::SELECTOR, "vlk_exception_selector"),
    ]
    .into_iter()
    .map(|(register, base)| {
        let provider = vacant_name(base, reserved);
        ReceivedValue {
            register,
            read: format!("{provider}()"),
            provider,
        }
    })
    .collect()
}

pub(super) fn entry_names<'a>(
    ir: &'a FunctionIr,
    interface: &'a Interface,
    incoming: Option<&'a stack_bytes::Plan>,
) -> FxHashMap<RegisterIndex, &'a str> {
    let mut names: FxHashMap<RegisterIndex, &str> = interface
        .params
        .iter()
        .filter(|param| {
            !(param.ty.is_sse_float() && vlk_arch::arch::vector_half(ir.isa, param.index).is_some())
        })
        .map(|param| (param.index, param.name.as_str()))
        .collect();
    if let Some(incoming) = incoming {
        names.insert(incoming.register(), &incoming.name);
    }
    names
}

/// Adds the usual names of the variables to `taken`, and gives a name to each variable
/// whose usual one is there already. With them, the name of the stack pointer.
pub(super) fn variable_reservations(
    ir: &FunctionIr,
    variable_types: &std::collections::BTreeMap<RegisterIndex, CType>,
    taken: &mut Names<'_>,
) -> (Vec<(RegisterIndex, String)>, String) {
    let stack_pointer = vlk_arch::arch::stack_pointer(ir.isa);
    let usual = |index| vlk_ir::ir::reg_name(ir.isa, index, 64);
    let (free, used): (Vec<_>, Vec<_>) = variable_types
        .keys()
        .filter(|index| **index != stack_pointer)
        .map(|index| (*index, usual(*index)))
        .partition(|(_, name)| !taken.contains(name));
    taken.extend(free.into_iter().map(|(_, name)| name));
    // Data of the program that have its name get another.
    let mut stack_name = usual(stack_pointer);
    if taken.own().any(|name| *name == stack_name) {
        stack_name = vacant_name(&stack_name, taken);
    } else {
        taken.extend([stack_name.clone()]);
    }
    let renamed = used
        .into_iter()
        .map(|(index, name)| (index, vacant_name(&name, taken)))
        .collect();
    (renamed, stack_name)
}

/// The names a project gives variables, and the length of the one each has without it.
pub(super) fn given_names(ir: &FunctionIr, annotated: &Annotated) -> Vec<(String, usize)> {
    let usual = |index: RegisterIndex| {
        let params = ir.declaration.params.iter();
        let params = params.map(|param| (param.index, param.name.len()));
        let registers = ir.code.debug_registers.iter();
        let registers = registers.map(|(register, name)| (*register, name.len()));
        params
            .chain(registers)
            .find_map(|(known, length)| (known == index).then_some(length))
            .unwrap_or_else(|| vlk_ir::ir::reg_name(ir.isa, index, 64).len())
    };
    let names = annotated.names.iter();
    names
        .map(|(index, name)| (name.clone(), usual(*index)))
        .collect()
}

/// The source names of the variables that are the only one held in a
/// register the debug information names once.
pub(super) fn debug_register_names(
    ir: &FunctionIr,
    interface: &Interface,
    variable_types: &std::collections::BTreeMap<RegisterIndex, CType>,
    names: &FxHashMap<RegisterIndex, &str>,
    reserved: &mut Names<'_>,
) -> Vec<(RegisterIndex, String)> {
    let mut debug_names = Vec::new();
    for (register, source_name) in &ir.code.debug_registers {
        if interface
            .params
            .iter()
            .any(|param| param.index == *register)
        {
            continue;
        }
        if ir
            .code
            .debug_registers
            .iter()
            .filter(|(other, _)| other == register)
            .count()
            != 1
        {
            continue;
        }
        let mut candidates = variable_types.keys().copied().filter(|index| {
            ir.code.variable_registers.get(index) == Some(register) && !names.contains_key(index)
        });
        let Some(index) = candidates.next() else {
            continue;
        };
        if candidates.next().is_some() {
            continue;
        }
        let base = if vlk_types::types::reserved_identifier(source_name) {
            format!("{source_name}_2")
        } else {
            source_name.clone()
        };
        debug_names.push((index, vacant_name(&base, reserved)));
    }
    debug_names
}

pub(super) fn machine_names(
    ir: &FunctionIr,
    annotated: &Annotated,
    roles: &naming::roles::Roles,
    used_registers: std::collections::BTreeSet<RegisterIndex>,
    names: &FxHashMap<RegisterIndex, &str>,
    reserved: &mut Names<'_>,
) -> Vec<(RegisterIndex, String)> {
    used_registers
        .into_iter()
        .filter(|index| !names.contains_key(index))
        .map(|index| {
            let name = if let Some(name) = annotated.names.get(&index) {
                vacant_name(name, reserved)
            } else if ir.declaration.convention.goroutine() == Some(index) {
                vacant_name("g", reserved)
            } else if let Some(role) = roles.register(index) {
                vacant_name(role, reserved)
            } else {
                variable_name(reserved)
            };
            (index, name)
        })
        .collect()
}

/// The base of an x86 segment as the function was entered.
pub(super) struct SegmentValue {
    pub(super) register: RegisterIndex,
    pub(super) base: SegmentBaseRead,
    /// The variable that holds it.
    pub(super) name: String,
}

/// Names a provider and a variable for each x86 segment base the body
/// reads, and declares the register that holds it.
pub(super) fn name_segment_bases(
    ir: &FunctionIr,
    annotated: &Annotated,
    names: &FxHashMap<RegisterIndex, &str>,
    reserved: &mut Names<'_>,
    registers: &mut super::super::registers::Registers,
) -> Vec<SegmentValue> {
    let mut reads = rustc_hash::FxHashSet::default();
    if matches!(
        ir.isa,
        vlk_base::target::Isa::X86_64 | vlk_base::target::Isa::I386
    ) {
        for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
            for value in stmt.operands() {
                vlk_ir::ir::visit::collect_reads(value, &mut reads);
            }
        }
    }
    [
        (SegmentBase::Fs, vlk_arch::arch::x86::FS_BASE, "fs"),
        (SegmentBase::Gs, vlk_arch::arch::x86::GS_BASE, "gs"),
    ]
    .into_iter()
    .filter(|(_, index, _)| reads.contains(index) && !names.contains_key(index))
    .map(|(segment, register, base)| {
        let provider = vacant_name(&format!("vlk_x86_{base}_base"), reserved);
        registers.at(register).declared = declared(&CType::U64, false);
        let usual = format!("{base}_base");
        let name = annotated.names.get(&register).unwrap_or(&usual);
        SegmentValue {
            register,
            base: SegmentBaseRead { segment, provider },
            name: vacant_name(name, reserved),
        }
    })
    .collect()
}
