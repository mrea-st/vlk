//! The known declarations of the functions of compilers' and languages'
//! runtimes.

use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_loader::loader::{Function, Image, dwarf, go};
use vlk_program::program::{Program, Summary};
use vlk_prototypes::prototypes::{self, Prototype};
use vlk_types::types::{Abi, AbiLocation, CType, Param, Passing};

use super::{signature, summary, typing};
use crate::lift;

/// The known declaration of the function defined at `address`, one of the runtime or one
/// that library functions call back, which debug information of it goes before. It holds for the parameters
/// and the result together, and only where the code reads no argument
/// register and no stack argument that it does not name: another release of
/// the runtime may declare the function otherwise.
pub fn declaration(program: &Program, address: u64) -> Option<&Prototype> {
    let image = program.image();
    let function = image.functions.get(&address)?;
    let named = crate::conventions::runtime::callee_name(image, address)
        .filter(|(_, outside)| !outside)
        .and_then(|(name, _)| prototypes::runtime(name));
    let prototype = named.or_else(|| called_back(program, address))?;
    if dwarf::function_types(image, address).is_some() {
        return None;
    }
    program
        .facts()
        .runtime_declarations
        .get_or(address, || holds(program, function, prototype))
        .then_some(prototype)
}

/// How library functions declare the one at `address`, which they call back. Where the
/// program calls it too, a cast may have hidden that it returns something.
fn called_back(program: &Program, address: u64) -> Option<&Prototype> {
    let declared = super::callbacks::declared(program).get(&address)?;
    (lift::transfers::callers(program, address).is_empty()).then_some(declared)
}

/// The known declaration of the runtime function another module defines and the code calls
/// at `address`.
pub fn imported(image: &Image, address: u64) -> Option<&'static Prototype> {
    let (name, outside) = crate::conventions::runtime::callee_name(image, address)?;
    prototypes::runtime(name).filter(|_| outside)
}

fn abi_of(program: &Program, address: u64) -> Abi {
    let image = program.image();
    Abi {
        floats: crate::conventions::runtime::float_abi_at(image, address),
        ..image.abi(lift::convention_of(program, address))
    }
}

fn holds(program: &Program, function: &Function, prototype: &Prototype) -> bool {
    let image = program.image();
    let abi = abi_of(program, function.addr);
    let Some(layouts) = typing::parameter_layouts(&prototype.params, image.isa, abi) else {
        return false;
    };
    let Ok(placed) = abi.place(&layouts, None, None) else {
        return false;
    };
    let mut registers = Vec::new();
    let mut stack = Vec::new();
    for value in &placed.arguments {
        let Passing::Direct(pieces) = &value.passing else {
            return false;
        };
        for piece in pieces {
            match piece.location {
                AbiLocation::Register(register) => registers.push(register),
                AbiLocation::Stack(offset) => stack.push(offset..offset + piece.bytes as i64),
            }
        }
    }
    if abi.convention.go_registers()
        && let Some(count) = go::argument_registers(image, function.addr)
    {
        return count == registers.len();
    }
    let Some((size, starts)) = summary::lifted_as(image, function.addr) else {
        return true;
    };
    // What its callees read is theirs to declare.
    let Ok(blocks) = lift::lift_unpaired(program, function.addr, size, &starts, &|_| {
        Summary::default()
    }) else {
        return true;
    };
    let landing_pads = image.landing_pads_of(function.addr..function.addr.saturating_add(size));
    let read = signature::recover_with(
        &blocks,
        &landing_pads,
        image.isa,
        abi.convention,
        image.go_code(function.addr),
        &|stmt: &Stmt| prototypes::called(image, stmt),
    );
    let named = |register: RegisterIndex| registers.contains(&register);
    !read.indirect_result
        && read.stack_results.is_empty()
        && abi
            .convention
            .arguments()
            .iter()
            .chain(abi.convention.float_arguments())
            .all(|register| !read.arguments.contains(*register) || named(*register))
        && read
            .stack
            .iter()
            .all(|offset| stack.iter().any(|slot| slot.contains(offset)))
}

/// Gives the definition of a runtime function its known declaration. Where
/// that has only a pointer to void, a pointer the code shows more of stays.
pub(super) fn apply(ir: &mut FunctionIr, program: &Program) {
    // The parameters of 32-bit code are placed with the pairs among them.
    if vlk_arch::arch::register_pairs(ir.isa) {
        return;
    }
    let Some(prototype) = declaration(program, ir.addr) else {
        return;
    };
    ir.declaration.ret_type = crate::conventions::words::passed_as(&prototype.ret, ir.float_abi);
    let Some((params, stack)) =
        typing::place_each(&named(prototype), false, ir.isa, abi_of(program, ir.addr))
    else {
        return;
    };
    ir.declaration.params = params
        .into_iter()
        .map(|(_, declared)| {
            let ty = crate::conventions::words::passed_as(&declared.ty, ir.float_abi);
            match ir
                .declaration
                .params
                .iter()
                .find(|param| param.index == declared.index)
            {
                Some(param) if param.ty.is_pointer() && prototypes::void_pointer(&ty) => {
                    param.clone()
                }
                Some(param) => Param {
                    ty,
                    ..param.clone()
                },
                None => Param { ty, ..declared },
            }
        })
        .collect();
    ir.declaration.stack_params = stack;
    super::pairs32::settle_narrow_slots(ir);
}

/// The registers and the words of the stack that the known declaration of
/// the runtime function at `address` places its parameters in.
pub(super) fn places(
    program: &Program,
    address: u64,
) -> Option<(vlk_types::types::Registers, usize)> {
    let prototype = declaration(program, address)?;
    let isa = program.image().isa;
    typing::places_one_by_one(&named(prototype), isa, abi_of(program, address))
}

fn named(prototype: &Prototype) -> Vec<(Option<String>, Option<CType>)> {
    prototype
        .params
        .iter()
        .map(|ty| (None, Some(ty.clone())))
        .collect()
}
