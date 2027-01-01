//! What the analysis of a function keeps of those it calls.

use std::collections::BTreeMap;

use rustc_hash::FxHashSet;

use vlk_ir::ir::{Call, Callee, Expr, FunctionIr};
use vlk_loader::loader::dwarf;
use vlk_program::program::Program;
use vlk_types::types::{CType, Convention};

use super::summary::summary;
use super::{abi, calls, import_arguments};
use crate::analysis::{soft_float, word_calls};

pub(super) fn record(ir: &mut FunctionIr, program: &Program) {
    let image = program.image();
    let mut callees: BTreeMap<u64, Callee> = BTreeMap::new();
    for (address, signature) in calls::printable_signatures(program, ir) {
        callees.entry(address).or_default().signature = Some(signature);
    }
    let mut seen = FxHashSet::default();
    let mut asked = FxHashSet::default();
    let mut methods = FxHashSet::default();
    for stmt in ir.code.blocks.iter().flat_map(|block| &block.stmts) {
        let Some(Call {
            target,
            through,
            args,
            convention,
            floats_named,
            via,
            ..
        }) = stmt.call()
        else {
            continue;
        };
        for &method in via.iter().flat_map(|via| &via.candidates).chain(target) {
            if image.classes().is_method(method) && methods.insert(method) {
                callees.entry(method).or_default().method =
                    calls::virtual_signature(program, method);
            }
        }
        if let Some(called) = crate::lift::called(image, stmt) {
            let callee = callees.entry(called).or_default();
            callee.noreturn = summary(program, called).noreturn;
            if callee.float_return.is_none() {
                callee.float_return = float_return(program, called);
            }
            if args.is_some() && asked.insert(called) {
                callee.float_bits = soft_float::bits(program, called);
                // Each call tells its own.
                if let Some(bits) = &mut callee.float_bits
                    && import_arguments::passed_of(program, stmt.at).is_some()
                {
                    bits.arguments.clear();
                }
                if let Some(bits) = &callee.float_bits
                    && import_arguments::undeclared(image, called)
                {
                    callee.arguments = import_arguments::parameter_types(program, called, ir, bits);
                }
                if callee.float_bits.is_none()
                    && let Some(floats) = import_arguments::floats(program, called, ir)
                {
                    callee.arguments =
                        import_arguments::parameter_types(program, called, ir, &floats);
                    callee.float_bits = Some(floats);
                }
            }
        }
        let Some(target) = *target else {
            continue;
        };
        let summary = summary(program, target);
        let callee = callees.entry(target).or_default();
        callee.result_address |=
            args.is_some() && convention.indirect_result().is_some() && summary.indirect_result;
        let named = summary
            .arguments
            .as_ref()
            .map_or(0, |arguments| arguments.counted(*convention));
        if matches!(convention, Convention::O32 | Convention::N64) && named != 0 {
            callee.named_arguments = Some(named as u8);
        }
        if through.is_some() {
            continue;
        }
        if image.go_code(ir.addr) && *floats_named && convention.go_registers() {
            callee.floats = summary
                .arguments
                .as_ref()
                .map_or_else(Vec::new, |arguments| {
                    arguments.positions_in(convention.float_arguments())
                });
        }
        if seen.insert(target) {
            callee.word = summary.narrow_return
                && convention.result_extension(&CType::I32).is_none()
                && image
                    .functions
                    .get(&target)
                    .is_some_and(|function| !function.is_import_stub());
            callee.named_parameters = calls::named_parameters(program, target).or_else(|| {
                let address = |arg: &Expr| {
                    matches!(arg, Expr::Const(at, _) if image.section_at(*at).is_some())
                };
                let ty = |position: usize| {
                    if args.iter().flatten().nth(position).is_some_and(address) {
                        CType::pointer_to(CType::Void)
                    } else if vlk_arch::arch::pointer_bytes(image.isa) == 8 {
                        CType::U64
                    } else {
                        CType::U32
                    }
                };
                let named = import_arguments::named_before_further(program, target)?;
                Some((0..named).map(ty).collect())
            });
            callee.returns = declared_variadic_result(image, target);
            callee.untyped = calls::untyped_parameters(image, target);
            callee.wide = calls::wide_parameters(program, target, &summary);
        }
        if callee.composite.is_none() {
            callee.composite = abi::callee_composite(program, target, args.as_deref());
        }
    }
    callees.retain(|_, callee| *callee != Callee::default());
    ir.calls.callees = callees;
    define_composites(ir, program);
}

/// The integer or pointer that the variadic function at `target` is declared to return, or
/// nothing: its definition is no declaration of what each call passes.
fn declared_variadic_result(image: &vlk_loader::loader::Image, target: u64) -> Option<CType> {
    let types = dwarf::function_types(image, target).filter(|types| types.variadic)?;
    crate::conventions::declared::result_type(&types)
        .filter(|ty| *ty == CType::Void || ty.is_pointer() || ty.integer().is_some())
}

/// The type of the float a function returns. One of the image with a known prototype is
/// left to that.
fn float_return(program: &Program, called: u64) -> Option<CType> {
    let image = program.image();
    let known =
        image.functions.contains_key(&called) || import_arguments::undeclared(image, called);
    if !known {
        return None;
    }
    let name = match summary(program, called).float_return {
        4 => "float",
        8 => "double",
        vlk_arch::arch::x86::EXTENDED_BYTES => "long double",
        _ => return None,
    };
    Some(CType::Named(name.to_owned()))
}

/// A structure a callee is declared to return, or its code shows it returns, is defined
/// here too.
fn define_composites(ir: &mut FunctionIr, program: &Program) {
    let image = program.image();
    let composites = ir
        .calls
        .callees
        .iter()
        .filter(|(_, callee)| callee.composite.is_some())
        .map(|(target, _)| *target)
        .collect::<Vec<_>>();
    for target in composites {
        if image.isa == vlk_base::target::Isa::Arm32
            && dwarf::function_types(image, target).is_some()
        {
            continue;
        }
        let Some(declared) = word_calls::declared(program, target)
            .or_else(|| super::wide_values::declaration(program, target))
        else {
            continue;
        };
        define(ir, &declared.unit);
    }
}

/// Defines here the structures that `unit` defines.
pub(super) fn define(ir: &mut FunctionIr, unit: &dwarf::UnitTypes) {
    for definition in &unit.definitions {
        let known = &mut ir.types.definitions;
        if !known.iter().any(|known| known.name == definition.name) {
            let structure = definition.name.trim_start_matches("struct ");
            let within = |member: &&vlk_types::types::Member| member.structure == structure;
            let members = unit.members.iter().filter(within);
            ir.types.members.extend(members.cloned());
            let embedded = unit.embedded_members.iter().filter(within);
            ir.types.embedded_members.extend(embedded.cloned());
            known.push(definition.clone());
        }
    }
}
