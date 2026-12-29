use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{
    AbiLocation, AbiPiece, CType, DeclaredSignature, Passing, SignatureAbi, ValueAbi,
};

use crate::conventions::declared::{
    callee_declaration, declared_with, has_aggregate, has_wide_scalar,
};

/// Whether the function at `address`, declared to pass a vector of more than 16 bytes, is
/// built for registers of 16: x86-64 compilers then pass it in several or in memory. An
/// instruction of code built for wider ones clears the rest of each it writes.
pub(super) fn in_narrow_registers(
    program: &vlk_program::program::Program,
    address: u64,
    types: &FunctionTypes,
) -> bool {
    use vlk_arch::arch::x86::vector_part;
    let wide = |layout: &TypeLayout| layout.kind == LayoutKind::Vector && layout.size > 16;
    if program.image().isa != vlk_base::target::Isa::X86_64
        || !types.param_layouts.iter().flatten().any(wide)
            && !matches!(&types.ret_layout, Ok(Some(layout)) if wide(layout))
    {
        return false;
    }
    let Some(blocks) = super::results::body(program, address) else {
        return false;
    };
    let (mut narrow, mut wide) = (false, false);
    for stmt in blocks.iter().flat_map(|block| &block.stmts) {
        for register in vlk_ir::ir::visit::statement_writes(stmt) {
            if let Some((_, part)) = vector_part(register) {
                narrow |= part < 2;
                wide |= part >= 2;
            }
        }
    }
    narrow && !wide
}

/// The most words of one structure a call is shown to pass on the stack.
const STACK_WORDS: u64 = 512;

/// The declaration of the function at `target` where it takes or returns a
/// structure, a union or a scalar of 16 bytes under a 64-bit convention, with an entry for
/// each word a call passes on the stack.
/// None where a call cannot be printed with the declared types.
pub(crate) fn composite_call(
    program: &vlk_program::program::Program,
    target: u64,
) -> Option<std::sync::Arc<DeclaredSignature>> {
    let image = program.image();
    if image.go_code(target)
        || image
            .platform_abi()
            .map_or(true, |abi| abi.convention.splits_wide_arguments())
    {
        return None;
    }
    program.facts().composite_calls.get_or(target, || {
        crate::analysis::word_calls::function_types(program, target)
            .filter(|types| has_aggregate(types) || has_wide_scalar(types))
            .filter(|types| !in_narrow_registers(program, target, types))
            .and_then(|types| {
                called_by_types(&types, || {
                    vlk_loader::loader::dwarf::unit_types(image, &types)
                })
            })
            .map(std::sync::Arc::new)
    })
}

/// The declaration a call is printed with, with an entry for each word the call passes on
/// the stack. `unit` has the definitions of the structures it names.
fn called_by_types(
    types: &FunctionTypes,
    unit: impl FnOnce() -> std::sync::Arc<vlk_loader::loader::dwarf::UnitTypes>,
) -> Option<DeclaredSignature> {
    let mut signature = callee_declaration(types);
    let abi = signature.abi.as_mut().ok()?;
    let result = abi.result.as_ref();
    let unit = std::cell::LazyCell::new(unit);
    let printable = |ty: &CType, value: &ValueAbi| {
        !value.aggregate
            || unit.definitions.iter().any(|definition| {
                definition.name == ty.to_string()
                    && definition.size == value.size
                    && definition.compatible_with.contains(&abi.convention)
            })
    };
    if !result.is_none_or(|result| printable(&signature.ret, result))
        || !signature
            .params
            .iter()
            .zip(&abi.arguments)
            .all(|((_, ty), value)| printable(ty, value))
    {
        return None;
    }
    for argument in &mut abi.arguments {
        let Passing::Direct(pieces) = &mut argument.passing else {
            continue;
        };
        let mut placed = Vec::new();
        for piece in std::mem::take(pieces) {
            let AbiLocation::Stack(offset) = piece.location else {
                placed.push(piece);
                continue;
            };
            if piece.bytes > STACK_WORDS * 8 {
                return None;
            }
            placed.extend(words(piece.bytes).map(|(at, bytes)| AbiPiece {
                location: AbiLocation::Stack(offset + at as i64),
                low: 0,
                copy: None,
                object_offset: piece.object_offset + at,
                bytes,
                class: None,
            }));
        }
        *pieces = placed;
    }
    Some(signature)
}

/// The declaration `types` of a function a pointer points to, as [`composite_call`] gives that
/// of one with an address, where `unit` has the structures it names.
pub(super) fn pointed_composite(
    types: &FunctionTypes,
    unit: &std::sync::Arc<vlk_loader::loader::dwarf::UnitTypes>,
) -> Option<DeclaredSignature> {
    let wide = |abi: vlk_types::types::Abi| !abi.convention.splits_wide_arguments();
    (types.abi.is_ok_and(wide) && (has_aggregate(types) || has_wide_scalar(types)))
        .then(|| called_by_types(types, || unit.clone()))?
}

/// The words a call of a function so declared passes.
fn passed_words(abi: &SignatureAbi) -> usize {
    let value = |value: &ValueAbi| match &value.passing {
        Passing::Direct(pieces) => pieces.len(),
        Passing::Indirect { .. } => 1,
    };
    let address = abi
        .result
        .as_ref()
        .is_some_and(|result| matches!(result.passing, Passing::Indirect { .. }));
    abi.arguments.iter().map(value).sum::<usize>() + usize::from(address)
}

/// The declaration of the function at `target` where it takes or returns a structure, a
/// union or a scalar of 16 bytes, whose words a call passing `args` passes.
pub(crate) fn callee_composite(
    program: &vlk_program::program::Program,
    target: u64,
    args: Option<&[vlk_ir::ir::Expr]>,
) -> Option<DeclaredSignature> {
    let image = program.image();
    if image
        .platform_abi()
        .is_ok_and(|abi| abi.convention.splits_wide_arguments())
    {
        let types = crate::analysis::word_calls::function_types(program, target)
            .filter(|types| has_aggregate(types))?;
        let abi = crate::conventions::runtime::declared_float_abi(image, target, types.variadic);
        return Some(declared_with(&types, abi)).filter(|signature| signature.abi.is_ok());
    }
    let signature = composite_call(program, target).or_else(|| {
        let declared = super::wide_values::declaration(program, target)?;
        called_by_types(&declared.types, || declared.unit.clone()).map(std::sync::Arc::new)
    })?;
    let passed = passed_words(signature.abi.as_ref().ok()?);
    let given = args?.len();
    (given == passed || signature.variadic && given > passed).then(|| (*signature).clone())
}

/// The words of a value of `size` bytes: the offset and the bytes of each.
fn words(size: u64) -> impl Iterator<Item = (u64, u64)> {
    (0..size.div_ceil(8)).map(move |index| (index * 8, (size - index * 8).min(8)))
}

#[cfg(test)]
mod tests;
