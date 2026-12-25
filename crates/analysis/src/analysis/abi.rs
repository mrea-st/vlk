use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{
    Abi, AbiIssue, AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing,
    RegisterClass, SignatureAbi, ValueAbi,
};

pub(crate) fn aapcs32_words(types: &FunctionTypes, abi: vlk_base::target::FloatAbi) -> bool {
    // A float left a float is one the VFP variant passes in a float register.
    let word = |ty: &CType| {
        let ty = crate::lift::pairs32::passed_as(ty, abi);
        ty.integer().is_some_and(|(bits, _)| bits <= 64)
            || ty.is_pointer()
            || ty == CType::Void
            || ty.precision().is_some()
    };
    types
        .params
        .iter()
        .filter_map(|(_, ty)| ty.as_ref())
        .chain(types.ret.iter())
        .all(word)
        && types.ret_aggregate_size.is_none()
        && types.param_aggregate_sizes.iter().all(Option::is_none)
}

/// Whether the ARM standard places every parameter and the result of the
/// declaration: as words, or with composites among them.
pub(crate) fn aapcs32_placed(types: &FunctionTypes, abi: vlk_base::target::FloatAbi) -> bool {
    aapcs32_words(types, abi) || (has_aggregate(types) && declared_with(types, abi).abi.is_ok())
}

pub(crate) fn has_aggregate(types: &FunctionTypes) -> bool {
    let named = |ty: &CType| {
        matches!(ty, CType::Array(_))
            || matches!(ty, CType::Named(name) if name.starts_with("struct ") || name.starts_with("union "))
    };
    types.ret_aggregate_size.is_some()
        || types.param_aggregate_sizes.iter().any(Option::is_some)
        || types.ret.as_ref().is_some_and(named)
        || types
            .params
            .iter()
            .any(|(_, ty)| ty.as_ref().is_some_and(named))
        || types
            .param_layouts
            .iter()
            .any(|layout| layout.as_ref().is_ok_and(TypeLayout::is_composite))
        || types
            .ret_layout
            .as_ref()
            .is_ok_and(|layout| layout.as_ref().is_some_and(TypeLayout::is_composite))
}

/// Whether a scalar of 16 bytes or a wider vector is among the parameters or the result.
fn has_wide_scalar(types: &FunctionTypes) -> bool {
    let wide = |layout: &TypeLayout| match layout.kind {
        LayoutKind::Integer | LayoutKind::LongDouble => layout.size == 16,
        LayoutKind::Vector => layout.size >= 16,
        _ => false,
    };
    types.param_layouts.iter().flatten().any(wide)
        || matches!(&types.ret_layout, Ok(Some(layout)) if wide(layout))
}

pub(crate) fn declaration(
    types: &FunctionTypes,
    float_abi: vlk_base::target::FloatAbi,
) -> Option<DeclaredSignature> {
    if !has_aggregate(types) && !has_wide_scalar(types) {
        return None;
    }
    Some(declared_with(types, float_abi))
}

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

/// The declaration with where the function's convention, in the variant
/// `float_abi` names, places each parameter and the result.
pub(crate) fn declared_with(
    types: &FunctionTypes,
    float_abi: vlk_base::target::FloatAbi,
) -> DeclaredSignature {
    declared(
        types,
        types.abi.map(|abi| Abi {
            floats: float_abi,
            ..abi
        }),
    )
}

/// The places of a declaration's parameters and result: the one fact every
/// use of the declaration starts from.
pub(crate) fn places(types: &FunctionTypes, abi: Abi) -> Result<SignatureAbi, AbiIssue> {
    if types.params.len() != types.param_layouts.len()
        || types.params.iter().any(|(_, ty)| ty.is_none())
    {
        return Err(AbiIssue::UnknownLayout);
    }
    let arguments = types
        .param_layouts
        .iter()
        .cloned()
        .collect::<Result<Vec<_>, _>>()?;
    let result = types.ret_layout.as_ref().map_err(|issue| *issue)?;
    if result.is_some() && types.ret.is_none() {
        return Err(AbiIssue::UnknownLayout);
    }
    let named = types.variadic.then_some(arguments.len());
    abi.place(&arguments, named, result.as_ref())
}

/// Where a convention of 32-bit words places each parameter of the
/// declaration, and the register that passes the address of a result returned
/// in memory.
pub(crate) fn word_arguments(
    types: &FunctionTypes,
    floats: vlk_base::target::FloatAbi,
) -> Option<(Vec<crate::lift::pairs32::Placed>, Option<u16>)> {
    let abi = types
        .abi
        .ok()
        .filter(|abi| abi.convention.splits_wide_arguments() && !types.variadic)?;
    let signature = places(types, Abi { floats, ..abi }).ok()?;
    let address = match signature.result.map(|result| result.passing) {
        Some(Passing::Indirect { pointer, .. }) => match pointer {
            AbiLocation::Register(register) => Some(register),
            AbiLocation::Stack(_) => return None,
        },
        _ => None,
    };
    let placed = signature
        .arguments
        .iter()
        .map(|value| crate::lift::pairs32::Placed::of(abi.convention, value))
        .collect::<Option<_>>()?;
    Some((placed, address))
}

/// The places of a convention of 32-bit words as the function's code reads
/// them: a structure on the stack word by word, and on ARM a float alone in its
/// double register from that register, one sharing it as a parameter of its own.
fn word_pieces(signature: &mut SignatureAbi) {
    use crate::lift::pairs32::SINGLE_PARAMETER_BASE;
    use vlk_arch::arch::arm32::D0;
    let arm = signature.convention.platform() == Convention::Aapcs32;
    let single = |piece: &AbiPiece| match piece.location {
        AbiLocation::Register(register)
            if arm && piece.class == Some(RegisterClass::Simd) && piece.bytes == 4 =>
        {
            Some((register - D0) * 2 + u16::from(piece.low / 4))
        }
        _ => None,
    };
    let taken: Vec<u16> = signature
        .arguments
        .iter()
        .filter_map(|value| match &value.passing {
            Passing::Direct(pieces) => Some(pieces),
            Passing::Indirect { .. } => None,
        })
        .flatten()
        .filter_map(single)
        .collect();
    let split = |value: &mut ValueAbi, whole: &dyn Fn(u16) -> bool| {
        let aggregate = value.aggregate;
        let Passing::Direct(pieces) = &mut value.passing else {
            return;
        };
        let words = pieces.iter().flat_map(|piece| {
            if let Some(number) = single(piece)
                && !whole(number)
            {
                return vec![AbiPiece {
                    location: AbiLocation::Register(SINGLE_PARAMETER_BASE + number),
                    low: 0,
                    ..piece.clone()
                }];
            }
            let AbiLocation::Stack(offset) = piece.location else {
                return vec![piece.clone()];
            };
            if !aggregate {
                return vec![piece.clone()];
            }
            (0..piece.bytes)
                .step_by(4)
                .map(|at| AbiPiece {
                    location: AbiLocation::Stack(offset + at as i64),
                    object_offset: piece.object_offset + at,
                    bytes: (piece.bytes - at).min(4),
                    ..piece.clone()
                })
                .collect()
        });
        *pieces = words.collect();
    };
    for value in &mut signature.arguments {
        split(value, &|number| {
            number.is_multiple_of(2) && !taken.contains(&(number + 1))
        });
    }
    if let Some(result) = &mut signature.result {
        // A structure's float is read from its half of the double register.
        let whole = !result.aggregate;
        split(result, &|_| whole);
    }
}

/// The most words of one structure a call is shown to pass on the stack.
const STACK_WORDS: u64 = 8;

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
        crate::lift::pairs32::function_types(program, target)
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
        let types = crate::lift::pairs32::function_types(program, target)
            .filter(|types| has_aggregate(types))?;
        let abi = crate::lift::soft_float::declared_float_abi(image, target, types.variadic);
        return Some(declared_with(&types, abi)).filter(|signature| signature.abi.is_ok());
    }
    let signature = composite_call(program, target).or_else(|| {
        let declared = super::wide_values::declaration(program, target)?;
        called_by_types(&declared.types, || declared.unit.clone()).map(std::sync::Arc::new)
    })?;
    let passed = passed_words(signature.abi.as_ref().ok()?);
    (args?.len() == passed).then(|| (*signature).clone())
}

pub(crate) fn callee_declaration(types: &FunctionTypes) -> DeclaredSignature {
    declared(types, types.abi)
}

/// Whether 64-bit PowerPC passes the last of a structure's narrow floats two
/// to a word, after those its floating-point registers have room for: no
/// reader of the pieces expects the two forms in one value.
fn leaves_float_registers(value: &ValueAbi) -> bool {
    let Passing::Direct(pieces) = &value.passing else {
        return false;
    };
    let float = |piece: &AbiPiece| piece.class == Some(RegisterClass::Simd);
    value.aggregate
        && pieces.iter().any(|piece| float(piece) && piece.bytes == 4)
        && !pieces.iter().all(float)
}

fn declared(types: &FunctionTypes, abi: Result<Abi, AbiIssue>) -> DeclaredSignature {
    let abi = abi.and_then(|abi| {
        if types.variadic {
            return Err(AbiIssue::UnsupportedProfile);
        }
        let mut signature = places(types, abi)?;
        if abi.convention == Convention::Elfv2
            && signature.arguments.iter().any(leaves_float_registers)
        {
            return Err(AbiIssue::UnsupportedType);
        }
        if abi.convention.splits_wide_arguments() {
            word_pieces(&mut signature);
        }
        Ok(signature)
    });
    DeclaredSignature {
        params: types
            .params
            .iter()
            .enumerate()
            .map(|(position, (name, ty))| {
                (
                    name.clone().unwrap_or_else(|| format!("a{position}")),
                    ty.clone().unwrap_or(CType::U64),
                )
            })
            .collect(),
        ret: types.ret.clone().unwrap_or(CType::Void),
        variadic: types.variadic,
        abi,
    }
}

/// The words of a value of `size` bytes: the offset and the bytes of each.
fn words(size: u64) -> impl Iterator<Item = (u64, u64)> {
    (0..size.div_ceil(8)).map(move |index| (index * 8, (size - index * 8).min(8)))
}

#[cfg(test)]
mod tests;
