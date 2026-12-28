//! Where a convention places what a declaration names.

use vlk_arch::arch::RegisterIndex;
use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_program::program::Returned;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{
    Abi, AbiIssue, AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing,
    RegisterClass, SignatureAbi, ValueAbi,
};

use super::words::{Placed, passed_as};

pub(crate) fn aapcs32_words(types: &FunctionTypes, abi: vlk_base::target::FloatAbi) -> bool {
    // A float left a float is one the VFP variant passes in a float register.
    let word = |ty: &CType| {
        let ty = passed_as(ty, abi);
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

/// The type a declaration gives the result. One of a structure whose place is not known, as
/// on a platform whose layouts are not read, tells nothing of the registers that return it:
/// the code does.
pub(crate) fn result_type(types: &FunctionTypes) -> Option<CType> {
    let unplaced = types.ret_aggregate_size.is_some() && callee_declaration(types).abi.is_err();
    types.ret.clone().filter(|_| !unplaced)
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
pub(crate) fn has_wide_scalar(types: &FunctionTypes) -> bool {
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

/// The declaration of a function of the type `function` as a call under `convention` in the
/// function that `types` declares sees it; none where the places of all it takes and returns
/// are not known.
pub(crate) fn pointed(
    image: &Image,
    types: &FunctionTypes,
    function: &CType,
    convention: Convention,
) -> Option<FunctionTypes> {
    let CType::Function {
        params,
        ret,
        variadic: false,
        ..
    } = function
    else {
        return None;
    };
    let layout = |ty: &CType| {
        super::undescribed::value_layout(ty, image.isa).or_else(|| {
            let unit = types.source.function.unit;
            vlk_loader::loader::dwarf::record_layout(image, unit, ty.record()?)
        })
    };
    let typed = |ty: &CType| Some((ty.clone(), layout(ty)?));
    let params = params.iter().map(|ty| {
        let (ty, layout) = typed(ty)?;
        Some((ty, Ok(layout)))
    });
    let params = params.collect::<Option<Vec<_>>>()?;
    let ret = if **ret == CType::Void {
        None
    } else {
        Some(typed(ret)?)
    };
    let abi = image.abi(convention);
    Some(super::undescribed::undescribed(params, ret, abi))
}

/// The registers that pass all a call of the function takes, integers and the address of a
/// result in memory; none where that needs another place.
pub(crate) fn integers_passed(
    types: &FunctionTypes,
    signature: &SignatureAbi,
) -> Option<Vec<RegisterIndex>> {
    let integer = |(_, ty): &(_, Option<CType>)| {
        ty.as_ref()
            .is_some_and(|ty| ty.integer().is_some() || ty.is_pointer())
    };
    if !types.params.iter().all(integer) {
        return None;
    }
    let address = signature.result.iter().filter_map(|value| {
        let Passing::Indirect { pointer, .. } = value.passing else {
            return None;
        };
        Some(Some(pointer))
    });
    let arguments = signature
        .arguments
        .iter()
        .map(|value| match &value.passing {
            Passing::Direct(pieces) => match &pieces[..] {
                [piece] => Some(piece.location),
                _ => None,
            },
            Passing::Indirect { .. } => None,
        });
    let mut registers = signature.convention.arguments().iter();
    let passed = address.chain(arguments).map(|place| match place? {
        AbiLocation::Register(register) => {
            registers.next().copied().filter(|next| *next == register)
        }
        AbiLocation::Stack(_) => None,
    });
    passed.collect()
}

/// The type of the integer or pointer the function is declared to take in `register`: where the
/// places of its parameters are not known, those before the first of another type have the
/// leading registers.
pub(crate) fn parameter_in(
    types: &FunctionTypes,
    convention: Convention,
    register: RegisterIndex,
) -> Option<&CType> {
    let integer = |ty: &&CType| ty.integer().is_some() || ty.is_pointer();
    let mut params = types
        .params
        .iter()
        .map(|(_, ty)| ty.as_ref().filter(integer));
    let position = match types.abi.and_then(|abi| places(types, abi)) {
        Ok(places) => places.arguments.iter().position(|value| {
            matches!(&value.passing, Passing::Direct(pieces)
                if pieces.iter().any(|piece| piece.location == AbiLocation::Register(register)))
        })?,
        // The address of a result in memory may come first.
        Err(_) if types.ret_aggregate_size.is_some() && convention.indirect_result().is_none() => {
            return None;
        }
        Err(_) => {
            let mut registers = convention.arguments().iter();
            let position = registers.position(|argument| *argument == register)?;
            params
                .clone()
                .take(position)
                .all(|ty| ty.is_some())
                .then_some(position)?
        }
    };
    params.nth(position)?
}

/// Whether the function is declared to take something in `register`: where the places of its
/// parameters are not known, each is taken to have one of the leading registers of integers.
pub(crate) fn passes_in(
    types: &FunctionTypes,
    convention: Convention,
    register: RegisterIndex,
) -> bool {
    let Ok(places) = types.abi.and_then(|abi| places(types, abi)) else {
        let mut leading = convention.arguments().iter().take(types.params.len());
        return leading.any(|argument| *argument == register);
    };
    let register = AbiLocation::Register(register);
    let pointer = |value: &ValueAbi| matches!(&value.passing, Passing::Indirect { pointer, .. } if *pointer == register);
    let direct = |value: &ValueAbi| {
        matches!(&value.passing, Passing::Direct(pieces)
            if pieces.iter().any(|piece| piece.location == register))
    };
    places.result.iter().any(pointer)
        || (places.arguments.iter()).any(|value| pointer(value) || direct(value))
}

/// Where a convention of 32-bit words places each parameter of the
/// declaration, and the register that passes the address of a result returned
/// in memory.
pub(crate) fn word_arguments(
    types: &FunctionTypes,
    floats: vlk_base::target::FloatAbi,
) -> Option<(Vec<Placed>, Option<RegisterIndex>)> {
    let abi = types
        .abi
        .ok()
        .filter(|abi| abi.convention.splits_wide_arguments())?;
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
        .map(|value| Placed::of(abi.convention, value))
        .collect::<Option<_>>()?;
    Some((placed, address))
}

/// The places of a convention of 32-bit words as the function's code reads
/// them: a structure on the stack word by word, and on ARM a float alone in its
/// double register from that register, one sharing it as a parameter of its own.
fn word_pieces(signature: &mut SignatureAbi) {
    use vlk_arch::arch::arm32::D0;
    let arm = signature.convention.platform() == Convention::Aapcs32;
    let single = |piece: &AbiPiece| match piece.location {
        AbiLocation::Register(register)
            if arm && piece.class == Some(RegisterClass::Simd) && piece.bytes == 4 =>
        {
            Some((register - D0) * 2 + RegisterIndex::from(piece.low / 4))
        }
        _ => None,
    };
    let taken: Vec<RegisterIndex> = signature
        .arguments
        .iter()
        .filter_map(|value| match &value.passing {
            Passing::Direct(pieces) => Some(pieces),
            Passing::Indirect { .. } => None,
        })
        .flatten()
        .filter_map(single)
        .collect();
    let split = |value: &mut ValueAbi, whole: &dyn Fn(RegisterIndex) -> bool| {
        let aggregate = value.aggregate;
        let Passing::Direct(pieces) = &mut value.passing else {
            return;
        };
        let words = pieces.iter().flat_map(|piece| {
            if let Some(number) = single(piece)
                && !whole(number)
            {
                return vec![AbiPiece {
                    location: AbiLocation::Register(vlk_ir::ir::SINGLE_PARAMETER_BASE + number),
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

/// How many words of the stack the parameters take that a function of `convention` is
/// declared with, where that is known.
pub(crate) fn own_words(
    image: &vlk_loader::loader::Image,
    convention: Convention,
    types: &vlk_loader::loader::dwarf::FunctionTypes,
) -> Option<usize> {
    if types.variadic || crate::conventions::declared::has_aggregate(types) {
        return None;
    }
    let params = types.params.iter().map(|(_, ty)| ty.clone());
    let params: Vec<CType> = params.collect::<Option<_>>()?;
    let places = crate::conventions::words::locations(
        image.isa,
        convention,
        image.float_abi,
        &params,
        None,
    )?;
    let word = usize::from(vlk_arch::arch::pointer_bytes(image.isa));
    Some(usize::from(crate::conventions::words::stack_bytes(&places)) / word)
}

pub(crate) fn of_type(ty: &CType) -> Returned {
    match ty {
        CType::Void => Returned::Nothing,
        CType::Int { bytes, .. } => Returned::Integer(*bytes),
        ty if ty.is_pointer() => Returned::Pointer,
        _ => Returned::Unknown,
    }
}
