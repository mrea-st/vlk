use vlk_loader::loader::dwarf::FunctionTypes;
use vlk_types::types::abi::{
    ClassifiedValue, LayoutKind, TypeLayout, ValueClass, alternatives, canonical, classify,
};
use vlk_types::types::{
    AbiIssue, AbiLocation, AbiPiece, AbiProfile, CType, Convention, DeclaredSignature, Passing,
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
    aapcs32_words(types, abi) || (has_aggregate(types) && aapcs32(types, abi).is_ok())
}

fn aggregate(layout: &TypeLayout) -> bool {
    matches!(
        layout.kind,
        LayoutKind::Array { .. } | LayoutKind::Struct(_) | LayoutKind::Union(_)
    )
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
            .any(|layout| layout.as_ref().is_ok_and(aggregate))
        || types
            .ret_layout
            .as_ref()
            .is_ok_and(|layout| layout.as_ref().is_some_and(aggregate))
}

pub(crate) fn declaration(
    types: &FunctionTypes,
    float_abi: vlk_base::target::FloatAbi,
) -> Option<DeclaredSignature> {
    if !has_aggregate(types) {
        return None;
    }
    if types.abi_profile == Ok(AbiProfile::Aapcs32) {
        return Some(aapcs32_declaration(types, float_abi));
    }
    Some(callee_declaration(types))
}

/// The declaration with where the ARM procedure call standard, in the
/// variant `float_abi` names, places each parameter and the result.
pub(crate) fn aapcs32_declaration(
    types: &FunctionTypes,
    float_abi: vlk_base::target::FloatAbi,
) -> DeclaredSignature {
    let mut signature = callee_declaration(types);
    signature.abi = aapcs32(types, float_abi);
    signature
}

/// A value the ARM standard passes: a scalar of its declared type, or the
/// composite its layout describes, with what classifying the layout found.
struct Aapcs32Value {
    classified: ClassifiedValue,
    composite: Option<crate::lift::pairs32::Composite>,
}

fn aapcs32_value(layout: &TypeLayout) -> Result<Aapcs32Value, AbiIssue> {
    let classified = classify(AbiProfile::Aapcs32, &canonical(layout)?)?;
    let composite = classified.aggregate.then(|| {
        let simd = match &classified.passing {
            ValueClass::Registers(pieces) => pieces
                .iter()
                .all(|piece| piece.class == RegisterClass::Simd)
                .then(|| (pieces[0].bytes, pieces.len())),
            _ => None,
        };
        crate::lift::pairs32::Composite {
            size: classified.size,
            alignment: classified.alignment,
            homogeneous: simd.and_then(|(bytes, count)| {
                let precision = match bytes {
                    4 => vlk_types::types::Precision::Single,
                    8 => vlk_types::types::Precision::Double,
                    _ => return None,
                };
                Some((precision, u8::try_from(count).ok()?))
            }),
        }
    });
    Ok(Aapcs32Value {
        classified,
        composite,
    })
}

/// Where the ARM standard places each parameter of the declaration, and
/// whether the result comes back in memory at an address passed first.
pub(crate) fn aapcs32_arguments(
    types: &FunctionTypes,
    float_abi: vlk_base::target::FloatAbi,
) -> Result<(Vec<crate::lift::pairs32::Placed>, bool), AbiIssue> {
    aapcs32_values(types, float_abi).map(|(_, _, placed, hidden)| (placed, hidden))
}

type Aapcs32Values = (
    Vec<Aapcs32Value>,
    Option<(Aapcs32Value, Option<Vec<crate::lift::pairs32::Piece>>)>,
    Vec<crate::lift::pairs32::Placed>,
    bool,
);

fn aapcs32_values(
    types: &FunctionTypes,
    float_abi: vlk_base::target::FloatAbi,
) -> Result<Aapcs32Values, AbiIssue> {
    use crate::lift::pairs32::{self, Argument};
    if types.abi_profile? != AbiProfile::Aapcs32 || types.variadic {
        return Err(AbiIssue::UnsupportedProfile);
    }
    if types.params.len() != types.param_layouts.len() {
        return Err(AbiIssue::UnknownLayout);
    }
    let mut values = Vec::with_capacity(types.params.len());
    for layout in &types.param_layouts {
        values.push(aapcs32_value(layout.as_ref().map_err(|issue| *issue)?)?);
    }
    let returned = match types.ret_layout.as_ref().map_err(|issue| *issue)? {
        Some(layout) => {
            let value = aapcs32_value(layout)?;
            let pieces = value
                .composite
                .as_ref()
                .map(|composite| pairs32::composite_result(float_abi, composite));
            Some((value, pieces))
        }
        None => None,
    };
    let hidden = matches!(returned, Some((_, Some(None))));
    let arguments = values
        .iter()
        .zip(&types.params)
        .map(|(value, (_, ty))| match &value.composite {
            Some(composite) => Ok(Argument::Composite(*composite)),
            None => ty
                .as_ref()
                .map(Argument::Scalar)
                .ok_or(AbiIssue::UnknownLayout),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let placed = pairs32::allocate(
        vlk_base::target::Isa::Arm32,
        vlk_types::types::Convention::Aapcs32,
        float_abi,
        &arguments,
        hidden,
        arguments.len(),
    )
    .ok_or(AbiIssue::UnsupportedType)?;
    let returned = returned.map(|(value, pieces)| (value, pieces.flatten()));
    Ok((values, returned, placed, hidden))
}

fn aapcs32(
    types: &FunctionTypes,
    float_abi: vlk_base::target::FloatAbi,
) -> Result<SignatureAbi, AbiIssue> {
    use crate::lift::pairs32::{self, Location, Placed, Word};
    let (values, returned, placed, hidden) = aapcs32_values(types, float_abi)?;
    // The function reads a float alone in its double register from that
    // register, and one sharing it as a parameter of its own.
    let singles: Vec<u8> = placed
        .iter()
        .flat_map(|placed| match placed {
            Placed::Scalar(Location::Float(first), false) => vec![*first],
            Placed::Composite(pieces) => pieces
                .iter()
                .filter_map(|piece| match piece.at {
                    Word::Single(single) => Some(single),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        })
        .collect();
    let single = |single: u8| {
        let shared = singles.contains(&(single ^ 1));
        if single.is_multiple_of(2) && !shared {
            vlk_arch::arch::arm32::D0 + u16::from(single / 2)
        } else {
            pairs32::SINGLE_PARAMETER_BASE + u16::from(single)
        }
    };
    let piece = |offset: u64, bytes: u64, at: Word| {
        let (location, class) = match at {
            Word::Core(register) => (
                AbiLocation::Register(register),
                Some(RegisterClass::Integer),
            ),
            Word::Single(number) => (
                AbiLocation::Register(single(number)),
                Some(RegisterClass::Simd),
            ),
            Word::Double(number) => (
                AbiLocation::Register(vlk_arch::arch::arm32::D0 + u16::from(number)),
                Some(RegisterClass::Simd),
            ),
            Word::Stack(offset) => (AbiLocation::Stack(offset), None),
        };
        AbiPiece {
            location,
            object_offset: offset,
            bytes,
            class,
        }
    };
    let arguments = values
        .iter()
        .zip(placed)
        .map(|(value, placed)| {
            let size = value.classified.size;
            let pieces = match placed {
                Placed::Composite(pieces) => pieces
                    .into_iter()
                    .map(|word| piece(word.offset, word.bytes, word.at))
                    .collect(),
                Placed::Scalar(location, pair) => match location {
                    Location::Register(register) if pair => vec![
                        piece(0, 4, Word::Core(register)),
                        piece(4, 4, Word::Core(register + 1)),
                    ],
                    Location::Register(register) | Location::Leading(register) => {
                        vec![piece(0, size, Word::Core(register))]
                    }
                    Location::Float(first) if pair => vec![piece(0, 8, Word::Double(first / 2))],
                    Location::Float(first) => vec![piece(0, size, Word::Single(first))],
                    Location::Stack(offset) => vec![piece(0, size, Word::Stack(offset))],
                    Location::Split(register, offset) => vec![
                        piece(0, 4, Word::Core(register)),
                        piece(4, 4, Word::Stack(offset)),
                    ],
                },
            };
            self::value(&value.classified, Passing::Direct(pieces))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result = match returned {
        None => None,
        Some((value, _)) if hidden => Some(self::value(
            &value.classified,
            Passing::Indirect {
                pointer: AbiLocation::Register(0),
                returned_pointer: None,
            },
        )?),
        Some((value, Some(pieces))) => Some(self::value(
            &value.classified,
            Passing::Direct(
                pieces
                    .into_iter()
                    .map(|word| match word.at {
                        // A result float is read from its half of the
                        // double register.
                        Word::Single(number) => AbiPiece {
                            location: AbiLocation::Register(
                                pairs32::SINGLE_PARAMETER_BASE + u16::from(number),
                            ),
                            object_offset: word.offset,
                            bytes: word.bytes,
                            class: Some(RegisterClass::Simd),
                        },
                        at => piece(word.offset, word.bytes, at),
                    })
                    .collect(),
            ),
        )?),
        Some((value, None)) => {
            let ty = types.ret.as_ref().ok_or(AbiIssue::UnknownLayout)?;
            let size = value.classified.size;
            let pieces = match pairs32::float_register(
                vlk_base::target::Isa::Arm32,
                &pairs32::passed_as(ty, float_abi),
            ) {
                Some(_) => vec![AbiPiece {
                    location: AbiLocation::Register(vlk_arch::arch::arm32::D0),
                    object_offset: 0,
                    bytes: size,
                    class: Some(RegisterClass::Simd),
                }],
                None => (0..size.div_ceil(4))
                    .map(|index| {
                        piece(
                            index * 4,
                            (size - index * 4).min(4),
                            Word::Core(index as u16),
                        )
                    })
                    .collect(),
            };
            Some(self::value(&value.classified, Passing::Direct(pieces))?)
        }
    };
    Ok(SignatureAbi {
        profile: AbiProfile::Aapcs32,
        arguments,
        result,
    })
}

/// The declarations of the functions `ir` calls directly that take or
/// return a structure or union: on 32-bit ARM any such, whose words the
/// calls pass, and on `AArch64` those returning one in the memory a call
/// passes in x8, whose other parameters are scalars.
pub(crate) fn callee_composites(
    program: &vlk_program::program::Program,
    ir: &vlk_ir::ir::FunctionIr,
) -> std::collections::BTreeMap<u64, DeclaredSignature> {
    let image = &program.image;
    let mut found = std::collections::BTreeMap::new();
    if !matches!(
        image.isa,
        vlk_base::target::Isa::Arm32 | vlk_base::target::Isa::AArch64
    ) {
        return found;
    }
    for stmt in ir.blocks.iter().flat_map(|block| &block.stmts) {
        let vlk_ir::ir::Stmt::Call {
            target: Some(target),
            through: None,
            convention,
            ..
        } = stmt
        else {
            continue;
        };
        if found.contains_key(target) {
            continue;
        }
        let Some(types) = crate::lift::pairs32::function_types(program, *target) else {
            continue;
        };
        if !has_aggregate(&types) {
            continue;
        }
        let signature = if image.isa == vlk_base::target::Isa::Arm32 {
            let abi = crate::lift::soft_float::declared_float_abi(image, *target, types.variadic);
            aapcs32_declaration(&types, abi)
        } else {
            callee_declaration(&types)
        };
        let Ok(abi) = &signature.abi else {
            continue;
        };
        if image.isa == vlk_base::target::Isa::AArch64
            && !(abi.result.as_ref().is_some_and(|result| {
                result.aggregate
                    && matches!(result.passing, Passing::Indirect {
                        pointer: AbiLocation::Register(register),
                        ..
                    } if convention.indirect_result() == Some(register))
            }) && abi.arguments.iter().all(|argument| {
                !argument.aggregate
                    && matches!(&argument.passing, Passing::Direct(pieces)
                        if pieces.iter().all(|piece| matches!(piece.location, AbiLocation::Register(_))))
            }))
        {
            continue;
        }
        found.insert(*target, signature);
    }
    found
}

pub(crate) fn callee_declaration(types: &FunctionTypes) -> DeclaredSignature {
    let abi = (|| {
        let profile = match types.abi_profile {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        if types.variadic {
            return Err(AbiIssue::UnsupportedProfile);
        }
        if types.params.len() != types.param_layouts.len()
            || types.params.iter().any(|(_, ty)| ty.is_none())
        {
            return Err(AbiIssue::UnknownLayout);
        }
        let arguments: Result<Vec<_>, _> = types.param_layouts.iter().cloned().collect();
        let result = match types.ret_layout.as_ref().map_err(|issue| *issue) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        if result.is_some() && types.ret.is_none() {
            return Err(AbiIssue::UnknownLayout);
        }
        let arguments = match arguments {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        allocate(profile, &arguments, result.as_ref())
    })();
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

pub(crate) fn convention(profile: AbiProfile) -> Convention {
    match profile {
        AbiProfile::SysV => Convention::SysV,
        AbiProfile::Aapcs64 => Convention::Aapcs64,
        AbiProfile::Win64 => Convention::Win64,
        AbiProfile::Aapcs32 => Convention::Aapcs32,
    }
}

fn value(classified: &ClassifiedValue, passing: Passing) -> Result<ValueAbi, AbiIssue> {
    let value = ValueAbi {
        aggregate: classified.aggregate,
        size: classified.size,
        alignment: classified.alignment,
        defined_bits: classified.defined_bits.clone(),
        passing,
    };
    if let Err(error) = value.validate() {
        return Err(error);
    }
    Ok(value)
}

fn rounded(value: u64, alignment: u64) -> Result<u64, AbiIssue> {
    value
        .checked_add(alignment - 1)
        .map(|value| value & !(alignment - 1))
        .ok_or(AbiIssue::UnknownLayout)
}

fn result_binding(profile: AbiProfile, classified: &ClassifiedValue) -> Result<ValueAbi, AbiIssue> {
    let passing = match &classified.passing {
        ValueClass::Registers(pieces) => {
            let integers: &[u16] = match profile {
                AbiProfile::SysV => &[0, 2],
                AbiProfile::Aapcs64 => &[0, 1],
                AbiProfile::Win64 | AbiProfile::Aapcs32 => &[0],
            };
            let floats: &[u16] = match profile {
                AbiProfile::SysV => &[18, 20],
                AbiProfile::Aapcs64 => &[32, 34, 36, 38],
                AbiProfile::Win64 => &[18],
                AbiProfile::Aapcs32 => &[],
            };
            let (mut integer, mut float) = (0, 0);
            let pieces: Result<Vec<_>, _> = pieces
                .iter()
                .map(|piece| {
                    let register = match match piece.class {
                        RegisterClass::Integer => {
                            let register = integers.get(integer).copied();
                            integer += 1;
                            register
                        }
                        RegisterClass::Simd => {
                            let register = floats.get(float).copied();
                            float += 1;
                            register
                        }
                    }
                    .ok_or(AbiIssue::UnsupportedType)
                    {
                        Ok(value) => value,
                        Err(error) => return Err(error),
                    };
                    Ok(AbiPiece {
                        location: AbiLocation::Register(register),
                        object_offset: piece.object_offset,
                        bytes: piece.bytes,
                        class: Some(piece.class),
                    })
                })
                .collect();
            let pieces = match pieces {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            Passing::Direct(pieces)
        }
        ValueClass::Memory | ValueClass::Indirect => Passing::Indirect {
            pointer: AbiLocation::Register(match profile {
                AbiProfile::SysV => 7,
                AbiProfile::Aapcs64 => 8,
                AbiProfile::Win64 => 1,
                AbiProfile::Aapcs32 => 0,
            }),
            returned_pointer: (!matches!(profile, AbiProfile::Aapcs64 | AbiProfile::Aapcs32))
                .then_some(0),
        },
    };
    value(classified, passing)
}

#[derive(Clone, PartialEq, Eq)]
struct Allocation {
    profile: AbiProfile,
    integer: usize,
    float: usize,
    position: usize,
    stack: u64,
}

impl Allocation {
    fn stack(&mut self, bytes: u64, alignment: u64) -> Result<AbiLocation, AbiIssue> {
        let bias = u64::from(self.profile == AbiProfile::SysV) * 8;
        let alignment = if self.profile == AbiProfile::Aapcs64 {
            alignment.clamp(8, 16)
        } else {
            alignment.max(8)
        };
        let lowered_stack = match self.stack.checked_sub(bias).ok_or(AbiIssue::UnknownLayout) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let aligned = match rounded(lowered_stack, alignment) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let offset = match aligned.checked_add(bias).ok_or(AbiIssue::UnknownLayout) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let rounded_size = match rounded(bytes, 8) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        self.stack = match offset
            .checked_add(rounded_size)
            .ok_or(AbiIssue::UnknownLayout)
        {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let value = match i64::try_from(offset).map_err(|_| AbiIssue::UnknownLayout) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        Ok(AbiLocation::Stack(value))
    }

    fn pointer(&mut self) -> Result<AbiLocation, AbiIssue> {
        let integers = convention(self.profile).arguments();
        if let Some(register) = integers.get(self.integer) {
            self.integer += 1;
            Ok(AbiLocation::Register(*register))
        } else {
            self.stack(8, 8)
        }
    }

    fn argument(&mut self, classified: &ClassifiedValue) -> Result<ValueAbi, AbiIssue> {
        if self.profile == AbiProfile::Win64 {
            return self.windows(classified);
        }
        let alignment = if self.profile == AbiProfile::Aapcs64 {
            classified.natural_alignment
        } else {
            classified.alignment
        };
        let passing = match &classified.passing {
            ValueClass::Indirect => {
                let hidden_pointer = match self.pointer() {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                Passing::Indirect {
                    pointer: hidden_pointer,
                    returned_pointer: None,
                }
            }
            ValueClass::Memory => {
                let location = match self.stack(classified.size, alignment) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                Passing::Direct(vec![AbiPiece {
                    location,
                    object_offset: 0,
                    bytes: classified.size,
                    class: None,
                }])
            }
            ValueClass::Registers(pieces) => {
                let integers = convention(self.profile).arguments();
                let floats = convention(self.profile).float_arguments();
                let integer_count = pieces
                    .iter()
                    .filter(|piece| piece.class == RegisterClass::Integer)
                    .count();
                let float_count = pieces.len() - integer_count;
                let next_integer = if self.profile == AbiProfile::Aapcs64
                    && integer_count > 0
                    && alignment >= 16
                {
                    self.integer.next_multiple_of(2)
                } else {
                    self.integer
                };
                if next_integer + integer_count <= integers.len()
                    && self.float + float_count <= floats.len()
                {
                    self.integer = next_integer;
                    Passing::Direct(
                        pieces
                            .iter()
                            .map(|piece| {
                                let register = match piece.class {
                                    RegisterClass::Integer => {
                                        let register = integers[self.integer];
                                        self.integer += 1;
                                        register
                                    }
                                    RegisterClass::Simd => {
                                        let register = floats[self.float];
                                        self.float += 1;
                                        register
                                    }
                                };
                                AbiPiece {
                                    location: AbiLocation::Register(register),
                                    object_offset: piece.object_offset,
                                    bytes: piece.bytes,
                                    class: Some(piece.class),
                                }
                            })
                            .collect(),
                    )
                } else {
                    if self.profile == AbiProfile::Aapcs64 {
                        if integer_count > 0 {
                            self.integer = integers.len();
                        }
                        if float_count > 0 {
                            self.float = floats.len();
                        }
                    }

                    let location = match self.stack(classified.size, alignment) {
                        Ok(value) => value,
                        Err(error) => return Err(error),
                    };
                    Passing::Direct(vec![AbiPiece {
                        location,
                        object_offset: 0,
                        bytes: classified.size,
                        class: None,
                    }])
                }
            }
        };
        value(classified, passing)
    }

    fn windows(&mut self, classified: &ClassifiedValue) -> Result<ValueAbi, AbiIssue> {
        let position = self.position;
        self.position += 1;
        let indirect = matches!(
            classified.passing,
            ValueClass::Indirect | ValueClass::Memory
        );
        let class = match &classified.passing {
            ValueClass::Registers(pieces) if pieces.len() == 1 => pieces[0].class,
            ValueClass::Registers(_) => return Err(AbiIssue::UnsupportedType),
            _ => RegisterClass::Integer,
        };
        let location = if position < 4 {
            let registers = if class == RegisterClass::Simd {
                Convention::Win64.float_arguments()
            } else {
                Convention::Win64.arguments()
            };
            AbiLocation::Register(registers[position])
        } else {
            match self.stack(8, 8) {
                Ok(value) => value,
                Err(error) => return Err(error),
            }
        };
        let passing = if indirect {
            Passing::Indirect {
                pointer: location,
                returned_pointer: None,
            }
        } else {
            Passing::Direct(vec![AbiPiece {
                location,
                object_offset: 0,
                bytes: classified.size,
                class: matches!(location, AbiLocation::Register(_)).then_some(class),
            }])
        };
        value(classified, passing)
    }
}

pub(crate) fn allocate(
    profile: AbiProfile,
    arguments: &[TypeLayout],
    returned: Option<&TypeLayout>,
) -> Result<SignatureAbi, AbiIssue> {
    // The ARM standard's places depend on the function's float variant.
    if profile == AbiProfile::Aapcs32 {
        return Err(AbiIssue::UnsupportedProfile);
    }
    let result = match returned
        .map(|layout| {
            let representative = match canonical(layout) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            let classified = match classify(profile, &representative) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            let binding = match result_binding(profile, &classified) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            let alternative_layouts = match alternatives(layout) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            for alternative in alternative_layouts {
                let classified = match classify(profile, &alternative) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                let alternative = match result_binding(profile, &classified) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                if !same_binding(&binding, &alternative) {
                    return Err(AbiIssue::UnknownLayout);
                }
            }
            Ok(binding)
        })
        .transpose()
    {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let hidden = result
        .as_ref()
        .is_some_and(|value| matches!(value.passing, Passing::Indirect { .. }));
    let mut allocation = Allocation {
        profile,
        integer: usize::from(hidden && profile == AbiProfile::SysV),
        float: 0,
        position: usize::from(hidden && profile == AbiProfile::Win64),
        stack: match profile {
            AbiProfile::SysV => 8,
            AbiProfile::Aapcs64 => 0,
            AbiProfile::Win64 => 40,
            AbiProfile::Aapcs32 => 0,
        },
    };
    let mut bindings = Vec::with_capacity(arguments.len());
    for layout in arguments {
        let before = allocation.clone();
        let representative = match canonical(layout) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let representative_class = match classify(profile, &representative) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let binding = match allocation.argument(&representative_class) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let alternatives = match alternatives(layout) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        for alternative in alternatives {
            let mut state = before.clone();
            let classified = match classify(profile, &alternative) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            let alternative = match state.argument(&classified) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            if !same_binding(&binding, &alternative) || state != allocation {
                return Err(AbiIssue::UnknownLayout);
            }
        }
        bindings.push(binding);
    }
    Ok(SignatureAbi {
        profile,
        arguments: bindings,
        result,
    })
}

fn same_binding(left: &ValueAbi, right: &ValueAbi) -> bool {
    left.aggregate == right.aggregate
        && left.size == right.size
        && left.defined_bits == right.defined_bits
        && left.passing == right.passing
}

#[cfg(test)]
mod tests;
