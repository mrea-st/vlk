//! Calls of functions whose 64-bit values are in two words, and what those functions take
//! and return.

mod callers;
pub(crate) mod inference;
mod stack_floats;
mod vfp;

use std::sync::Arc;
use vlk_arch::arch::RegisterIndex;

use vlk_base::target::{FloatAbi, Isa};
use vlk_ir::ir::{BinOp, Call, Expr, SINGLE_PARAMETER_BASE, Stmt};
use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::{self, FunctionTypes, UnitTypes};
use vlk_program::program::Program;
use vlk_types::types::{Abi, AbiIssue, CType, Convention, Precision};

use crate::conventions::runtime::callee_name;
use crate::conventions::undescribed::{homogeneous_structure, undescribed, wide_float_function};
use crate::conventions::words::{
    Location, Placed, Word, argument_register, declarable, declared_places, float_register,
    high_first, join, locations, passed_as, register_words, removes_result_address, result_pair,
    result_registers, scalar_layout, stack_bytes, stack_first, wide, word,
};

pub(crate) use callers::calls;
pub(crate) use vfp::{float, set_halves, singles_set};

pub(crate) const TEMPORARIES: [RegisterIndex; 4] = vlk_ir::ir::temporaries::PAIR_RESULTS;

pub(crate) fn types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    declared_types(program, address).or_else(|| inference::types(program, address))
}

pub(crate) fn definition_types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let image = program.image();
    let types = types(program, address)?;
    if image
        .functions
        .get(&address)
        .is_some_and(|function| function.is_import_stub())
        && !wide(&passed_as(
            &types.1,
            crate::conventions::runtime::float_abi_at(image, address),
        ))
    {
        return None;
    }
    Some(types)
}

/// A function's declaration with what its unit defines.
pub(crate) struct Declared {
    pub(crate) types: Arc<FunctionTypes>,
    pub(crate) unit: Arc<UnitTypes>,
}

/// What the debug information declares of the function at `address`, or
/// else, for an ARM function its code shows to return two to four floats
/// or doubles in VFP registers, a declaration that returns a structure of
/// them, as the standard returns such a homogeneous aggregate. One that
/// takes or returns floats of 16 bytes is declared as its name tells.
pub(crate) fn declared(program: &Program, address: u64) -> Option<Declared> {
    stated(program, address).or_else(|| homogeneous_result(program, address))
}

/// What [`declared`] finds outside the code.
pub(crate) fn stated(program: &Program, address: u64) -> Option<Declared> {
    let image = program.image();
    if let Some(types) = dwarf::function_types(image, address) {
        let unit = dwarf::unit_types(image, &types);
        return Some(Declared { types, unit });
    }
    let types = wide_float_function(image, address)?;
    Some(Declared {
        types: Arc::new(types),
        unit: Arc::new(UnitTypes::default()),
    })
}

/// The declaration alone of what [`declared`] finds.
pub(crate) fn function_types(program: &Program, address: u64) -> Option<Arc<FunctionTypes>> {
    dwarf::function_types(program.image(), address)
        .or_else(|| wide_float_function(program.image(), address).map(Arc::new))
        .or_else(|| homogeneous_result(program, address).map(|declared| declared.types))
}

fn homogeneous_result(program: &Program, address: u64) -> Option<Declared> {
    if program.image().isa != Isa::Arm32 {
        return None;
    }
    let declaration = inference::declaration(program, address, 2)?;
    let (precision, count) = declaration.homogeneous?;
    let image = program.image();
    let abi = image.abi(Convention::of(image.isa, image.format, false));
    Some(homogeneous_types(declaration.params, precision, count, abi))
}

/// A declaration with `params` that returns a structure of `count` members
/// of `precision`, which the structure's definition declares.
fn homogeneous_types(params: Vec<CType>, precision: Precision, count: u8, abi: Abi) -> Declared {
    let element = vfp::float(precision);
    let layout = scalar_layout(&element, 4).expect("a float");
    let (ret, unit) = homogeneous_structure(&element, &layout, count, abi.convention);
    let params = params.into_iter().map(|ty| {
        let layout = scalar_layout(&ty, 4).ok_or(AbiIssue::UnsupportedType);
        (ty, layout)
    });
    Declared {
        types: Arc::new(undescribed(params.collect(), Some(ret), abi)),
        unit: Arc::new(unit),
    }
}

/// A division of the ARM run-time ABI that returns the remainder after the
/// quotient.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RuntimeDivision {
    Word,
    Wide,
}

impl RuntimeDivision {
    pub(super) fn of(image: &Image, target: Option<u64>) -> Option<Self> {
        if image.isa != Isa::Arm32 {
            return None;
        }
        match callee_name(image, target?)?.0 {
            "__aeabi_idivmod" | "__aeabi_uidivmod" => Some(Self::Word),
            "__aeabi_ldivmod" | "__aeabi_uldivmod" => Some(Self::Wide),
            _ => None,
        }
    }
}

/// The registers of the low and the high word of the remainder of a
/// [`RuntimeDivision::Wide`].
pub(super) fn remainder_registers(image: &Image) -> (RegisterIndex, RegisterIndex) {
    let (low, high) = result_registers(image);
    (low + 2, high + 2)
}

/// The parameters that `types` declares and its result, where none is an aggregate and every
/// parameter has a type.
fn scalars(types: &FunctionTypes) -> Option<(Vec<CType>, Option<CType>)> {
    if crate::conventions::declared::has_aggregate(types) {
        return None;
    }
    let params = types.params.iter().map(|(_, ty)| ty.clone());
    Some((params.collect::<Option<_>>()?, types.ret.clone()))
}

/// The parameters and the result of the function at `address` where debug information or a
/// prototype declares every one of them, and none is an aggregate.
pub(super) fn declared_scalars(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let image = program.image();
    if let Some(types) = dwarf::function_types(image, address) {
        if types.variadic {
            return None;
        }
        let (params, ret) = scalars(&types)?;
        return Some((params, ret?));
    }
    let (name, outside) = callee_name(image, address)?;
    let prototype = if outside {
        vlk_prototypes::prototypes::for_image(name, image)
    } else {
        crate::analysis::runtime::declaration(program, address)
    }?;
    (!prototype.variadic).then(|| (prototype.params.clone(), prototype.ret.clone()))
}

pub(crate) fn declared_types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let image = program.image();
    if !vlk_arch::arch::register_pairs(image.isa) {
        return None;
    }
    let abi = crate::conventions::runtime::float_abi_at(image, address);
    declared_scalars(program, address)
        .filter(|(params, ret)| declarable(image.isa, abi, params, ret))
}

/// The places of the arguments of a call of the function at `target`. None
/// too where they do not take the bytes an i386 callee removes from the
/// stack: a local function may take in registers what its declaration has
/// on the stack.
fn call_locations(
    program: &Program,
    target: Option<u64>,
    convention: Convention,
    abi: FloatAbi,
    params: &[CType],
) -> Option<Vec<(Location, bool)>> {
    let image = program.image();
    let removed = target.and_then(|target| crate::lift::callee_cleanup(program, target));
    let locations = locations(image.isa, convention, abi, params, removed)?;
    let caller_may_remove = match convention {
        Convention::Stdcall => false,
        Convention::Regparm => true,
        // So does the caller of a local function that takes its words as `fastcall` does,
        // but it may give a wider value other places.
        Convention::Fastcall | Convention::Thiscall => params
            .iter()
            .take(convention.arguments().len())
            .all(|ty| !wide(ty) && ty.precision().is_none()),
        _ => return Some(locations),
    };
    if let Some(removed) = removed
        && stack_bytes(&locations) != removed
        && !(caller_may_remove && removed == 0)
        && !removes_result_address(convention, removed)
    {
        return None;
    }
    Some(locations)
}

/// Whether a call of the function at `address` lists its arguments in the
/// order of the function's declaration, floats among the integers.
#[must_use]
pub fn listed_as_declared(program: &Program, address: u64) -> bool {
    let image = program.image();
    let convention = crate::lift::convention_of(program, address);
    let abi = crate::conventions::runtime::float_abi_at(image, address);
    convention.splits_wide_arguments()
        && types(program, address)
            .map(|(params, _)| params)
            .or_else(|| inference::parameters(program, address))
            .is_some_and(|params| {
                call_locations(program, Some(address), convention, abi, &params).is_some()
            })
}

/// Gives a call the arguments and the result of a declared type, and
/// returns the statements that follow it.
pub(crate) fn declared_call(
    image: &Image,
    stmt: &mut Stmt,
    convention: Convention,
    abi: FloatAbi,
    params: &[CType],
    ret: &CType,
) -> Option<Vec<Stmt>> {
    let (locations, removed) = declared_places(image.isa, convention, abi, params, ret)?;
    let Call {
        kind,
        convention: called,
        args,
        ..
    } = stmt.call_mut()?;
    let values: Option<Vec<Expr>> = locations
        .into_iter()
        .map(|(location, pair)| location_value(image, *kind, convention, location, pair))
        .collect();
    *args = Some(values?);
    *called = convention;
    let mut after = Vec::new();
    if removed != 0 {
        after.push(crate::lift::stack_moved(image.isa, removed));
    }
    let ret = passed_as(ret, abi);
    if wide(&ret) {
        logical_result(stmt, 64);
        after.extend(split_result(image.isa, high_first(image)));
    } else if let Some(precision) = float_register(image.isa, &ret) {
        float_result(stmt, precision);
    }
    Some(after)
}

/// The argument registers that hold the two words of each double a function whose code is
/// `blocks` takes there, as far as its code alone shows.
pub(crate) fn doubles_in_registers(
    image: &Image,
    convention: Convention,
    blocks: &[vlk_ir::ir::Block],
) -> Vec<[RegisterIndex; 2]> {
    if !vlk_arch::arch::register_pairs(image.isa)
        || image.isa == Isa::Arm32 && image.float_abi.in_registers(8)
    {
        return Vec::new();
    }
    let registers = i64::from(register_words(convention));
    let first = stack_first(image.isa);
    stack_floats::arguments(image.isa, convention, blocks, &[], high_first(image))
        .into_iter()
        .filter(|(_, precision)| *precision == vlk_types::types::Precision::Double)
        .map(|(offset, _)| registers + (offset - first) / 4)
        .filter(|word| (0..registers - 1).contains(word))
        .map(|word| {
            [word, word + 1].map(|word| argument_register(convention, word as RegisterIndex))
        })
        .collect()
}

pub(super) fn call(program: &Program, caller: u64, target: Option<u64>, stmt: &mut Stmt) -> bool {
    let image = program.image();
    let Some(target) = target else { return false };
    let mut named = None;
    if let Some(types) = function_types(program, target)
        && (types.variadic || crate::conventions::declared::has_aggregate(&types))
    {
        if image
            .platform_abi()
            .is_ok_and(|abi| abi.convention.splits_wide_arguments())
        {
            return composite_call(image, target, &types, stmt);
        }
        named = Some(&types)
            .filter(|types| types.variadic)
            .and_then(|types| scalars(types));
        if named.is_none() && types.variadic && types.ret.as_ref().is_some_and(wide) {
            logical_result(stmt, 64);
            return true;
        }
    }
    let variadic = named.is_some();
    let own = crate::analysis::import_arguments::declared_by_call(program, stmt);
    let inferred = types(program, target).map(|(params, ret)| (params, Some(ret)));
    let (params, ret) = match named.or(own).or(inferred) {
        Some(types) => types,
        None => match inference::parameters(program, target) {
            Some(params) => (params, None),
            None if undeclared_wide_result(program, caller, target) => {
                logical_result(stmt, 64);
                return true;
            }
            None => return false,
        },
    };
    let abi = crate::conventions::runtime::float_abi_at(image, target);
    let Some(Call {
        kind,
        convention,
        args,
        floats_named,
        ..
    }) = stmt.call_mut()
    else {
        return false;
    };
    if !convention.splits_wide_arguments() {
        return false;
    }
    // A local i386 function may use other register arguments than its
    // convention's. The physical arguments recovered from its body stay, and
    // so do those the declaration does not place.
    let local = image.isa == Isa::I386
        && args.iter().flatten().any(
            |arg| matches!(arg, Expr::Reg { index, .. } if !convention.arguments().contains(index)),
        );
    let outside = args.iter().flatten().filter(|arg| {
        matches!(arg, Expr::Reg { index, .. } if convention.outside_arguments().contains(index))
    });
    let outside: Vec<Expr> = outside.cloned().collect();
    let values = call_locations(program, Some(target), *convention, abi, &params)
        .filter(|_| !local)
        .and_then(|locations| {
            locations
                .into_iter()
                .map(|(location, pair)| location_value(image, *kind, *convention, location, pair))
                .collect::<Option<Vec<_>>>()
        });
    if let Some(mut values) = values {
        if variadic {
            let registers = convention.arguments();
            values.extend(super::composites::further(
                args.take(),
                &values,
                None,
                registers,
            ));
        }
        values.extend(outside);
        *args = Some(values);
        *floats_named |= matches!(
            convention,
            Convention::O32 | Convention::Ilp32 | Convention::PowerPc
        );
    } else if image.isa != Isa::I386 {
        return false;
    }
    crate::analysis::import_arguments::join_doubles(program, stmt);
    let ret = ret.map(|ret| passed_as(&ret, abi));
    if ret.as_ref().is_some_and(wide) {
        logical_result(stmt, 64);
        return true;
    }
    if let Some(precision) = ret.and_then(|ret| float_register(image.isa, &ret)) {
        float_result(stmt, precision);
    }
    false
}

/// Whether `caller` or another function reads both result words of a
/// function whose code is not here and that nothing declares.
fn undeclared_wide_result(program: &Program, caller: u64, target: u64) -> bool {
    crate::lift::convention_of(program, target).splits_wide_arguments()
        && undeclared(program.image(), target)
        && callers::reads_high_result(program, caller, target)
}

/// Whether neither code nor a declaration tells what the function at
/// `target` returns. Of a function defined here, a caller that reads the
/// second result register is no evidence: it may know that the function
/// leaves that register alone.
fn undeclared(image: &Image, target: u64) -> bool {
    let defined = image
        .functions
        .get(&target)
        .is_some_and(|function| !function.is_import_stub());
    !defined
        && dwarf::function_types(image, target).is_none()
        // This helper leaves the remainder in the second register.
        && RuntimeDivision::of(image, Some(target)) != Some(RuntimeDivision::Word)
        && callee_name(image, target)
            .is_none_or(|(name, _)| vlk_prototypes::prototypes::for_image(name, image).is_none())
}

/// A call of a function that a convention of 32-bit words passes composites
/// to or has return one: each word
/// of a composite is an argument of its own, after the address of a result
/// returned in memory. A composite result in registers leaves those.
fn composite_call(image: &Image, target: u64, types: &FunctionTypes, stmt: &mut Stmt) -> bool {
    let abi = crate::conventions::runtime::declared_float_abi(image, target, types.variadic);
    let Some((placed, address)) = crate::conventions::declared::word_arguments(types, abi) else {
        return false;
    };
    let Ok(signature) = crate::conventions::declared::declared_with(types, abi).abi else {
        return false;
    };
    let Some(Call {
        kind,
        convention,
        args,
        outputs,
        clobbers,
        floats_named,
        ..
    }) = stmt.call_mut()
    else {
        return false;
    };
    let mut values = Vec::new();
    values.extend(address.map(|register| Expr::reg(register, 32)));
    for placed in placed {
        match placed {
            Placed::Scalar(..) | Placed::Address(_) => {
                let (location, pair) = match placed {
                    Placed::Scalar(location, pair) => (location, pair),
                    Placed::Address(location) => (location, false),
                    Placed::Composite(_) => unreachable!("matched above"),
                };
                let Some(value) = location_value(image, *kind, *convention, location, pair) else {
                    return false;
                };
                values.push(value);
            }
            Placed::Composite(pieces) => {
                for piece in pieces {
                    values.push(match piece.at {
                        Word::Core(register) => Expr::reg(register, 32),
                        Word::Whole(register) => {
                            result_register(*convention, register, piece.bytes)
                        }
                        Word::Single(single) => float_argument(single, false),
                        Word::Double(double) => float_argument(double * 2, true),
                        Word::Stack(offset) => {
                            let Some(offset) = kind.stack_offset(image.isa, *convention, offset)
                            else {
                                return false;
                            };
                            stack_word(image.isa, offset)
                        }
                    });
                }
            }
        }
    }
    if types.variadic {
        let result = signature.result.as_ref();
        let registers = convention.arguments();
        let further = super::composites::further(args.take(), &values, result, registers);
        values.extend(further);
    }
    *args = Some(values);
    *floats_named |= !convention.float_arguments().is_empty();
    let Some(result) = signature.result.filter(|value| value.aggregate) else {
        let ret = types.ret.as_ref().map(|ret| passed_as(ret, abi));
        if ret.as_ref().is_some_and(wide) {
            logical_result(stmt, 64);
            return true;
        }
        if let Some(precision) = ret.and_then(|ret| float_register(image.isa, &ret)) {
            float_result(stmt, precision);
        }
        return false;
    };
    let registers: Vec<RegisterIndex> = match &result.passing {
        vlk_types::types::Passing::Direct(pieces) => pieces
            .iter()
            .filter_map(|piece| match piece.location {
                vlk_types::types::AbiLocation::Register(register) => {
                    Some(match register.checked_sub(SINGLE_PARAMETER_BASE) {
                        Some(single) if single < 16 => vlk_arch::arch::arm32::D0 + single / 2,
                        _ => register,
                    })
                }
                vlk_types::types::AbiLocation::Stack(_) => None,
            })
            .collect(),
        vlk_types::types::Passing::Indirect {
            returned_pointer, ..
        } => returned_pointer.iter().copied().collect(),
    };
    outputs.clear();
    for register in registers {
        if outputs.iter().any(|output| output.register == register) {
            continue;
        }
        if let Some(clobbers) = clobbers {
            clobbers.insert(register);
        }
        outputs.push(vlk_ir::ir::CallOutput {
            register,
            dest: vlk_ir::ir::RegRef {
                index: register,
                width: 64,
            },
        });
    }
    false
}

/// The types the values of `unnamed` conversions are passed as: pointers
/// and a `long double` wider than a double as they are, other values as
/// integers of their bytes.
fn passed_conversions(
    image: &Image,
    unnamed: &[vlk_prototypes::prototypes::Conversion],
) -> impl Iterator<Item = CType> {
    // It is placed like an integer of its size, which on i386 does not hide what it is.
    let floats = image.isa == Isa::I386;
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    unnamed.iter().map(move |conversion| {
        if conversion.ty.is_pointer()
            || conversion.width.bytes(model) > 8
            || floats && conversion.floating()
        {
            conversion.ty.clone()
        } else {
            let signed = conversion.ty.integer().is_none_or(|(_, signed)| signed);
            CType::int(conversion.width.bytes(model), signed)
        }
    })
}

/// The types a call to a function that reads a format passes, where the
/// format's register or stack word holds the address of a constant one, which `held` tells:
/// the named parameters, then a value for each conversion that takes general registers or
/// the stack.
pub(crate) fn format_types(
    image: &Image,
    stmt: &vlk_ir::ir::Stmt,
    held: impl FnOnce(&Expr) -> Option<u64>,
) -> Option<(Vec<CType>, CType)> {
    let vlk_ir::ir::Call {
        target,
        kind,
        convention,
        ..
    } = stmt.call()?;
    let prototype = match target {
        Some(target) => callee_name(image, *target)
            .filter(|(_, outside)| *outside)
            .and_then(|(name, _)| vlk_prototypes::prototypes::for_image(name, image)),
        None => vlk_prototypes::prototypes::called(image, stmt),
    }?;
    let places = locations(
        image.isa,
        *convention,
        image.float_abi,
        &prototype.params,
        None,
    )?;
    let place = match places.get(prototype.format?)?.0 {
        Location::Register(register) => Expr::reg(register, 64),
        Location::Stack(offset) => stack_word(
            image.isa,
            kind.stack_offset(image.isa, *convention, offset)?,
        ),
        _ => return None,
    };
    let format = crate::lift::format_string(image, held(&place)?)?;
    let unnamed = vlk_prototypes::prototypes::placed_conversions(
        &format,
        prototype.scans,
        vlk_prototypes::prototypes::Dialect::of(image),
        *convention,
        vlk_arch::arch::DataModel::of(image.isa, image.format),
    )?;
    let in_words: Vec<_> = unnamed
        .into_iter()
        .filter(|conversion| {
            convention.unnamed_floats_take_integer_places() || !conversion.floating()
        })
        .collect();
    let params = prototype
        .params
        .iter()
        .cloned()
        .chain(passed_conversions(image, &in_words))
        .collect();
    Some((params, prototype.ret.clone()))
}

/// The value of an argument at `location`, both words of it where `pair`
/// is set.
fn location_value(
    image: &Image,
    kind: vlk_types::types::CallKind,
    convention: vlk_types::types::Convention,
    location: Location,
    pair: bool,
) -> Option<Expr> {
    Some(match location {
        Location::Register(register) => {
            if pair {
                let first = Expr::reg(register, 32);
                let second = Expr::reg(convention.register_after(register), 32);
                if high_first(image) {
                    join(second, first)
                } else {
                    join(first, second)
                }
            } else {
                Expr::reg(register, 32)
            }
        }
        Location::Split(register, offset) => {
            let offset = kind.stack_offset(image.isa, convention, offset)?;
            join(Expr::reg(register, 32), stack_word(image.isa, offset))
        }
        Location::Float(first) => float_argument(first, pair),
        Location::Whole(register) if pair || convention == Convention::PowerPc => {
            Expr::reg(register, 64)
        }
        Location::Whole(register) => word(Expr::reg(register, 64)),
        Location::Stack(offset) => {
            let offset = kind.stack_offset(image.isa, convention, offset)?;
            if pair {
                let high = offset.checked_add(4)?;
                let (first, second) = (stack_word(image.isa, offset), stack_word(image.isa, high));
                if high_first(image) {
                    join(second, first)
                } else {
                    join(first, second)
                }
            } else {
                stack_word(image.isa, offset)
            }
        }
    })
}

/// The value a result piece of `bytes` in `register` reads as at a return:
/// a register holds a word in its low 32 bits, and under the ARM standard a
/// float in a single register is half of its double register. A
/// `PowerPC` register holds a float as a double.
pub(crate) fn result_register(
    profile: vlk_types::types::Convention,
    register: RegisterIndex,
    bytes: u64,
) -> Expr {
    use vlk_types::types::Convention;
    if profile == Convention::Elfv2 && bytes == 4 && register >= vlk_arch::arch::powerpc::F0 {
        return crate::lift::powerpc::to_single(Expr::reg(register, 64));
    }
    if !profile.splits_wide_arguments() {
        return Expr::reg(register, 64);
    }
    match register.checked_sub(SINGLE_PARAMETER_BASE) {
        Some(single) if single < 16 => float_argument(single as u8, false),
        _ if bytes <= 4 => word(Expr::reg(register, 64)),
        _ => Expr::reg(register, 64),
    }
}

/// The bits of the float in the single register `first`, or of the double
/// in the double register it starts.
fn float_argument(first: u8, double: bool) -> Expr {
    let pair = Expr::reg(
        vlk_arch::arch::arm32::D0 + RegisterIndex::from(first / 2),
        64,
    );
    if double {
        pair
    } else if first.is_multiple_of(2) {
        word(pair)
    } else {
        word(Expr::bin(BinOp::Shr, pair, Expr::number(32)))
    }
}

/// A float result comes back in the first double register, a float in its
/// low half, the rest of which the call may leave any value: the call leaves
/// that and no core register's result.
fn float_result(stmt: &mut Stmt, precision: Precision) {
    let Some(Call {
        outputs, clobbers, ..
    }) = stmt.call_mut()
    else {
        return;
    };
    let register = vlk_arch::arch::arm32::D0;
    if let Some(clobbers) = clobbers {
        clobbers.insert(register);
    }
    outputs.clear();
    outputs.push(vlk_ir::ir::CallOutput {
        register,
        dest: vlk_ir::ir::RegRef {
            index: register,
            width: precision.bits(),
        },
    });
}

/// The single `value` as a float register of `convention` holds it.
pub(super) fn held_single(convention: Convention, value: Expr) -> Expr {
    match convention {
        Convention::PowerPc | Convention::Elfv2 => crate::lift::powerpc::to_double(value),
        Convention::Ilp32 | Convention::Lp64 => {
            Expr::bin(BinOp::Or, value, Expr::number(crate::lift::riscv64::BOXED))
        }
        _ => value,
    }
}

pub(crate) fn stack_word(isa: Isa, offset: i64) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
            Expr::number(offset as u64),
        )),
        width: 4,
        signed: false,
    }
}

fn logical_result(stmt: &mut Stmt, width: u8) {
    let Some(Call {
        outputs, clobbers, ..
    }) = stmt.call_mut()
    else {
        return;
    };
    // The logical result replaces the low register even if its physical word was preserved.
    if let Some(clobbers) = clobbers {
        clobbers.insert(0);
    }
    outputs.retain(|output| output.register == 0);
    if let Some(output) = outputs.first_mut() {
        output.dest.index = TEMPORARIES[3];
        output.dest.width = width;
    } else {
        outputs.push(vlk_ir::ir::CallOutput {
            register: 0,
            dest: vlk_ir::ir::RegRef {
                index: TEMPORARIES[3],
                width,
            },
        });
    }
}

/// The statements that take the place of the call `stmt` of the function at `target`: the
/// call with its arguments and its result as values, and the words of the result, and of
/// the remainder of a runtime division, in the registers the function leaves them in.
pub(super) fn split_call(
    program: &Program,
    caller: u64,
    target: Option<u64>,
    mut stmt: Stmt,
) -> Vec<Stmt> {
    let image = program.image();
    let pair = call(program, caller, target, &mut stmt);
    crate::analysis::soft_float::lower(image, target, &mut stmt);
    let division = RuntimeDivision::of(image, target)
        .filter(|division| pair || *division == RuntimeDivision::Word);
    let operands = division.and_then(|_| remainder_arguments(&mut stmt));
    let Some(operands) = operands else {
        let words = pair.then(|| split_result(image.isa, high_first(image)));
        return std::iter::once(stmt)
            .chain(words.into_iter().flatten())
            .collect();
    };
    let words = if division == Some(RuntimeDivision::Word) {
        logical_result(&mut stmt, 32);
        split_word_result().to_vec()
    } else {
        let mut words = split_result(image.isa, high_first(image)).to_vec();
        words.extend(split_remainder(remainder_registers(image)));
        words
    };
    let mut statements = operands.to_vec();
    statements.extend([stmt, remainder_value()]);
    statements.extend(words);
    statements
}

fn split_word_result() -> [Stmt; 2] {
    [
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 0,
                width: 64,
            },
            word(Expr::reg(TEMPORARIES[3], 64)),
        ),
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 1,
                width: 64,
            },
            word(Expr::reg(TEMPORARIES[2], 64)),
        ),
    ]
}

pub(crate) fn split_result(isa: Isa, high_first: bool) -> [Stmt; 2] {
    split_pair(TEMPORARIES[3], result_pair(isa, high_first))
}

/// The doubleword in `value` written to the `(low, high)` register pair.
fn split_pair(value: RegisterIndex, (low, high): (RegisterIndex, RegisterIndex)) -> [Stmt; 2] {
    let value = || Expr::reg(value, 64);
    let assign = |index, value| Stmt::assign(vlk_ir::ir::RegRef { index, width: 64 }, value);
    [
        assign(high, Expr::bin(BinOp::Shr, value(), Expr::number(32))),
        assign(low, word(value())),
    ]
}

/// Keeps the operands of a division in temporaries, for the remainder.
pub(super) fn remainder_arguments(stmt: &mut Stmt) -> Option<[Stmt; 2]> {
    let Some(Call {
        args: Some(args), ..
    }) = stmt.call_mut()
    else {
        return None;
    };
    let [left, right] = args.as_mut_slice() else {
        return None;
    };
    let captures = [
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: TEMPORARIES[0],
                width: 64,
            },
            std::mem::replace(left, Expr::reg(TEMPORARIES[0], 64)),
        ),
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: TEMPORARIES[1],
                width: 64,
            },
            std::mem::replace(right, Expr::reg(TEMPORARIES[1], 64)),
        ),
    ];
    Some(captures)
}

pub(super) fn remainder_value() -> Stmt {
    Stmt::assign(
        vlk_ir::ir::RegRef {
            index: TEMPORARIES[2],
            width: 64,
        },
        Expr::bin(
            BinOp::Sub,
            Expr::reg(TEMPORARIES[0], 64),
            Expr::bin(
                BinOp::Mul,
                Expr::reg(TEMPORARIES[3], 64),
                Expr::reg(TEMPORARIES[1], 64),
            ),
        ),
    )
}

pub(crate) fn split_remainder(registers: (RegisterIndex, RegisterIndex)) -> [Stmt; 2] {
    split_pair(TEMPORARIES[2], registers)
}
