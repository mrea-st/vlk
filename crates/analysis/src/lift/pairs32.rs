mod callers;
pub(crate) mod inference;
mod vfp;

use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, Stmt};
use vlk_loader::loader::{Image, NameSource};
use vlk_program::program::Program;
use vlk_types::types::{CType, Convention, Precision};

pub use vlk_ir::ir::{PARAMETER_BASE, SINGLE_PARAMETER_BASE};

pub(crate) const TEMPORARIES: [u16; 4] = vlk_ir::ir::temporaries::PAIR_RESULTS;

pub(crate) fn types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let image = &program.image;
    declared_types(image, address).or_else(|| inference::types(program, address))
}

pub(crate) fn definition_types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let image = &program.image;
    let Some(types) = types(program, address) else {
        return None;
    };
    if image
        .functions
        .get(&address)
        .is_some_and(|function| function.sources.contains(&NameSource::Plt))
        && !wide(&passed_as(
            &types.1,
            super::soft_float::float_abi_at(image, address),
        ))
    {
        return None;
    }
    Some(types)
}

/// What the debug information declares of the function at `address`, or
/// else, for an ARM function its code shows to return two to four floats
/// or doubles in VFP registers, a declaration that returns a structure of
/// them, as the standard returns such a homogeneous aggregate.
pub(crate) fn function_types(
    program: &Program,
    address: u64,
) -> Option<vlk_loader::loader::dwarf::FunctionTypes> {
    let image = &program.image;
    if let Some(types) = vlk_loader::loader::dwarf::function_types(image, address) {
        return Some(types);
    }
    if image.isa != Isa::Arm32 {
        return None;
    }
    let declaration = inference::declaration(program, address, 2)?;
    let (precision, count) = declaration.homogeneous?;
    Some(homogeneous_types(declaration.params, precision, count))
}

/// The layout of a scalar the inference gives a parameter.
fn scalar_layout(ty: &CType) -> vlk_types::types::abi::TypeLayout {
    use vlk_types::types::abi::{LayoutKind, TypeLayout};
    let (size, kind) = match ty.precision() {
        Some(precision) => (
            u64::from(precision.bits() / 8),
            LayoutKind::Float(precision),
        ),
        None => (if wide(ty) { 8 } else { 4 }, LayoutKind::Integer),
    };
    TypeLayout {
        size,
        alignment: Some(size),
        kind,
        trivial: true,
    }
}

/// A declaration with `params` that returns a structure of `count` members
/// of `precision`, which the structure's definition declares.
fn homogeneous_types(
    params: Vec<CType>,
    precision: Precision,
    count: u8,
) -> vlk_loader::loader::dwarf::FunctionTypes {
    use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
    let element = vfp::float(precision);
    let bytes = u64::from(precision.bits() / 8);
    let CType::Named(element_name) = &element else {
        unreachable!("a float type is named");
    };
    let structure = format!("vlk_{element_name}s{count}");
    let fields: Vec<String> = (0..count).map(|member| format!("f{member}")).collect();
    let size = bytes * u64::from(count);
    let count_params = params.len();
    let member_layout = scalar_layout(&element);
    let ret_layout = TypeLayout {
        size,
        alignment: Some(bytes),
        kind: LayoutKind::Struct(
            (0..u64::from(count))
                .map(|member| LayoutField {
                    bit_offset: member * bytes * 8,
                    bit_size: None,
                    defined: true,
                    layout: member_layout.clone(),
                })
                .collect(),
        ),
        trivial: true,
    };
    vlk_loader::loader::dwarf::FunctionTypes {
        globals: Vec::new(),
        locals: Vec::new(),
        registers: Vec::new(),
        param_layouts: params.iter().map(|ty| Ok(scalar_layout(ty))).collect(),
        param_aggregate_sizes: vec![None; params.len()],
        param_function_results: Vec::new(),
        params: params.into_iter().map(|ty| (None, Some(ty))).collect(),
        ret: Some(CType::Named(format!("struct {structure}"))),
        ret_aggregate_size: Some(size),
        variadic: false,
        members: fields
            .iter()
            .enumerate()
            .map(|(member, name)| vlk_types::types::Member {
                structure: structure.clone(),
                offset: member as i64 * bytes as i64,
                name: name.clone(),
                ty: element.clone(),
                width: bytes,
            })
            .collect(),
        embedded_members: Vec::new(),
        union_members: Vec::new(),
        definitions: vec![vlk_types::types::Definition {
            name: format!("struct {structure}"),
            members: fields
                .iter()
                .map(|name| format!("{element_name} {name};"))
                .collect(),
            fields,
            contains: Vec::new(),
            size,
            alignment: Some(bytes),
            compatible_profiles: vec![vlk_types::types::AbiProfile::Aapcs32],
        }],
        ret_layout: Ok(Some(ret_layout)),
        abi_profile: Ok(vlk_types::types::AbiProfile::Aapcs32),
        // No entry of debug information stands for it.
        source: vlk_types::types::calls::FunctionSource {
            function: vlk_types::types::calls::TypeSource { unit: 0, die: 0 },
            parameters: vec![None; count_params],
            result: None,
        },
    }
}

/// The name of the function at `address`, or of the symbol whose import
/// entry it is, and whether another module defines it.
pub(crate) fn callee_name(image: &Image, address: u64) -> Option<(&str, bool)> {
    let (name, outside) = symbol_name(image, address)?;
    // Windows puts an underscore before each C name on i386.
    let decorated = image.isa == Isa::I386
        && matches!(
            image.format,
            vlk_base::target::Format::Pe | vlk_base::target::Format::Coff
        );
    let helper = name
        .strip_prefix('_')
        .filter(|name| decorated && vlk_prototypes::prototypes::runtime(name).is_some());
    Some((helper.unwrap_or(name), outside))
}

fn symbol_name(image: &Image, address: u64) -> Option<(&str, bool)> {
    match image.functions.get(&address) {
        Some(function) => function
            .name
            .as_deref()
            .map(|name| (name, function.sources.contains(&NameSource::Plt))),
        None => image
            .imports
            .get(&address)
            .filter(|_| {
                image
                    .import_addends
                    .get(&address)
                    .is_none_or(|addend| *addend == 0)
            })
            .map(|name| (name.as_str(), true)),
    }
}

pub(crate) fn declared_types(image: &Image, address: u64) -> Option<(Vec<CType>, CType)> {
    if !vlk_arch::arch::register_pairs(image.isa) {
        return None;
    }
    if let Some(types) = vlk_loader::loader::dwarf::function_types(image, address) {
        if types.variadic || crate::analysis::abi::has_aggregate(&types) {
            return None;
        }
        let params: Option<Vec<CType>> = types.params.into_iter().map(|(_, ty)| ty).collect();
        let (Some(params), Some(ret)) = (params, types.ret) else {
            return None;
        };
        let abi = super::soft_float::float_abi_at(image, address);
        if declarable(image.isa, abi, &params, &ret) {
            return Some((params, ret));
        }
        return None;
    }
    let Some((name, outside)) = callee_name(image, address) else {
        return None;
    };
    let prototype = if outside {
        vlk_prototypes::prototypes::for_image(name, image)
            .or_else(|| vlk_prototypes::prototypes::runtime(name))
    } else {
        vlk_prototypes::prototypes::runtime(name)
    };
    if let Some(prototype) = prototype
        && !prototype.variadic
        && declarable(
            image.isa,
            super::soft_float::float_abi_at(image, address),
            &prototype.params,
            &prototype.ret,
        )
    {
        return Some((prototype.params.clone(), prototype.ret.clone()));
    }
    None
}

/// The integer whose bits carry a value of `ty` where the convention does
/// not pass it in a float register, and `ty` itself otherwise.
pub fn passed_as(ty: &CType, abi: vlk_base::target::FloatAbi) -> CType {
    match ty.precision() {
        Some(vlk_types::types::Precision::Single) if !abi.in_registers(4) => CType::U32,
        Some(vlk_types::types::Precision::Double) if !abi.in_registers(8) => CType::U64,
        _ => ty.clone(),
    }
}

/// What carries an argument of type `ty`: on i386, which passes every float on
/// the stack and returns it on the x87 stack, not as [`passed_as`] has it.
pub(crate) fn argument_as(isa: Isa, abi: vlk_base::target::FloatAbi, ty: &CType) -> CType {
    let abi = if isa == Isa::I386 {
        vlk_base::target::FloatAbi::Soft
    } else {
        abi
    };
    passed_as(ty, abi)
}

fn declarable(isa: Isa, abi: vlk_base::target::FloatAbi, params: &[CType], ret: &CType) -> bool {
    params
        .iter()
        .all(|ty| placeable(isa, &argument_as(isa, abi, ty)))
        && (placeable(isa, &passed_as(ret, abi))
            || isa == Isa::I386 && (ret.precision().is_some() || ret.is_long_double()))
}

fn supported(ty: &CType) -> bool {
    ty.is_pointer() || *ty == CType::Void || ty.integer().is_some_and(|(bits, _)| bits <= 64)
}

fn placeable(isa: Isa, ty: &CType) -> bool {
    supported(ty) || float_register(isa, ty).is_some() || o32_float(isa, ty).is_some()
}

pub fn wide(ty: &CType) -> bool {
    if let CType::Named(name) = ty {
        let name = name.trim();
        let longs = name
            .split_whitespace()
            .filter(|word| *word == "long")
            .count();
        return ty.integer().is_some_and(|(bits, _)| bits == 64)
            && (longs == 2
                || name.ends_with("64_t")
                || matches!(
                    name,
                    "i64" | "u64" | "intmax_t" | "uintmax_t" | "__int64" | "unsigned __int64"
                ));
    }
    ty.integer().is_some_and(|(bits, _)| bits == 64)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Location {
    Register(u16),
    Stack(i64),
    /// The low word in the register, the high word at the stack offset.
    Split(u16, i64),
    /// From the single float register of this number: a float in it alone, a
    /// double in it and the next, which make one double register.
    Float(u8),
    /// The whole float register o32 passes a leading float argument in.
    Leading(u16),
}

pub(super) fn register_words(convention: Convention) -> u16 {
    convention.arguments().len() as u16
}

pub(super) fn argument_register(convention: Convention, word: u16) -> u16 {
    convention.arguments()[usize::from(word)]
}

/// Where the first argument word past the registers lies, from the stack
/// pointer on entry: past the return address on i386, and on MIPS past the
/// space kept for the four register words.
pub(super) fn stack_first(isa: Isa) -> i64 {
    match isa {
        Isa::I386 => 4,
        Isa::Mips32 => 16,
        Isa::PowerPc => 8,
        _ => 0,
    }
}

/// The argument words, registers first and then the stack's, at which a
/// 64-bit value may begin, one bit each: any of the stack on i386, and of
/// the registers those another follows where they hold more than single
/// words; on RISC-V any register; elsewhere every second, as the stack's
/// are aligned to eight.
pub(super) fn pair_starts(isa: Isa, convention: Convention) -> u64 {
    match isa {
        Isa::I386 if convention == Convention::Regparm => !0b100,
        Isa::I386 => u64::MAX << register_words(convention),
        Isa::RiscV32 => 0x5555_5555_5555_55ff,
        _ => 0x5555_5555_5555_5555,
    }
}

/// The words at which a 64-bit value past the named arguments of a variadic
/// call may begin: on RISC-V an even register too, as it takes an aligned
/// pair; elsewhere those of a named one.
fn unnamed_pair_starts(isa: Isa, convention: Convention) -> u64 {
    match isa {
        Isa::RiscV32 => 0x5555_5555_5555_5555,
        _ => pair_starts(isa, convention),
    }
}

/// The places of the arguments of a call of the function at `target`. None
/// too where they do not take the bytes an i386 callee removes from the
/// stack: a local function may take in registers what its declaration has
/// on the stack.
fn call_locations(
    image: &Image,
    target: Option<u64>,
    convention: Convention,
    abi: vlk_base::target::FloatAbi,
    params: &[CType],
) -> Option<Vec<(Location, bool)>> {
    let removed = target.and_then(|target| super::callee_cleanup(image, target));
    let locations = locations(image.isa, convention, abi, params, removed)?;
    let caller_may_remove = match convention {
        Convention::Stdcall | Convention::Fastcall | Convention::Thiscall => false,
        Convention::Regparm => true,
        _ => return Some(locations),
    };
    if let Some(removed) = removed
        && stack_bytes(&locations) != removed
        && !(caller_may_remove && removed == 0)
    {
        return None;
    }
    Some(locations)
}

/// Whether a call of the function at `address` lists its arguments in the
/// order of the function's declaration, floats among the integers.
#[must_use]
pub fn listed_as_declared(image: &Image, address: u64) -> bool {
    let convention = super::convention_of(image, address);
    let abi = super::soft_float::float_abi_at(image, address);
    convention.splits_wide_arguments()
        && declared_types(image, address).is_some_and(|(params, _)| {
            call_locations(image, Some(address), convention, abi, &params).is_some()
        })
}

/// The bytes of the stack arguments at `locations` take.
fn stack_bytes(locations: &[(Location, bool)]) -> u16 {
    locations
        .iter()
        .map(|(location, pair)| match location {
            Location::Stack(_) if *pair => 8,
            Location::Stack(_) => 4,
            _ => 0,
        })
        .sum()
}

/// The places of the arguments of a function of a declared type, and the
/// bytes it removes from the stack. None where it takes or returns a
/// structure, or on i386 a floating-point value.
pub(crate) fn declared_places(
    isa: Isa,
    convention: Convention,
    abi: vlk_base::target::FloatAbi,
    params: &[CType],
    ret: &CType,
) -> Option<(Vec<(Location, bool)>, u16)> {
    if !placeable(isa, &passed_as(ret, abi)) {
        return None;
    }
    let params: Vec<CType> = params.iter().map(|ty| passed_as(ty, abi)).collect();
    let locations = locations(isa, convention, abi, &params, None)?;
    let removed = match convention {
        Convention::Stdcall | Convention::Fastcall | Convention::Thiscall => {
            stack_bytes(&locations)
        }
        _ => 0,
    };
    Some((locations, removed))
}

/// Gives a call the arguments and the result of a declared type, and
/// returns the statements that follow it.
pub(crate) fn declared_call(
    image: &Image,
    stmt: &mut Stmt,
    convention: Convention,
    abi: vlk_base::target::FloatAbi,
    params: &[CType],
    ret: &CType,
) -> Option<Vec<Stmt>> {
    let (locations, removed) = declared_places(image.isa, convention, abi, params, ret)?;
    let Stmt::Call {
        kind,
        convention: called,
        args,
        ..
    } = stmt
    else {
        return None;
    };
    let values: Option<Vec<Expr>> = locations
        .into_iter()
        .map(|(location, pair)| location_value(image, *kind, convention, location, pair))
        .collect();
    *args = Some(values?);
    *called = convention;
    let mut after = Vec::new();
    if removed != 0 {
        after.push(super::calls::stack_moved(image.isa, removed));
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

/// The places of parameters of the types `params`, of a function that
/// removes `removed` bytes from the stack where that is known.
///
/// i386 compilers differ in whether a word after a 64-bit value on the stack
/// still takes a register. None where that matters and `removed` does not tell.
pub(crate) fn locations(
    isa: Isa,
    convention: Convention,
    abi: vlk_base::target::FloatAbi,
    params: &[CType],
    removed: Option<u16>,
) -> Option<Vec<(Location, bool)>> {
    let arguments: Vec<_> = params.iter().map(Argument::Scalar).collect();
    let places = |after_pair| -> Option<Vec<(Location, bool)>> {
        allocate_with(
            isa,
            convention,
            abi,
            &arguments,
            false,
            arguments.len(),
            after_pair,
        )?
        .into_iter()
        .map(|placed| match placed {
            Placed::Scalar(location, pair) => Some((location, pair)),
            Placed::Composite(_) => None,
        })
        .collect()
    };
    let register = places(AfterPair::Register)?;
    if isa != Isa::I386 {
        return Some(register);
    }
    let stack = places(AfterPair::Stack)?;
    if register == stack {
        return Some(register);
    }
    [register, stack]
        .into_iter()
        .find(|places| Some(stack_bytes(places)) == removed)
}

/// Where a word goes that follows a 64-bit value on the stack while an i386
/// convention has registers left.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AfterPair {
    Register,
    Stack,
    Unknown,
}

/// A structure, union or array passed by value: its size, its alignment,
/// and when it is a homogeneous aggregate of one to four floats or doubles,
/// that precision and member count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Composite {
    pub size: u64,
    pub alignment: u64,
    pub homogeneous: Option<(Precision, u8)>,
}

pub(crate) enum Argument<'a> {
    Scalar(&'a CType),
    Composite(Composite),
}

/// Where a word of a composite value goes: a core register, a single or
/// double VFP register by number, or the stack at an offset from the
/// stack pointer on entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Word {
    Core(u16),
    Single(u8),
    Double(u8),
    Stack(i64),
}

/// The bytes of a composite at `offset` that one word, or one double
/// register, holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Piece {
    pub offset: u64,
    pub bytes: u64,
    pub at: Word,
}

pub(crate) enum Placed {
    Scalar(Location, bool),
    Composite(Vec<Piece>),
}

/// The places of the arguments in order, after the address of a result
/// returned in memory when `hidden_result` is set, the first `named` of
/// them named by the callee's declaration. Composites follow the ARM
/// procedure call standard, on other targets they have none.
pub(crate) fn allocate(
    isa: Isa,
    convention: Convention,
    abi: vlk_base::target::FloatAbi,
    arguments: &[Argument<'_>],
    hidden_result: bool,
    named: usize,
) -> Option<Vec<Placed>> {
    allocate_with(
        isa,
        convention,
        abi,
        arguments,
        hidden_result,
        named,
        AfterPair::Unknown,
    )
}

fn allocate_with(
    isa: Isa,
    convention: Convention,
    abi: vlk_base::target::FloatAbi,
    arguments: &[Argument<'_>],
    hidden_result: bool,
    named: usize,
    after_pair: AfterPair,
) -> Option<Vec<Placed>> {
    let registers = register_words(convention);
    let mut word = u16::from(hidden_result);
    // The words of the stack taken so far.
    let mut stack = 0u16;
    let mut vfp = Vfp::default();
    // The float registers left to o32, which passes the first two arguments
    // in them while they are floats; each takes its words all the same.
    let mut leading = vlk_types::types::Convention::O32.float_arguments().iter();
    let mut result = Vec::new();
    for (index, argument) in arguments.iter().enumerate() {
        let starts = if index < named {
            pair_starts(isa, convention)
        } else {
            unnamed_pair_starts(isa, convention)
        };
        let ty = match argument {
            Argument::Scalar(ty) => ty,
            Argument::Composite(composite) => {
                result.push(Placed::Composite(match isa {
                    Isa::Arm32 => {
                        composite_pieces(abi, composite, &mut word, &mut stack, &mut vfp)?
                    }
                    Isa::I386 => stack_pieces(composite, &mut stack)?,
                    _ => return None,
                }));
                continue;
            }
        };
        // Every convention of i386 passes a float on the stack, and what follows it
        // may still take a register.
        let on_stack = isa == Isa::I386 && ty.precision().is_some();
        let ty = &argument_as(isa, abi, ty);
        if let Some(precision) = float_register(isa, ty) {
            let double = precision == Precision::Double;
            match vfp.allocate(1, double) {
                Some(first) => result.push(Placed::Scalar(Location::Float(first), double)),
                None => {
                    if double {
                        stack += stack % 2;
                    }
                    result.push(Placed::Scalar(
                        Location::Stack(stack_first(isa) + i64::from(stack) * 4),
                        double,
                    ));
                    stack = stack.checked_add(if double { 2 } else { 1 })?;
                }
            }
            continue;
        }
        let float = o32_float(isa, ty);
        if (!supported(ty) && float.is_none()) || *ty == CType::Void {
            return None;
        }
        let pair = wide(ty) || float == Some(Precision::Double);
        let words = if pair { 2 } else { 1 };
        if float.is_none() {
            leading = [].iter();
        } else if let Some(register) = leading.next() {
            if pair {
                word += word % 2;
            }
            result.push(Placed::Scalar(Location::Leading(*register), pair));
            word += words;
            continue;
        }
        if word < registers && !on_stack {
            if pair && isa == Isa::I386 && convention != Convention::Regparm {
                match after_pair {
                    AfterPair::Register => {}
                    AfterPair::Stack => word = registers,
                    AfterPair::Unknown => return None,
                }
                result.push(Placed::Scalar(
                    Location::Stack(stack_first(isa) + i64::from(stack) * 4),
                    pair,
                ));
                stack = stack.checked_add(words)?;
                continue;
            }
            if pair && starts >> (word % 64) & 1 == 0 {
                word += 1;
            }
            // RISC-V passes the high word of a value that starts in the last
            // register in the first word of the stack.
            if pair && word + 1 == registers {
                if isa != Isa::RiscV32 {
                    return None;
                }
                result.push(Placed::Scalar(
                    Location::Split(argument_register(convention, word), stack_first(isa)),
                    pair,
                ));
                word = registers;
                stack = 1;
                continue;
            }
            if word < registers {
                result.push(Placed::Scalar(
                    Location::Register(argument_register(convention, word)),
                    pair,
                ));
                word += words;
                continue;
            }
        }
        if !on_stack {
            word = registers;
        }
        if pair && starts >> ((registers + stack) % 64) & 1 == 0 {
            stack += 1;
        }
        result.push(Placed::Scalar(
            Location::Stack(stack_first(isa) + i64::from(stack) * 4),
            pair,
        ));
        stack = stack.checked_add(words)?;
    }
    Some(result)
}

/// The words of a composite argument on i386, which passes every argument
/// on the stack: from the next word at its alignment.
fn stack_pieces(composite: &Composite, stack: &mut u16) -> Option<Vec<Piece>> {
    *stack = stack.next_multiple_of(u16::try_from(composite.alignment.div_ceil(4)).ok()?.max(1));
    let words = u16::try_from(composite.size.div_ceil(4)).ok()?;
    let pieces = (0..words)
        .map(|index| Piece {
            offset: u64::from(index) * 4,
            bytes: (composite.size - u64::from(index) * 4).min(4),
            at: Word::Stack(stack_first(Isa::I386) + i64::from(*stack + index) * 4),
        })
        .collect();
    *stack = stack.checked_add(words)?;
    Some(pieces)
}

/// The words of a composite argument on ARM: a homogeneous aggregate of
/// floats takes consecutive VFP registers where the variant passes its
/// members there, or else the stack; any other goes in core registers from
/// the next one, an even one when it is aligned to eight bytes, and what
/// does not fit continues on the stack while nothing is there yet.
fn composite_pieces(
    abi: vlk_base::target::FloatAbi,
    composite: &Composite,
    word: &mut u16,
    stack: &mut u16,
    vfp: &mut Vfp,
) -> Option<Vec<Piece>> {
    let words = u16::try_from(composite.size.div_ceil(4)).ok()?;
    let piece = |index: u16, at: Word| Piece {
        offset: u64::from(index) * 4,
        bytes: (composite.size - u64::from(index) * 4).min(4),
        at,
    };
    let on_stack = |stack: &mut u16, first: u16, aligned: bool| -> Option<Vec<Piece>> {
        if aligned {
            *stack += *stack % 2;
        }
        let pieces = (first..words)
            .map(|index| {
                piece(
                    index,
                    Word::Stack((i64::from(*stack) + i64::from(index - first)) * 4),
                )
            })
            .collect();
        *stack = stack.checked_add(words - first)?;
        Some(pieces)
    };
    if let Some((precision, count)) = composite.homogeneous
        && abi.in_registers(u64::from(precision.bits() / 8))
    {
        let double = precision == Precision::Double;
        return match vfp.allocate(count, double) {
            Some(first) => Some(
                (0..count)
                    .map(|member| {
                        let bytes = u64::from(precision.bits() / 8);
                        Piece {
                            offset: u64::from(member) * bytes,
                            bytes,
                            at: if double {
                                Word::Double(first / 2 + member)
                            } else {
                                Word::Single(first + member)
                            },
                        }
                    })
                    .collect(),
            ),
            None => on_stack(stack, 0, double),
        };
    }
    let aligned = composite.alignment >= 8;
    if *word < 4 {
        if aligned {
            *word += *word % 2;
        }
        if words <= 4 - *word {
            let pieces = (0..words)
                .map(|index| piece(index, Word::Core(*word + index)))
                .collect();
            *word += words;
            return Some(pieces);
        }
        if *word < 4 && *stack == 0 {
            let first = 4 - *word;
            let mut pieces: Vec<_> = (0..first)
                .map(|index| piece(index, Word::Core(*word + index)))
                .collect();
            pieces.extend(on_stack(stack, first, false)?);
            *word = 4;
            return Some(pieces);
        }
    }
    *word = 4;
    on_stack(stack, 0, aligned)
}

/// Where a composite result comes back on ARM: a homogeneous aggregate in
/// the first VFP registers where the variant passes its members there, one
/// of up to four bytes in r0, and any other in memory at an address the
/// caller passes in r0, `None`.
pub(crate) fn composite_result(
    abi: vlk_base::target::FloatAbi,
    composite: &Composite,
) -> Option<Vec<Piece>> {
    if let Some((precision, count)) = composite.homogeneous
        && abi.in_registers(u64::from(precision.bits() / 8))
    {
        let bytes = u64::from(precision.bits() / 8);
        return Some(
            (0..count)
                .map(|member| Piece {
                    offset: u64::from(member) * bytes,
                    bytes,
                    at: if precision == Precision::Double {
                        Word::Double(member)
                    } else {
                        Word::Single(member)
                    },
                })
                .collect(),
        );
    }
    (composite.size <= 4).then(|| {
        vec![Piece {
            offset: 0,
            bytes: composite.size,
            at: Word::Core(0),
        }]
    })
}

/// The precision of a float `ty` that goes in float registers, which on
/// these targets only ARM's VFP variant of its procedure call standard
/// places here: a float that [`passed_as`] leaves a float.
pub(crate) fn float_register(isa: Isa, ty: &CType) -> Option<Precision> {
    if isa == Isa::Arm32 {
        ty.precision()
    } else {
        None
    }
}

/// The precision of a float `ty` that o32 passes in the words of its
/// arguments, the first ones in float registers instead: a float that
/// [`passed_as`] leaves a float.
pub(crate) fn o32_float(isa: Isa, ty: &CType) -> Option<Precision> {
    if isa == Isa::Mips32 {
        ty.precision()
    } else {
        None
    }
}

/// The single registers s0 to s15 a call passes floats in, one bit each,
/// set while free. Doubles take the lowest free aligned pairs, floats the
/// lowest free registers, which may be ones a double's alignment skipped;
/// once one goes on the stack, every later one does too.
#[derive(Clone, Copy)]
struct Vfp(u16);

impl Default for Vfp {
    fn default() -> Self {
        Self(u16::MAX)
    }
}

impl Vfp {
    /// The first single register of `count` free floats, or doubles when
    /// `double` is set, in a row.
    fn allocate(&mut self, count: u8, double: bool) -> Option<u8> {
        let singles = u32::from(count) * if double { 2 } else { 1 };
        let taken = u16::try_from((1u32 << singles) - 1).ok()?;
        let first = (0..=16u32.checked_sub(singles)?)
            .step_by(if double { 2 } else { 1 })
            .find(|first| self.0 >> first & taken == taken);
        match first {
            Some(first) => {
                self.0 &= !(taken << first);
                Some(first as u8)
            }
            None => {
                self.0 = 0;
                None
            }
        }
    }
}

pub(crate) fn high_first(image: &Image) -> bool {
    image.byte_order() == Some(object::Endianness::Big)
}

pub(crate) fn result_registers(image: &Image) -> (u16, u16) {
    result_pair(image.isa, high_first(image))
}

fn result_pair(isa: Isa, high_first: bool) -> (u16, u16) {
    match (isa, high_first) {
        (Isa::I386, _) => (0, 2),
        (_, true) => (1, 0),
        (_, false) => (0, 1),
    }
}

pub fn join(low: Expr, high: Expr) -> Expr {
    Expr::bin(
        BinOp::Or,
        super::arm32::low(low),
        Expr::bin(BinOp::Shl, super::arm32::low(high), Expr::constant(32)),
    )
}

pub(super) fn call(program: &Program, target: Option<u64>, stmt: &mut Stmt) -> bool {
    let image = &program.image;
    let Some(target) = target else { return false };
    if image.isa == Isa::Arm32
        && let Some(types) = function_types(program, target)
        && crate::analysis::abi::has_aggregate(&types)
    {
        return composite_call(image, target, &types, stmt);
    }
    let inferred = types(program, target);
    let (params, ret) = match inferred {
        Some((params, ret)) => (params, Some(ret)),
        None => match inference::parameters(program, target) {
            Some(params) => (params, None),
            None if undeclared_wide_result(program, target) => {
                logical_result(stmt, 64);
                return true;
            }
            None => return false,
        },
    };
    let abi = super::soft_float::float_abi_at(image, target);
    let Stmt::Call {
        kind,
        convention,
        args,
        floats_named,
        ..
    } = stmt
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
    let values = call_locations(image, Some(target), *convention, abi, &params)
        .filter(|_| !local)
        .and_then(|locations| {
            locations
                .into_iter()
                .map(|(location, pair)| location_value(image, *kind, *convention, location, pair))
                .collect::<Option<Vec<_>>>()
        });
    if values.is_some() {
        *args = values;
        *floats_named |= *convention == Convention::O32;
    } else if image.isa != Isa::I386 {
        return false;
    }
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

/// Whether callers read both result words of a function of another module
/// that nothing declares. Of a function defined here that would be no
/// evidence: a caller may know that it leaves the second register alone.
fn undeclared_wide_result(program: &Program, target: u64) -> bool {
    let image = &program.image;
    let defined = image
        .functions
        .get(&target)
        .is_some_and(|function| !function.sources.contains(&NameSource::Plt));
    if defined
        || !super::convention_of(image, target).splits_wide_arguments()
        || vlk_loader::loader::dwarf::function_types(image, target).is_some()
    {
        return false;
    }
    let Some((name, _)) = callee_name(image, target) else {
        return false;
    };
    // This helper leaves the remainder in the second register.
    !matches!(name, "__aeabi_idivmod" | "__aeabi_uidivmod")
        && vlk_prototypes::prototypes::for_image(name, image).is_none()
        && callers::reads_high_result(program, target)
}

/// A call of a function the ARM standard passes composites to: each word
/// of a composite is an argument of its own, after the address of a result
/// returned in memory. A composite result in registers leaves those.
fn composite_call(
    image: &Image,
    target: u64,
    types: &vlk_loader::loader::dwarf::FunctionTypes,
    stmt: &mut Stmt,
) -> bool {
    let abi = super::soft_float::declared_float_abi(image, target, types.variadic);
    let Ok((placed, hidden)) = crate::analysis::abi::aapcs32_arguments(types, abi) else {
        return false;
    };
    let Ok(signature) = crate::analysis::abi::aapcs32_declaration(types, abi).abi else {
        return false;
    };
    let Stmt::Call {
        kind,
        convention,
        args,
        outputs,
        clobbers,
        ..
    } = stmt
    else {
        return false;
    };
    let mut values = Vec::new();
    if hidden {
        values.push(Expr::reg(0, 32));
    }
    for placed in placed {
        match placed {
            Placed::Scalar(location, pair) => {
                let Some(value) = location_value(image, *kind, *convention, location, pair) else {
                    return false;
                };
                values.push(value);
            }
            Placed::Composite(pieces) => {
                for piece in pieces {
                    values.push(match piece.at {
                        Word::Core(register) => Expr::reg(register, 32),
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
    *args = Some(values);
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
    let registers: Vec<u16> = match &result.passing {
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
        vlk_types::types::Passing::Indirect { .. } => Vec::new(),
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

/// The arguments of a call, under a convention that splits 64-bit values
/// into words, of a variadic function that names `named` and is passed
/// `unnamed` after them: a value of 8 bytes from its pair of words, as the
/// convention aligns them past the named ones, and a floating-point one
/// among them as its bits.
/// The types the values of `unnamed` conversions are passed as: pointers
/// and a `long double` wider than a double as they are, other values as
/// integers of their bytes.
fn passed_conversions(
    image: &Image,
    unnamed: &[vlk_prototypes::prototypes::Conversion],
) -> impl Iterator<Item = CType> {
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    unnamed.iter().map(move |conversion| {
        if conversion.ty.is_pointer() || conversion.width.bytes(model) > 8 {
            conversion.ty.clone()
        } else {
            let signed = conversion.ty.integer().is_none_or(|(_, signed)| signed);
            CType::int(conversion.width.bytes(model), signed)
        }
    })
}

/// The types a call to a function that reads a format passes, where the
/// format's register holds the address of a constant one: the named
/// parameters, then a value for each conversion that takes general
/// registers or the stack.
pub(crate) fn format_types(
    image: &Image,
    stmt: &vlk_ir::ir::Stmt,
    held: impl Fn(u16) -> Option<u64>,
) -> Option<(Vec<CType>, CType)> {
    let vlk_ir::ir::Stmt::Call {
        target, convention, ..
    } = stmt
    else {
        return None;
    };
    let prototype = match target {
        Some(target) => callee_name(image, *target)
            .filter(|(_, outside)| *outside)
            .and_then(|(name, _)| vlk_prototypes::prototypes::for_image(name, image)),
        None => vlk_prototypes::prototypes::called(image, stmt),
    }?;
    let register = convention.arguments().get(prototype.format?).copied()?;
    let format = crate::ssa::c_string(image, held(register)?)?;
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

pub(crate) fn variadic_arguments(
    image: &Image,
    kind: vlk_types::types::CallKind,
    convention: vlk_types::types::Convention,
    named: &[CType],
    unnamed: &[vlk_prototypes::prototypes::Conversion],
) -> Option<Vec<Expr>> {
    if !convention.splits_wide_arguments() {
        return None;
    }
    let model = vlk_arch::arch::DataModel::of(image.isa, image.format);
    // A double takes the next float register apart from the others. Past
    // them it is on the stack among the words there, which is not placed.
    let mut floats = convention.float_arguments().iter();
    let mut in_floats = vec![None; named.len() + unnamed.len()];
    if !convention.unnamed_floats_take_integer_places() {
        for (value, conversion) in in_floats[named.len()..].iter_mut().zip(unnamed) {
            if conversion.floating() {
                if conversion.width.bytes(model) > 8 {
                    return None;
                }
                *value = Some(Expr::reg(*floats.next()?, 64));
            }
        }
    }
    let unnamed: Vec<_> = in_floats[named.len()..]
        .iter()
        .zip(unnamed)
        .filter(|(value, _)| value.is_none())
        .map(|(_, conversion)| conversion.clone())
        .collect();
    let params: Vec<CType> = named
        .iter()
        .cloned()
        .chain(passed_conversions(image, &unnamed))
        .collect();
    // A `long double` wider than a double is passed in the words of its
    // bytes, aligned as the target aligns it.
    let long_double = Composite {
        size: u64::from(model.long_double),
        alignment: if model.long_double == 16 { 16 } else { 4 },
        homogeneous: None,
    };
    let arguments: Vec<_> = params
        .iter()
        .enumerate()
        .map(|(index, ty)| match index.checked_sub(named.len()) {
            Some(unnamed_index) if unnamed[unnamed_index].width.bytes(model) > 8 => {
                Argument::Composite(long_double)
            }
            _ => Argument::Scalar(ty),
        })
        .collect();
    let placed = allocate(
        image.isa,
        convention,
        vlk_base::target::FloatAbi::Soft,
        &arguments,
        false,
        named.len(),
    )?;
    let mut placed = placed.into_iter().map(|placed| match placed {
        Placed::Scalar(location, pair) => location_value(image, kind, convention, location, pair),
        Placed::Composite(pieces) => {
            let words = pieces
                .iter()
                .map(|piece| match piece.at {
                    Word::Stack(offset) => Some(stack_word(
                        image.isa,
                        kind.stack_offset(image.isa, convention, offset)?,
                    )),
                    Word::Core(_) | Word::Single(_) | Word::Double(_) => None,
                })
                .collect::<Option<Vec<_>>>()?;
            super::calls::long_double(image.isa, words)
        }
    });
    in_floats
        .into_iter()
        .map(|value| value.or_else(|| placed.next().flatten()))
        .collect()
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
        Location::Leading(register) if pair => Expr::reg(register, 64),
        Location::Leading(register) => super::arm32::low(Expr::reg(register, 64)),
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
/// under the ARM standard a float in a single register is half of its
/// double register, and a word of a core register its low 32 bits.
pub(crate) fn result_register(
    profile: vlk_types::types::AbiProfile,
    register: u16,
    bytes: u64,
) -> Expr {
    if profile != vlk_types::types::AbiProfile::Aapcs32 {
        return Expr::reg(register, 64);
    }
    match register.checked_sub(SINGLE_PARAMETER_BASE) {
        Some(single) if single < 16 => float_argument(single as u8, false),
        _ if bytes <= 4 => super::arm32::low(Expr::reg(register, 64)),
        _ => Expr::reg(register, 64),
    }
}

/// The bits of the float in the single register `first`, or of the double
/// in the double register it starts.
fn float_argument(first: u8, double: bool) -> Expr {
    let pair = Expr::reg(vlk_arch::arch::arm32::D0 + u16::from(first / 2), 64);
    if double {
        pair
    } else if first.is_multiple_of(2) {
        super::arm32::low(pair)
    } else {
        super::arm32::low(Expr::bin(BinOp::Shr, pair, Expr::constant(32)))
    }
}

/// A float result comes back in the first double register, a float in its
/// low half, the rest of which the call may leave any value: the call leaves
/// that and no core register's result.
fn float_result(stmt: &mut Stmt, precision: Precision) {
    let Stmt::Call {
        outputs, clobbers, ..
    } = stmt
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

/// The precision of an argument of type `ty` that a call passes as the bits
/// of a float: in integer registers where the convention passes no float in
/// float registers, or in ARM's or o32's float registers.
pub(crate) fn argument_bits(
    isa: Isa,
    abi: vlk_base::target::FloatAbi,
    ty: &CType,
) -> Option<Precision> {
    let passed = argument_as(isa, abi, ty);
    ty.precision().filter(|_| {
        passed != *ty || float_register(isa, &passed).is_some() || o32_float(isa, &passed).is_some()
    })
}

pub(crate) fn stack_word(isa: Isa, offset: i64) -> Expr {
    Expr::Load {
        addr: Box::new(Expr::bin(
            BinOp::Add,
            Expr::reg(vlk_arch::arch::stack_pointer(isa), 64),
            Expr::constant(offset as u64),
        )),
        width: 4,
        signed: false,
    }
}

fn logical_result(stmt: &mut Stmt, width: u8) {
    let Stmt::Call {
        outputs, clobbers, ..
    } = stmt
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

pub(super) fn word_remainder(image: &Image, target: Option<u64>, stmt: &mut Stmt) -> bool {
    if image.isa != Isa::Arm32 {
        return false;
    }
    let name = target
        .and_then(|target| callee_name(image, target))
        .map(|(name, _)| name);
    if !matches!(name, Some("__aeabi_idivmod" | "__aeabi_uidivmod")) {
        return false;
    }
    logical_result(stmt, 32);
    true
}

pub(super) fn split_word_result() -> [Stmt; 2] {
    [
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 0,
                width: 64,
            },
            value: super::arm32::low(Expr::reg(TEMPORARIES[3], 64)),
            at: None,
        },
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 1,
                width: 64,
            },
            value: super::arm32::low(Expr::reg(TEMPORARIES[2], 64)),
            at: None,
        },
    ]
}

pub(super) fn split_result(isa: Isa, high_first: bool) -> [Stmt; 2] {
    split_pair(TEMPORARIES[3], result_pair(isa, high_first))
}

/// The doubleword in `value` written to the `(low, high)` register pair.
fn split_pair(value: u16, (low, high): (u16, u16)) -> [Stmt; 2] {
    let value = || Expr::reg(value, 64);
    let assign = |index, value| Stmt::Assign {
        dest: vlk_ir::ir::RegRef { index, width: 64 },
        value,
        at: None,
    };
    [
        assign(high, Expr::bin(BinOp::Shr, value(), Expr::constant(32))),
        assign(low, super::arm32::low(value())),
    ]
}

pub(super) fn remainder_arguments(
    image: &Image,
    target: Option<u64>,
    stmt: &mut Stmt,
) -> Option<[Stmt; 2]> {
    let Some(target) = target else { return None };
    let Some((name, _)) = callee_name(image, target) else {
        return None;
    };
    if !matches!(
        name,
        "__aeabi_ldivmod" | "__aeabi_uldivmod" | "__aeabi_idivmod" | "__aeabi_uidivmod"
    ) {
        return None;
    }
    let Stmt::Call {
        args: Some(args), ..
    } = stmt
    else {
        return None;
    };
    let [left, right] = args.as_mut_slice() else {
        return None;
    };
    let captures = [
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: TEMPORARIES[0],
                width: 64,
            },
            value: std::mem::replace(left, Expr::reg(TEMPORARIES[0], 64)),
            at: None,
        },
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: TEMPORARIES[1],
                width: 64,
            },
            value: std::mem::replace(right, Expr::reg(TEMPORARIES[1], 64)),
            at: None,
        },
    ];
    Some(captures)
}

pub(super) fn remainder_value() -> Stmt {
    Stmt::Assign {
        dest: vlk_ir::ir::RegRef {
            index: TEMPORARIES[2],
            width: 64,
        },
        value: Expr::bin(
            BinOp::Sub,
            Expr::reg(TEMPORARIES[0], 64),
            Expr::bin(
                BinOp::Mul,
                Expr::reg(TEMPORARIES[3], 64),
                Expr::reg(TEMPORARIES[1], 64),
            ),
        ),
        at: None,
    }
}

/// The remainder `__aeabi_ldivmod` returns in r2 and r3, the pair after
/// the quotient's, ordered as the quotient's words are.
pub(super) fn split_remainder(high_first: bool) -> [Stmt; 2] {
    let (low, high) = result_pair(Isa::Arm32, high_first);
    split_pair(TEMPORARIES[2], (low + 2, high + 2))
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlk_base::target::Format;

    fn named(isa: Isa, abi: vlk_base::target::FloatAbi, params: &[CType]) -> Vec<String> {
        named_under(isa, Convention::of(isa, Format::Elf, false), abi, params)
    }

    fn named_under(
        isa: Isa,
        convention: Convention,
        abi: vlk_base::target::FloatAbi,
        params: &[CType],
    ) -> Vec<String> {
        locations(isa, convention, abi, params, None)
            .expect("scalar parameters have places")
            .into_iter()
            .map(|(location, pair)| match location {
                Location::Register(register) => format!("r{register}"),
                Location::Stack(offset) => format!("sp+{offset}"),
                Location::Split(register, offset) => format!("r{register}:sp+{offset}"),
                Location::Float(first) if pair => format!("d{}", first / 2),
                Location::Float(first) => format!("s{first}"),
                Location::Leading(register) => format!("f{}", 2 * (register - 34)),
            })
            .collect()
    }

    /// `long long f(long long a) { return a % 3; }` calls `___moddi3` on
    /// Windows and `__moddi3` elsewhere; a function of the program that only
    /// starts with an underscore keeps its name.
    #[test]
    fn a_helper_is_known_by_its_name_without_the_underscore_of_windows() {
        let name = |format, name: &str| {
            let mut image = Image::from_code(Isa::I386, 0x1000, vec![0xc3]);
            image.format = format;
            image.imports.insert(0x2000, name.to_owned());
            callee_name(&image, 0x2000).map(|(name, _)| name.to_owned())
        };
        assert_eq!(name(Format::Pe, "___moddi3").as_deref(), Some("__moddi3"));
        assert_eq!(name(Format::Coff, "___moddi3").as_deref(), Some("__moddi3"));
        assert_eq!(name(Format::Elf, "___moddi3").as_deref(), Some("___moddi3"));
        assert_eq!(name(Format::Pe, "_own").as_deref(), Some("_own"));
    }

    fn places(isa: Isa, words_before: usize) -> Vec<String> {
        let mut params = vec![CType::U32; words_before];
        params.extend([CType::U64, CType::U32]);
        named(isa, vlk_base::target::FloatAbi::Double, &params).split_off(words_before)
    }

    fn arm(params: &str) -> Vec<String> {
        named(
            Isa::Arm32,
            vlk_base::target::FloatAbi::Double,
            &types(params),
        )
    }

    fn o32(params: &str) -> Vec<String> {
        named(
            Isa::Mips32,
            vlk_base::target::FloatAbi::Double,
            &types(params),
        )
    }

    fn types(params: &str) -> Vec<CType> {
        params
            .chars()
            .map(|kind| match kind {
                'f' => CType::Named("float".to_owned()),
                'd' => CType::Named("double".to_owned()),
                'l' => CType::U64,
                _ => CType::I32,
            })
            .collect()
    }

    /// The examples of the MIPS supplement to the System V ABI, table 3-19.
    #[test]
    fn o32_passes_two_leading_floats_in_float_registers() {
        assert_eq!(o32("dd"), ["f12", "f14"]);
        assert_eq!(o32("fd"), ["f12", "f14"]);
        assert_eq!(o32("df"), ["f12", "f14"]);
        assert_eq!(o32("iiii"), ["r2", "r3", "r4", "r5"]);
        assert_eq!(o32("diii"), ["f12", "r4", "r5", "sp+16"]);
        assert_eq!(o32("dii"), ["f12", "r4", "r5"]);
        assert_eq!(o32("fii"), ["f12", "r3", "r4"]);
        assert_eq!(o32("iiid"), ["r2", "r3", "r4", "sp+16"]);
        assert_eq!(o32("iiif"), ["r2", "r3", "r4", "r5"]);
        assert_eq!(o32("iid"), ["r2", "r3", "r4"]);
        assert_eq!(o32("idii"), ["r2", "r4", "sp+16", "sp+20"]);
        assert_eq!(o32("ff"), ["f12", "f14"]);
        assert_eq!(o32("fi"), ["f12", "r3"]);
        assert_eq!(o32("fff"), ["f12", "f14", "r4"]);
        assert_eq!(o32("ddf"), ["f12", "f14", "sp+16"]);
        assert_eq!(o32("idif"), ["r2", "r4", "sp+16", "sp+20"]);
    }

    #[test]
    fn a_float_fills_a_single_register_a_double_skipped() {
        assert_eq!(arm("fdfi"), ["s0", "d1", "s1", "r0"]);
        assert_eq!(arm("fdffd"), ["s0", "d1", "s1", "s4", "d3"]);
        assert_eq!(arm("dfdf"), ["d0", "s2", "d2", "s3"]);
        assert_eq!(arm("ffdf"), ["s0", "s1", "d1", "s4"]);
    }

    #[test]
    fn once_a_float_argument_is_on_the_stack_every_later_one_is() {
        let mut params = "f".to_owned();
        params.push_str(&"d".repeat(8));
        params.push('f');
        // The ninth argument finds no free pair; s1 stays free but unused.
        assert_eq!(
            arm(&params),
            [
                "s0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "sp+0", "sp+8"
            ]
        );
        let sixteen = "f".repeat(17);
        assert_eq!(arm(&sixteen)[15..], ["s15", "sp+0"]);
    }

    #[test]
    fn core_and_float_arguments_take_registers_apart_and_share_the_stack() {
        // Integers keep r0 to r3 whatever the floats take, and a float on the
        // stack moves the next integer past it there.
        assert_eq!(arm("idfi"), ["r0", "d0", "s2", "r1"]);
        let mut params = "iiiii".to_owned();
        params.push_str(&"d".repeat(9));
        params.push('i');
        let places = arm(&params);
        assert_eq!(places[..5], ["r0", "r1", "r2", "r3", "sp+0"]);
        assert_eq!(places[13..], ["sp+8", "sp+16"]);
        assert_eq!(arm("ilii"), ["r0", "r2", "sp+0", "sp+4"]);
        assert_eq!(arm("iiil"), ["r0", "r1", "r2", "sp+0"]);
    }

    #[test]
    fn soft_float_arguments_take_core_registers() {
        let params = [
            CType::Named("float".to_owned()),
            CType::Named("double".to_owned()),
            CType::Named("float".to_owned()),
        ];
        assert_eq!(
            named(Isa::Arm32, vlk_base::target::FloatAbi::Soft, &params),
            ["r0", "r2", "sp+0"]
        );
    }

    fn composite(size: u64, alignment: u64, homogeneous: Option<(Precision, u8)>) -> Composite {
        Composite {
            size,
            alignment,
            homogeneous,
        }
    }

    /// The places of each argument's words, joined; `w` is an integer word,
    /// `f` and `d` scalar floats and doubles, and `s` a composite.
    fn composites(
        abi: vlk_base::target::FloatAbi,
        hidden: bool,
        kinds: &str,
        values: &[Composite],
    ) -> Vec<String> {
        let float = CType::Named("float".to_owned());
        let double = CType::Named("double".to_owned());
        let mut values = values.iter();
        let arguments: Vec<_> = kinds
            .chars()
            .map(|kind| match kind {
                'f' => Argument::Scalar(&float),
                'd' => Argument::Scalar(&double),
                's' => Argument::Composite(*values.next().expect("a composite")),
                _ => Argument::Scalar(&CType::I32),
            })
            .collect();
        let word = |at: Word| match at {
            Word::Core(register) => format!("r{register}"),
            Word::Single(number) => format!("s{number}"),
            Word::Double(number) => format!("d{number}"),
            Word::Stack(offset) => format!("sp+{offset}"),
        };
        allocate(
            Isa::Arm32,
            Convention::Aapcs32,
            abi,
            &arguments,
            hidden,
            arguments.len(),
        )
        .expect("arguments have places")
        .into_iter()
        .map(|placed| match placed {
            Placed::Composite(pieces) => pieces
                .iter()
                .map(|piece| word(piece.at))
                .collect::<Vec<_>>()
                .join(","),
            Placed::Scalar(location, pair) => match location {
                Location::Register(register) if pair => {
                    format!("r{register},r{}", register + 1)
                }
                Location::Register(register) => format!("r{register}"),
                Location::Stack(offset) => format!("sp+{offset}"),
                Location::Split(register, offset) => format!("r{register},sp+{offset}"),
                Location::Float(first) if pair => format!("d{}", first / 2),
                Location::Float(first) => format!("s{first}"),
                Location::Leading(_) => unreachable!("ARM has no such place"),
            },
        })
        .collect()
    }

    #[test]
    fn composites_take_core_words_in_order_and_split_onto_the_stack() {
        use vlk_base::target::FloatAbi::{Double, Soft};
        for abi in [Soft, Double] {
            let pair = composite(8, 4, None);
            assert_eq!(composites(abi, false, "si", &[pair]), ["r0,r1", "r2"]);
            // An argument aligned to eight starts at an even register.
            let wide = composite(16, 8, None);
            assert_eq!(
                composites(abi, false, "is", &[wide]),
                ["r0", "r2,r3,sp+0,sp+4"]
            );
            // The rest of a composite past r3 continues on the stack.
            let triple = composite(12, 4, None);
            assert_eq!(
                composites(abi, false, "iiisi", &[triple]),
                ["r0", "r1", "r2", "r3,sp+0,sp+4", "sp+8"]
            );
            // The address of a result in memory takes r0.
            assert_eq!(composites(abi, true, "s", &[triple]), ["r1,r2,r3"]);
            // Small composites take a word each, padding included.
            let three = composite(3, 1, None);
            assert_eq!(composites(abi, false, "ss", &[three, three]), ["r0", "r1"]);
        }
    }

    #[test]
    fn a_composite_is_not_split_once_an_argument_is_on_the_stack() {
        use vlk_base::target::FloatAbi::Double;
        let kinds = format!("iii{}si", "f".repeat(17));
        let places = composites(Double, false, &kinds, &[composite(8, 4, None)]);
        // r3 stays free, but no later argument takes it.
        assert_eq!(places[19..], ["sp+0", "sp+4,sp+8", "sp+12"]);
    }

    #[test]
    fn homogeneous_float_aggregates_take_consecutive_vfp_registers() {
        use vlk_base::target::FloatAbi::{Double, Soft};
        let v2 = composite(8, 4, Some((Precision::Single, 2)));
        let d3 = composite(24, 8, Some((Precision::Double, 3)));
        assert_eq!(
            composites(Double, false, "ss", &[v2, d3]),
            ["s0,s1", "d1,d2,d3"]
        );
        // A float back-fills the single a double's alignment skipped; an
        // aggregate needs its registers in one run.
        assert_eq!(
            composites(Double, false, "fdsf", &[v2]),
            ["s0", "d1", "s4,s5", "s1"]
        );
        // One that does not fit goes on the stack, and so does every float
        // after it, though registers remain.
        assert_eq!(
            composites(Double, false, "sssf", &[d3, d3, d3]),
            [
                "d0,d1,d2",
                "d3,d4,d5",
                "sp+0,sp+4,sp+8,sp+12,sp+16,sp+20",
                "sp+24"
            ]
        );
        // Without float registers they are words like any other composite.
        assert_eq!(composites(Soft, false, "fs", &[v2]), ["r0", "r1,r2"]);
    }

    #[test]
    fn composite_results_come_back_in_r0_vfp_registers_or_memory() {
        use vlk_base::target::FloatAbi::{Double, Soft};
        let place = |abi, value: Composite| {
            composite_result(abi, &value).map(|pieces| {
                pieces
                    .iter()
                    .map(|piece| (piece.offset, piece.bytes, piece.at))
                    .collect::<Vec<_>>()
            })
        };
        for abi in [Soft, Double] {
            assert_eq!(
                place(abi, composite(3, 1, None)),
                Some(vec![(0, 3, Word::Core(0))])
            );
            assert_eq!(place(abi, composite(8, 4, None)), None);
        }
        let v4 = composite(16, 4, Some((Precision::Single, 4)));
        assert_eq!(
            place(Double, v4),
            Some((0..4).map(|n| (n * 4, 4, Word::Single(n as u8))).collect())
        );
        assert_eq!(place(Soft, v4), None);
        let d2 = composite(16, 8, Some((Precision::Double, 2)));
        assert_eq!(
            place(Double, d2),
            Some(vec![(0, 8, Word::Double(0)), (8, 8, Word::Double(1))])
        );
    }

    /// Words fill ecx and edx, or ecx alone, before anything is on the stack.
    #[test]
    fn i386_registers_hold_words_and_a_pair_is_on_the_stack() {
        let soft = vlk_base::target::FloatAbi::Soft;
        let (word, wide) = (CType::I32, CType::I64);
        let placed =
            |convention, params: &[CType]| named_under(Isa::I386, convention, soft, params);
        let params = [wide.clone(), word.clone()];
        assert_eq!(placed(Convention::Stdcall, &params), ["sp+4", "sp+12"]);
        let params = [word.clone(), word.clone(), wide.clone(), word.clone()];
        assert_eq!(
            placed(Convention::Fastcall, &params),
            ["r1", "r2", "sp+4", "sp+12"]
        );
        assert_eq!(
            placed(Convention::Thiscall, &params),
            ["r1", "sp+4", "sp+8", "sp+16"]
        );
        for convention in [Convention::Fastcall, Convention::Thiscall] {
            let params = [wide.clone(), word.clone()];
            let places = |removed| locations(Isa::I386, convention, soft, &params, removed);
            let pair = (Location::Stack(4), true);
            assert!(places(None).is_none());
            assert!(places(Some(4)).is_none());
            assert!(places(Some(8)) == Some(vec![pair, (Location::Register(1), false)]));
            assert!(places(Some(12)) == Some(vec![pair, (Location::Stack(12), false)]));
            assert_eq!(
                placed(convention, &[wide.clone(), wide.clone()]),
                ["sp+4", "sp+12"]
            );
        }
    }

    /// Once a value does not fit in the registers left, all that follow it
    /// are on the stack too.
    #[test]
    fn a_local_i386_function_takes_words_and_pairs_in_three_registers() {
        let soft = vlk_base::target::FloatAbi::Soft;
        let (word, wide) = (CType::I32, CType::I64);
        let placed = |params: &[CType]| named_under(Isa::I386, Convention::Regparm, soft, params);
        let params = [wide.clone(), word.clone(), word.clone()];
        assert_eq!(placed(&params), ["r0", "r1", "sp+4"]);
        let params = [word.clone(), wide.clone(), word.clone()];
        assert_eq!(placed(&params), ["r0", "r2", "sp+4"]);
        let params = [word.clone(), word.clone(), wide, word];
        assert_eq!(placed(&params), ["r0", "r2", "sp+4", "sp+12"]);
    }

    #[test]
    fn a_risc_v_pair_starting_in_the_last_register_ends_on_the_stack() {
        assert_eq!(places(Isa::RiscV32, 6), ["r6", "sp+0"]);
        assert_eq!(places(Isa::RiscV32, 7), ["r7:sp+0", "sp+4"]);
        assert_eq!(places(Isa::RiscV32, 8), ["sp+0", "sp+8"]);
        assert_eq!(places(Isa::RiscV32, 9), ["sp+8", "sp+16"]);
        // An aligned pair skips the last register instead.
        assert_eq!(places(Isa::Arm32, 3), ["sp+0", "sp+8"]);
    }
}
