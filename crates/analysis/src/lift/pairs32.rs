mod callers;
pub(crate) mod inference;
mod stack_floats;
mod vfp;

use std::sync::Arc;

use vlk_base::target::{FloatAbi, Format, Isa, LongDouble};
use vlk_ir::ir::{BinOp, Call, Expr, Stmt, StmtKind};
use vlk_loader::loader::Image;
use vlk_loader::loader::dwarf::{self, FunctionTypes, UnitTypes};
use vlk_program::program::Program;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{
    Abi, AbiIssue, AbiLocation, AbiPiece, CType, Convention, Passing, Precision, RegisterClass,
    SignatureAbi, ValueAbi,
};

pub use vlk_ir::ir::{PARAMETER_BASE, SINGLE_PARAMETER_BASE};

pub(crate) const TEMPORARIES: [u16; 4] = vlk_ir::ir::temporaries::PAIR_RESULTS;

pub(crate) fn types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    declared_types(program, address).or_else(|| inference::types(program, address))
}

pub(crate) fn definition_types(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let image = program.image();
    let Some(types) = types(program, address) else {
        return None;
    };
    if image
        .functions
        .get(&address)
        .is_some_and(|function| function.is_import_stub())
        && !wide(&passed_as(
            &types.1,
            super::soft_float::float_abi_at(image, address),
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

/// The declaration of the function at `address` where its name is that of a runtime or
/// library function that takes or returns floats of 16 bytes, for which no code tells that
/// the registers of one belong together.
pub(crate) fn wide_float_function(image: &Image, address: u64) -> Option<FunctionTypes> {
    use vlk_prototypes::prototypes::{long_double_library, wide_float_runtime};
    LayoutKind::quad(image.isa).filter(|_| image.functions.contains_key(&address))?;
    let abi = image.platform_abi().ok()?;
    let (name, outside) = callee_name(image, address)?;
    let library = || {
        // The C library names a function on quads so where `long double` may be another
        // format.
        let quad = name.strip_prefix("__");
        match quad.and_then(|name| name.strip_suffix("ieee128")) {
            Some(name) => long_double_library(&format!("{name}l"), LongDouble::Quad),
            None => long_double_library(name, image.long_double?),
        }
    };
    let prototype =
        wide_float_runtime(name, image.isa).or_else(|| library().filter(|_| outside))?;
    let layout = |ty: &CType| value_layout(ty, image.isa);
    let params = prototype.params.into_iter();
    let params = params.map(|ty| {
        let layout = layout(&ty).ok_or(AbiIssue::UnsupportedType);
        (ty, layout)
    });
    let returned = layout(&prototype.ret)?;
    Some(undescribed(
        params.collect(),
        Some((prototype.ret, returned)),
        abi,
    ))
}

/// The layout of a scalar in memory, one of 16 bytes included.
pub fn value_layout(ty: &CType, isa: Isa) -> Option<TypeLayout> {
    let (size, kind) = if ty.is_quad() {
        (16, LayoutKind::quad(isa)?)
    } else if ty.is_pair_of_doubles() {
        (16, LayoutKind::LongDouble)
    } else if let Some(bytes) = ty.vector_bytes() {
        (bytes, LayoutKind::Vector)
    } else if ty.to_string().ends_with("__int128") {
        (16, LayoutKind::Integer)
    } else if let Some((bits, _)) = ty.integer() {
        (u64::from(bits / 8), LayoutKind::Integer)
    } else {
        return scalar_layout(ty, vlk_arch::arch::pointer_bytes(isa));
    };
    Some(TypeLayout {
        size,
        alignment: Some(size),
        kind,
        trivial: true,
    })
}

/// The declaration of a function that no entry of debug information describes.
pub(crate) fn undescribed(
    params: Vec<(CType, Result<TypeLayout, AbiIssue>)>,
    ret: Option<(CType, TypeLayout)>,
    abi: Abi,
) -> FunctionTypes {
    use vlk_types::types::calls::{FunctionSource, TypeSource};
    let count = params.len();
    let (types, param_layouts): (Vec<_>, Vec<_>) = params.into_iter().unzip();
    let (ret, ret_layout) = ret.unzip();
    FunctionTypes {
        locals: Vec::new(),
        locals_from_body: Vec::new(),
        registers: Vec::new(),
        param_layouts,
        param_aggregate_sizes: vec![None; count],
        param_function_results: Vec::new(),
        params: types.into_iter().map(|ty| (None, Some(ty))).collect(),
        ret,
        ret_aggregate_size: ret_layout
            .as_ref()
            .filter(|layout| layout.is_composite())
            .map(|layout| layout.size),
        variadic: false,
        ret_layout: Ok(ret_layout),
        abi: Ok(abi),
        source: FunctionSource {
            function: TypeSource { unit: 0, die: 0 },
            parameters: vec![None; count],
            result: None,
        },
    }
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

/// The layout of a scalar as a call passes it. An integer fills its slot of
/// `word` bytes.
pub(crate) fn scalar_layout(ty: &CType, word: u8) -> Option<TypeLayout> {
    if *ty == CType::Void || !supported(ty) && ty.precision().is_none() {
        return None;
    }
    let (size, kind) = match ty.precision() {
        Some(precision) => (
            u64::from(precision.bits() / 8),
            LayoutKind::Float(precision),
        ),
        None if wide(ty) => (8, LayoutKind::Integer),
        None => (u64::from(word), LayoutKind::Integer),
    };
    Some(TypeLayout {
        size,
        alignment: Some(size),
        kind,
        trivial: true,
    })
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

/// A structure of `count` members of the type `element`, and its definition.
pub(crate) fn homogeneous_structure(
    element: &CType,
    member_layout: &TypeLayout,
    count: u8,
    convention: Convention,
) -> ((CType, TypeLayout), UnitTypes) {
    use vlk_types::types::abi::LayoutField;
    let bytes = member_layout.size;
    let CType::Named(element_name) = element else {
        unreachable!("a float or vector type is named");
    };
    let structure = format!("vlk_{}s{count}", element_name.trim_start_matches("vlk_"));
    let fields: Vec<String> = (0..count).map(|member| format!("f{member}")).collect();
    let size = bytes * u64::from(count);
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
    let unit = UnitTypes {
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
            compatible_with: vec![convention],
        }],
        ..UnitTypes::default()
    };
    let ty = CType::Named(format!("struct {structure}"));
    ((ty, ret_layout), unit)
}

/// The name of the function at `address`, or of the symbol whose import
/// entry it is, and whether another module defines it.
pub(crate) fn callee_name(image: &Image, address: u64) -> Option<(&str, bool)> {
    let (name, outside) = symbol_name(image, address)?;
    // Symbols of Windows have an underscore before each C name on i386.
    let decorated = image.isa == Isa::I386 && image.format == vlk_base::target::Format::Pe;
    let helper = name
        .strip_prefix('_')
        .filter(|name| decorated && vlk_prototypes::prototypes::runtime(name).is_some());
    Some((helper.unwrap_or(name), outside))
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
pub(super) fn remainder_registers(image: &Image) -> (u16, u16) {
    let (low, high) = result_registers(image);
    (low + 2, high + 2)
}

fn symbol_name(image: &Image, address: u64) -> Option<(&str, bool)> {
    match image.functions.get(&address) {
        Some(function) => function
            .name
            .as_deref()
            .map(|name| (name, function.is_import_stub())),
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

/// The parameters and the result of the function at `address` where debug information or a
/// prototype declares every one of them, and none is an aggregate.
pub(super) fn declared_scalars(program: &Program, address: u64) -> Option<(Vec<CType>, CType)> {
    let image = program.image();
    if let Some(types) = dwarf::function_types(image, address) {
        if types.variadic || crate::analysis::abi::has_aggregate(&types) {
            return None;
        }
        let params = types
            .params
            .iter()
            .map(|(_, ty)| ty.clone())
            .collect::<Option<_>>()?;
        return Some((params, types.ret.clone()?));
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
    let abi = super::soft_float::float_abi_at(image, address);
    declared_scalars(program, address)
        .filter(|(params, ret)| declarable(image.isa, abi, params, ret))
}

/// The integer whose bits carry a value of `ty` where the convention does
/// not pass it in a float register, and `ty` itself otherwise.
pub fn passed_as(ty: &CType, abi: FloatAbi) -> CType {
    match ty.precision() {
        Some(vlk_types::types::Precision::Single) if !abi.in_registers(4) => CType::U32,
        Some(vlk_types::types::Precision::Double) if !abi.in_registers(8) => CType::U64,
        _ => ty.clone(),
    }
}

/// What carries an argument of type `ty`: on i386, which passes every float on
/// the stack and returns it on the x87 stack, not as [`passed_as`] has it.
pub(crate) fn argument_as(isa: Isa, abi: FloatAbi, ty: &CType) -> CType {
    let abi = if isa == Isa::I386 {
        FloatAbi::Soft
    } else {
        abi
    };
    passed_as(ty, abi)
}

fn declarable(isa: Isa, abi: FloatAbi, params: &[CType], ret: &CType) -> bool {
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
    supported(ty) || float_register(isa, ty).is_some() || whole_float(isa, ty).is_some()
}

/// Whether a target of 32-bit words needs two for an integer of type `ty`.
pub fn wide(ty: &CType) -> bool {
    ty.integer_in(vlk_arch::arch::DataModel::ILP32)
        .is_some_and(|(bits, _)| bits == 64)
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
    /// A float alone in a whole float register.
    Whole(u16),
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
/// words; on RISC-V any register; any at all in ARM code that aligns none; elsewhere
/// every second, as the stack's are aligned to eight.
pub(crate) fn pair_starts(isa: Isa, convention: Convention, floats: FloatAbi) -> u64 {
    match isa {
        Isa::Arm32 if convention.apcs(floats) => u64::MAX,
        Isa::I386 if convention == Convention::Regparm => !0b100,
        Isa::I386 => u64::MAX << register_words(convention),
        Isa::RiscV32 => 0x5555_5555_5555_55ff,
        _ => 0x5555_5555_5555_5555,
    }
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
    let removed = target.and_then(|target| super::callee_cleanup(program, target));
    let locations = locations(image.isa, convention, abi, params, removed)?;
    let caller_may_remove = match convention {
        Convention::Stdcall => false,
        Convention::Regparm => true,
        // So does the caller of a local function that takes its words as `fastcall` does,
        // but it may give a wider value other places.
        Convention::Fastcall | Convention::Thiscall => params
            .iter()
            .take(usize::from(register_words(convention)))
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

/// Whether an i386 function may take only the address of its result off the stack, as
/// System V has it: it reads no register, and the caller removes the arguments.
fn removes_result_address(convention: Convention, removed: u16) -> bool {
    convention == Convention::Stdcall && removed == 4
}

/// Whether a call of the function at `address` lists its arguments in the
/// order of the function's declaration, floats among the integers.
#[must_use]
pub fn listed_as_declared(program: &Program, address: u64) -> bool {
    let image = program.image();
    let convention = super::convention_of(program, address);
    let abi = super::soft_float::float_abi_at(image, address);
    convention.splits_wide_arguments()
        && types(program, address)
            .map(|(params, _)| params)
            .or_else(|| inference::parameters(program, address))
            .is_some_and(|params| {
                call_locations(program, Some(address), convention, abi, &params).is_some()
            })
}

/// The bytes of the stack arguments at `locations` take.
pub(crate) fn stack_bytes(locations: &[(Location, bool)]) -> u16 {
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
    abi: FloatAbi,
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
    abi: FloatAbi,
    params: &[CType],
    ret: &CType,
) -> Option<Vec<Stmt>> {
    let (locations, removed) = declared_places(image.isa, convention, abi, params, ret)?;
    let StmtKind::Call(Call {
        kind,
        convention: called,
        args,
        ..
    }) = &mut stmt.kind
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

/// The places of parameters of the scalar types `params`, of a function that
/// removes `removed` bytes from the stack where that is known.
///
/// i386 compilers differ in whether a word after a 64-bit value on the stack
/// still takes a register. None where that matters and `removed` does not tell.
pub(crate) fn scalar_places(
    isa: Isa,
    abi: Abi,
    params: &[CType],
    removed: Option<u16>,
) -> Option<SignatureAbi> {
    let word = vlk_arch::arch::pointer_bytes(isa);
    let layouts: Vec<_> = params
        .iter()
        .map(|ty| scalar_layout(ty, word))
        .collect::<Option<_>>()?;
    let places = |wide_uses_registers| {
        let abi = Abi {
            wide_uses_registers,
            ..abi
        };
        abi.place(&layouts, None, None).ok()
    };
    let register = places(false)?;
    if isa != Isa::I386 {
        return Some(register);
    }
    let stack = places(true)?;
    if register.arguments == stack.arguments {
        return Some(register);
    }
    [register, stack]
        .into_iter()
        .find(|places| removed.is_some_and(|removed| places.stack_bytes() == u64::from(removed)))
}

/// [`scalar_places`] under a convention of 32-bit words: each place, and
/// whether the value takes two words.
pub(crate) fn locations(
    isa: Isa,
    convention: Convention,
    floats: FloatAbi,
    params: &[CType],
    removed: Option<u16>,
) -> Option<Vec<(Location, bool)>> {
    let abi = Abi {
        floats,
        ..Abi::new(convention, Format::Elf)
    };
    scalar_places(isa, abi, params, removed)?
        .arguments
        .iter()
        .map(|value| match Placed::of(convention, value)? {
            Placed::Scalar(location, pair) => Some((location, pair)),
            Placed::Composite(_) | Placed::Address(_) => None,
        })
        .collect()
}

/// Where a word of a composite value goes: a core register, a single or
/// double VFP register by number, or the stack at an offset from the
/// stack pointer on entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Word {
    Core(u16),
    /// A float register that holds one member alone.
    Whole(u16),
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
    /// A composite in the caller's memory, whose address is there.
    Address(Location),
}

impl Placed {
    /// The place `value` has under `convention`, one of 32-bit words.
    pub(crate) fn of(convention: Convention, value: &ValueAbi) -> Option<Self> {
        let pieces = match &value.passing {
            Passing::Direct(pieces) => pieces,
            Passing::Indirect { pointer, .. } => {
                return Some(Self::Address(match *pointer {
                    AbiLocation::Register(register) => Location::Register(register),
                    AbiLocation::Stack(offset) => Location::Stack(offset),
                }));
            }
        };
        let word = |piece: &AbiPiece| match (piece.location, piece.class) {
            (AbiLocation::Stack(offset), _) => Some(Word::Stack(offset)),
            (AbiLocation::Register(register), Some(RegisterClass::Integer)) => {
                Some(Word::Core(register))
            }
            (AbiLocation::Register(register), _)
                if convention.platform() == Convention::Aapcs32 =>
            {
                let double = (register - vlk_arch::arch::arm32::D0) as u8;
                Some(if piece.bytes == 8 {
                    Word::Double(double)
                } else {
                    Word::Single(double * 2 + piece.low / 4)
                })
            }
            (AbiLocation::Register(register), Some(RegisterClass::Simd)) => {
                Some(Word::Whole(register))
            }
            _ => None,
        };
        if value.aggregate {
            let mut words = Vec::new();
            for piece in pieces {
                let at = word(piece)?;
                let Word::Stack(offset) = at else {
                    words.push(Piece {
                        offset: piece.object_offset,
                        bytes: piece.bytes,
                        at,
                    });
                    continue;
                };
                words.extend((0..piece.bytes).step_by(4).map(|from| Piece {
                    offset: piece.object_offset + from,
                    bytes: (piece.bytes - from).min(4),
                    at: Word::Stack(offset + from as i64),
                }));
            }
            return Some(Self::Composite(words));
        }
        let pair = value.size == 8;
        let location = match pieces.as_slice() {
            [first, rest @ ..] => match (word(first)?, rest) {
                (Word::Whole(register), _) => Location::Whole(register),
                (Word::Core(register), [second]) => match second.location {
                    AbiLocation::Stack(offset) => Location::Split(register, offset),
                    AbiLocation::Register(_) => Location::Register(register),
                },
                (Word::Core(register), _) => Location::Register(register),
                (Word::Single(single), _) => Location::Float(single),
                (Word::Double(double), _) => Location::Float(double * 2),
                (Word::Stack(offset), _) => Location::Stack(offset),
            },
            _ => return None,
        };
        Some(Self::Scalar(location, pair))
    }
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

/// The precision of a float `ty` that goes in a float register of its own
/// while there are any: a float that [`passed_as`] leaves a float.
pub(crate) fn whole_float(isa: Isa, ty: &CType) -> Option<Precision> {
    if matches!(isa, Isa::Mips32 | Isa::RiscV32 | Isa::PowerPc) {
        ty.precision()
    } else {
        None
    }
}

/// The argument registers that hold the two words of each double a function whose code is
/// `blocks` takes there, as far as its code alone shows.
pub(crate) fn doubles_in_registers(
    image: &Image,
    convention: Convention,
    blocks: &[vlk_ir::ir::Block],
) -> Vec<[u16; 2]> {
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
        .map(|word| [word, word + 1].map(|word| argument_register(convention, word as u16)))
        .collect()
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
        Expr::bin(BinOp::Shl, super::arm32::low(high), Expr::number(32)),
    )
}

pub(super) fn call(program: &Program, caller: u64, target: Option<u64>, stmt: &mut Stmt) -> bool {
    let image = program.image();
    let Some(target) = target else { return false };
    if image
        .platform_abi()
        .is_ok_and(|abi| abi.convention.splits_wide_arguments())
        && let Some(types) = function_types(program, target)
        && crate::analysis::abi::has_aggregate(&types)
    {
        return composite_call(image, target, &types, stmt);
    }
    let own = crate::analysis::import_arguments::declared_by_call(program, stmt);
    let inferred = types(program, target).map(|(params, ret)| (params, Some(ret)));
    let (params, ret) = match own.or(inferred) {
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
    let abi = super::soft_float::float_abi_at(image, target);
    let StmtKind::Call(Call {
        kind,
        convention,
        args,
        floats_named,
        ..
    }) = &mut stmt.kind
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
    super::convention_of(program, target).splits_wide_arguments()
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
    let abi = super::soft_float::declared_float_abi(image, target, types.variadic);
    let Some((placed, address)) = crate::analysis::abi::word_arguments(types, abi) else {
        return false;
    };
    let Ok(signature) = crate::analysis::abi::declared_with(types, abi).abi else {
        return false;
    };
    let StmtKind::Call(Call {
        kind,
        convention,
        args,
        outputs,
        clobbers,
        floats_named,
        ..
    }) = &mut stmt.kind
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
    let vlk_ir::ir::StmtKind::Call(vlk_ir::ir::Call {
        target,
        kind,
        convention,
        ..
    }) = &stmt.kind
    else {
        return None;
    };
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
        Location::Whole(register) => super::arm32::low(Expr::reg(register, 64)),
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
    register: u16,
    bytes: u64,
) -> Expr {
    use vlk_types::types::Convention;
    if profile == Convention::Elfv2 && bytes == 4 && register >= vlk_arch::arch::powerpc::F0 {
        return super::powerpc::to_single(Expr::reg(register, 64));
    }
    if !profile.splits_wide_arguments() {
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
        super::arm32::low(Expr::bin(BinOp::Shr, pair, Expr::number(32)))
    }
}

/// A float result comes back in the first double register, a float in its
/// low half, the rest of which the call may leave any value: the call leaves
/// that and no core register's result.
fn float_result(stmt: &mut Stmt, precision: Precision) {
    let StmtKind::Call(Call {
        outputs, clobbers, ..
    }) = &mut stmt.kind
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
        Convention::PowerPc | Convention::Elfv2 => super::powerpc::to_double(value),
        Convention::Ilp32 | Convention::Lp64 => {
            Expr::bin(BinOp::Or, value, Expr::number(super::riscv64::BOXED))
        }
        _ => value,
    }
}

/// The precision of an argument of type `ty` that a call passes as the bits
/// of a float: in integer registers where the convention passes no float in
/// float registers, or in ARM's or o32's float registers.
pub(crate) fn argument_bits(isa: Isa, abi: FloatAbi, ty: &CType) -> Option<Precision> {
    let passed = argument_as(isa, abi, ty);
    ty.precision().filter(|_| {
        passed != *ty
            || float_register(isa, &passed).is_some()
            || whole_float(isa, &passed).is_some()
    })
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
    let StmtKind::Call(Call {
        outputs, clobbers, ..
    }) = &mut stmt.kind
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
    super::soft_float::lower(image, target, &mut stmt);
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
            super::arm32::low(Expr::reg(TEMPORARIES[3], 64)),
        ),
        Stmt::assign(
            vlk_ir::ir::RegRef {
                index: 1,
                width: 64,
            },
            super::arm32::low(Expr::reg(TEMPORARIES[2], 64)),
        ),
    ]
}

pub(super) fn split_result(isa: Isa, high_first: bool) -> [Stmt; 2] {
    split_pair(TEMPORARIES[3], result_pair(isa, high_first))
}

/// The doubleword in `value` written to the `(low, high)` register pair.
fn split_pair(value: u16, (low, high): (u16, u16)) -> [Stmt; 2] {
    let value = || Expr::reg(value, 64);
    let assign = |index, value| Stmt::assign(vlk_ir::ir::RegRef { index, width: 64 }, value);
    [
        assign(high, Expr::bin(BinOp::Shr, value(), Expr::number(32))),
        assign(low, super::arm32::low(value())),
    ]
}

/// Keeps the operands of a division in temporaries, for the remainder.
pub(super) fn remainder_arguments(stmt: &mut Stmt) -> Option<[Stmt; 2]> {
    let StmtKind::Call(Call {
        args: Some(args), ..
    }) = &mut stmt.kind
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

pub(super) fn split_remainder(registers: (u16, u16)) -> [Stmt; 2] {
    split_pair(TEMPORARIES[2], registers)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(isa: Isa, abi: FloatAbi, params: &[CType]) -> Vec<String> {
        named_under(isa, Convention::of(isa, Format::Elf, false), abi, params)
    }

    fn named_under(
        isa: Isa,
        convention: Convention,
        abi: FloatAbi,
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
                Location::Whole(register) => format!("f{}", 2 * (register - 34)),
            })
            .collect()
    }

    /// `long long f(long long a) { return a % 3; }` calls `___moddi3` in a program for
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
        assert_eq!(name(Format::Elf, "___moddi3").as_deref(), Some("___moddi3"));
        assert_eq!(name(Format::Pe, "_own").as_deref(), Some("_own"));
    }

    fn places(isa: Isa, words_before: usize) -> Vec<String> {
        let mut params = vec![CType::U32; words_before];
        params.extend([CType::U64, CType::U32]);
        named(isa, FloatAbi::Double, &params).split_off(words_before)
    }

    fn arm(params: &str) -> Vec<String> {
        named(Isa::Arm32, FloatAbi::Double, &types(params))
    }

    fn o32(params: &str) -> Vec<String> {
        named(Isa::Mips32, FloatAbi::Double, &types(params))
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
            named(Isa::Arm32, FloatAbi::Soft, &params),
            ["r0", "r2", "sp+0"]
        );
    }

    fn composite(
        size: u64,
        alignment: u64,
        homogeneous: Option<(Precision, u8)>,
    ) -> vlk_types::types::abi::TypeLayout {
        use vlk_types::types::abi::{LayoutField, LayoutKind, TypeLayout};
        let scalar = |size, kind| TypeLayout {
            size,
            alignment: Some(size),
            kind,
            trivial: true,
        };
        let element = match homogeneous {
            Some((precision, count)) => {
                scalar(size / u64::from(count), LayoutKind::Float(precision))
            }
            None => scalar(alignment, LayoutKind::Integer),
        };
        TypeLayout {
            size,
            alignment: Some(alignment),
            kind: LayoutKind::Struct(vec![LayoutField {
                bit_offset: 0,
                bit_size: None,
                defined: true,
                layout: TypeLayout {
                    size,
                    alignment: element.alignment,
                    kind: LayoutKind::Array {
                        count: size / element.size,
                        element: Box::new(element),
                    },
                    trivial: true,
                },
            }]),
            trivial: true,
        }
    }

    /// The places of each argument's words, joined; `w` is an integer word,
    /// `f` and `d` scalar floats and doubles, and `s` a composite.
    fn composites(
        abi: FloatAbi,
        hidden: bool,
        kinds: &str,
        values: &[vlk_types::types::abi::TypeLayout],
    ) -> Vec<String> {
        let float = CType::Named("float".to_owned());
        let double = CType::Named("double".to_owned());
        let mut values = values.iter();
        let arguments: Vec<_> = kinds
            .chars()
            .map(|kind| match kind {
                'f' => scalar_layout(&float, 4).unwrap(),
                'd' => scalar_layout(&double, 4).unwrap(),
                's' => values.next().expect("a composite").clone(),
                _ => scalar_layout(&CType::I32, 4).unwrap(),
            })
            .collect();
        let large = composite(8, 4, None);
        let word = |at: Word| match at {
            Word::Core(register) | Word::Whole(register) => format!("r{register}"),
            Word::Single(number) => format!("s{number}"),
            Word::Double(number) => format!("d{number}"),
            Word::Stack(offset) => format!("sp+{offset}"),
        };
        Abi {
            floats: abi,
            ..Abi::new(Convention::Aapcs32, Format::Elf)
        }
        .place(&arguments, None, hidden.then_some(&large))
        .expect("arguments have places")
        .arguments
        .iter()
        .map(|value| Placed::of(Convention::Aapcs32, value).expect("words"))
        .map(|placed| match placed {
            Placed::Address(_) => panic!("the standard passes no address"),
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
                Location::Whole(_) => unreachable!("ARM has no such place"),
            },
        })
        .collect()
    }

    #[test]
    fn composites_take_core_words_in_order_and_split_onto_the_stack() {
        use vlk_base::target::FloatAbi::{Double, Soft};
        for abi in [Soft, Double] {
            let pair = composite(8, 4, None);
            assert_eq!(
                composites(abi, false, "si", std::slice::from_ref(&pair)),
                ["r0,r1", "r2"]
            );
            // An argument aligned to eight starts at an even register.
            let wide = composite(16, 8, None);
            assert_eq!(
                composites(abi, false, "is", std::slice::from_ref(&wide)),
                ["r0", "r2,r3,sp+0,sp+4"]
            );
            // The rest of a composite past r3 continues on the stack.
            let triple = composite(12, 4, None);
            assert_eq!(
                composites(abi, false, "iiisi", std::slice::from_ref(&triple)),
                ["r0", "r1", "r2", "r3,sp+0,sp+4", "sp+8"]
            );
            // The address of a result in memory takes r0.
            assert_eq!(
                composites(abi, true, "s", std::slice::from_ref(&triple)),
                ["r1,r2,r3"]
            );
            // Small composites take a word each, padding included.
            let three = composite(3, 1, None);
            assert_eq!(
                composites(abi, false, "ss", &[three.clone(), three.clone()]),
                ["r0", "r1"]
            );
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
            composites(Double, false, "ss", &[v2.clone(), d3.clone()]),
            ["s0,s1", "d1,d2,d3"]
        );
        // A float back-fills the single a double's alignment skipped; an
        // aggregate needs its registers in one run.
        assert_eq!(
            composites(Double, false, "fdsf", std::slice::from_ref(&v2)),
            ["s0", "d1", "s4,s5", "s1"]
        );
        // One that does not fit goes on the stack, and so does every float
        // after it, though registers remain.
        assert_eq!(
            composites(Double, false, "sssf", &[d3.clone(), d3.clone(), d3]),
            [
                "d0,d1,d2",
                "d3,d4,d5",
                "sp+0,sp+4,sp+8,sp+12,sp+16,sp+20",
                "sp+24"
            ]
        );
        // Without float registers they are words like any other composite.
        assert_eq!(
            composites(Soft, false, "fs", std::slice::from_ref(&v2)),
            ["r0", "r1,r2"]
        );
    }

    #[test]
    fn composite_results_come_back_in_r0_vfp_registers_or_memory() {
        use vlk_base::target::FloatAbi::{Double, Soft};
        let place = |floats, value: vlk_types::types::abi::TypeLayout| {
            let abi = Abi {
                floats,
                ..Abi::new(Convention::Aapcs32, Format::Elf)
            };
            let result = abi.place(&[], None, Some(&value)).unwrap().result?;
            match Placed::of(Convention::Aapcs32, &result)? {
                Placed::Composite(pieces) => Some(
                    pieces
                        .iter()
                        .map(|piece| (piece.offset, piece.bytes, piece.at))
                        .collect::<Vec<_>>(),
                ),
                Placed::Address(_) => None,
                Placed::Scalar(..) => panic!("a scalar"),
            }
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
            place(Double, v4.clone()),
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
        let soft = FloatAbi::Soft;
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
        let soft = FloatAbi::Soft;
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
