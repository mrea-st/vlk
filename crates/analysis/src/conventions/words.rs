//! Where the conventions of 32-bit words place arguments and results.

use vlk_arch::arch::RegisterIndex;
use vlk_base::target::{FloatAbi, Format, Isa};
use vlk_ir::ir::{BinOp, Expr};
use vlk_loader::loader::Image;
use vlk_types::types::abi::{LayoutKind, TypeLayout};
use vlk_types::types::{
    Abi, AbiLocation, AbiPiece, CType, Convention, Passing, Precision, RegisterClass, SignatureAbi,
    ValueAbi,
};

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

pub(crate) fn declarable(isa: Isa, abi: FloatAbi, params: &[CType], ret: &CType) -> bool {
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Location {
    Register(RegisterIndex),
    Stack(i64),
    /// The low word in the register, the high word at the stack offset.
    Split(RegisterIndex, i64),
    /// From the single float register of this number: a float in it alone, a
    /// double in it and the next, which make one double register.
    Float(u8),
    /// A float alone in a whole float register.
    Whole(RegisterIndex),
}

pub(crate) fn register_words(convention: Convention) -> RegisterIndex {
    convention.arguments().len() as RegisterIndex
}

pub(crate) fn argument_register(convention: Convention, word: RegisterIndex) -> RegisterIndex {
    convention.arguments()[word as usize]
}

/// Where the first argument word past the registers lies, from the stack
/// pointer on entry: past the return address on i386, and on MIPS past the
/// space kept for the four register words.
pub(crate) fn stack_first(isa: Isa) -> i64 {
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

/// How many words `args` take where each value of two starts at an even one. A constant
/// counts as one word, as it does not tell its width.
pub fn aligned_words(args: &[Expr]) -> usize {
    let widths = rustc_hash::FxHashMap::default();
    args.iter().fold(0, |words, arg| {
        if vlk_ir::ir::semantics::value_width_in(arg, &widths) > 32 {
            words.next_multiple_of(2) + 2
        } else {
            words + 1
        }
    })
}

/// Whether an i386 function may take only the address of its result off the stack, as
/// System V has it: it reads no register, and the caller removes the arguments.
pub(crate) fn removes_result_address(convention: Convention, removed: u16) -> bool {
    convention == Convention::Stdcall && removed == 4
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
    Core(RegisterIndex),
    /// A float register that holds one member alone.
    Whole(RegisterIndex),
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

pub(crate) fn high_first(image: &Image) -> bool {
    image.byte_order() == Some(object::Endianness::Big)
}

pub(crate) fn result_registers(image: &Image) -> (RegisterIndex, RegisterIndex) {
    result_pair(image.isa, high_first(image))
}

pub(crate) fn result_pair(isa: Isa, high_first: bool) -> (RegisterIndex, RegisterIndex) {
    match (isa, high_first) {
        (Isa::I386, _) => (0, 2),
        (_, true) => (1, 0),
        (_, false) => (0, 1),
    }
}

/// The low 32 bits of `value`.
pub(crate) fn word(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::number(0xffff_ffff))
}

/// The value of 64 bits whose words are the low 32 bits of `low` and of `high`.
pub fn join(low: Expr, high: Expr) -> Expr {
    Expr::bin(
        BinOp::Or,
        word(low),
        Expr::bin(BinOp::Shl, word(high), Expr::number(32)),
    )
}

#[cfg(test)]
mod tests;
