mod callers;
pub(crate) mod inference;

use vlk_base::target::Isa;
use vlk_ir::ir::{BinOp, Expr, Stmt};
use vlk_loader::loader::{Image, NameSource};
use vlk_program::program::Program;
use vlk_types::types::{CType, Precision};

pub const PARAMETER_BASE: u16 = vlk_ir::ir::TEMP_BASE + 0x60;

pub(crate) const TEMPORARIES: [u16; 4] = [
    vlk_ir::ir::TEMP_BASE + 0x50,
    vlk_ir::ir::TEMP_BASE + 0x51,
    vlk_ir::ir::TEMP_BASE + 0x52,
    vlk_ir::ir::TEMP_BASE + 0x53,
];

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

/// The name of the function at `address`, or of the symbol whose import
/// entry it is, and whether another module defines it.
pub(crate) fn callee_name(image: &Image, address: u64) -> Option<(&str, bool)> {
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
        if params
            .iter()
            .chain([&ret])
            .all(|ty| placeable(image.isa, &passed_as(ty, abi)))
        {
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
        && prototype.params.iter().chain([&prototype.ret]).all(|ty| {
            placeable(
                image.isa,
                &passed_as(ty, super::soft_float::float_abi_at(image, address)),
            )
        })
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

fn supported(ty: &CType) -> bool {
    ty.is_pointer() || *ty == CType::Void || ty.integer().is_some_and(|(bits, _)| bits <= 64)
}

fn placeable(isa: Isa, ty: &CType) -> bool {
    supported(ty) || float_register(isa, ty).is_some()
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

#[derive(Clone, Copy)]
pub(crate) enum Location {
    Register(u16),
    Stack(i64),
    /// The low word in the register, the high word at the stack offset.
    Split(u16, i64),
    /// From the single float register of this number: a float in it alone, a
    /// double in it and the next, which make one double register.
    Float(u8),
}

pub(super) fn register_words(isa: Isa) -> u16 {
    match isa {
        Isa::I386 => 0,
        Isa::RiscV32 | Isa::PowerPc => 8,
        _ => 4,
    }
}

pub(super) fn argument_register(isa: Isa, word: u16) -> u16 {
    if isa == Isa::Mips32 { word + 2 } else { word }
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
/// 64-bit value may begin, one bit each: any on i386, and on RISC-V any
/// register; elsewhere every second, as the stack's are aligned to eight.
pub(super) fn pair_starts(isa: Isa) -> u64 {
    match isa {
        Isa::I386 => u64::MAX,
        Isa::RiscV32 => 0x5555_5555_5555_55ff,
        _ => 0x5555_5555_5555_5555,
    }
}

pub(crate) fn locations(
    isa: Isa,
    abi: vlk_base::target::FloatAbi,
    params: &[CType],
) -> Option<Vec<(Location, bool)>> {
    let registers = register_words(isa);
    let mut word = 0u16;
    // The words of the stack taken so far.
    let mut stack = 0u16;
    let mut vfp = Vfp::default();
    let mut result = Vec::new();
    for ty in params {
        let ty = &passed_as(ty, abi);
        if let Some(precision) = float_register(isa, ty) {
            let double = precision == Precision::Double;
            match vfp.allocate(double) {
                Some(first) => result.push((Location::Float(first), double)),
                None => {
                    if double {
                        stack += stack % 2;
                    }
                    result.push((
                        Location::Stack(stack_first(isa) + i64::from(stack) * 4),
                        double,
                    ));
                    stack = stack.checked_add(if double { 2 } else { 1 })?;
                }
            }
            continue;
        }
        if !supported(ty) || *ty == CType::Void {
            return None;
        }
        let pair = wide(ty);
        let words = if pair { 2 } else { 1 };
        if word < registers {
            if pair && pair_starts(isa) >> (word % 64) & 1 == 0 {
                word += 1;
            }
            // RISC-V passes the high word of a value that starts in the last
            // register in the first word of the stack.
            if pair && word + 1 == registers {
                if isa != Isa::RiscV32 {
                    return None;
                }
                result.push((
                    Location::Split(argument_register(isa, word), stack_first(isa)),
                    pair,
                ));
                word = registers;
                stack = 1;
                continue;
            }
            if word < registers {
                result.push((Location::Register(argument_register(isa, word)), pair));
                word += words;
                continue;
            }
        }
        word = registers;
        if pair && pair_starts(isa) >> ((registers + stack) % 64) & 1 == 0 {
            stack += 1;
        }
        result.push((
            Location::Stack(stack_first(isa) + i64::from(stack) * 4),
            pair,
        ));
        stack = stack.checked_add(words)?;
    }
    Some(result)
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

/// The single registers s0 to s15 a call passes floats in, one bit each,
/// set while free. A double takes the lowest free aligned pair, a float the
/// lowest free register, which may be one a double's alignment skipped; once
/// one goes on the stack, every later one does too.
#[derive(Clone, Copy)]
struct Vfp(u16);

impl Default for Vfp {
    fn default() -> Self {
        Self(u16::MAX)
    }
}

impl Vfp {
    fn allocate(&mut self, double: bool) -> Option<u8> {
        let (taken, step) = if double { (0b11, 2) } else { (0b1, 1) };
        let first = (0..16)
            .step_by(step)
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
    // A local i386 function may use register arguments even when its source
    // declaration uses cdecl. Keep the physical arguments recovered from its body.
    if image.isa == Isa::I386
        && matches!(stmt, Stmt::Call { args: Some(args), .. }
            if args.iter().any(|arg| matches!(arg, Expr::Reg { .. })))
    {
        return false;
    }
    let inferred = types(program, target);
    let (params, ret) = match inferred {
        Some((params, ret)) => (params, Some(ret)),
        None => match inference::parameters(program, target) {
            Some(params) => (params, None),
            None => return false,
        },
    };
    let abi = super::soft_float::float_abi_at(image, target);
    let Some(locations) = locations(image.isa, abi, &params) else {
        return false;
    };
    let Stmt::Call {
        kind,
        convention,
        args,
        ..
    } = stmt
    else {
        return false;
    };
    if !convention.splits_wide_arguments() {
        return false;
    }
    let mut values = Vec::new();
    for (location, pair) in locations {
        let value = match location {
            Location::Register(register) => {
                if pair {
                    let (first, second) = (Expr::reg(register, 32), Expr::reg(register + 1, 32));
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
                let Some(offset) = kind.stack_offset(image.isa, *convention, offset) else {
                    return false;
                };
                join(Expr::reg(register, 32), stack_word(image.isa, offset))
            }
            Location::Float(first) => float_argument(first, pair),
            Location::Stack(offset) => {
                let Some(offset) = kind.stack_offset(image.isa, *convention, offset) else {
                    return false;
                };
                if pair {
                    let Some(high) = offset.checked_add(4) else {
                        return false;
                    };
                    let (first, second) =
                        (stack_word(image.isa, offset), stack_word(image.isa, high));
                    if high_first(image) {
                        join(second, first)
                    } else {
                        join(first, second)
                    }
                } else {
                    stack_word(image.isa, offset)
                }
            }
        };
        values.push(value);
    }
    *args = Some(values);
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
/// float registers, or in ARM's float registers.
pub(crate) fn argument_bits(
    isa: Isa,
    abi: vlk_base::target::FloatAbi,
    ty: &CType,
) -> Option<Precision> {
    let passed = passed_as(ty, abi);
    ty.precision()
        .filter(|_| passed != *ty || float_register(isa, &passed).is_some())
}

fn stack_word(isa: Isa, offset: i64) -> Expr {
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
    let (low, high) = result_pair(isa, high_first);
    [
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: high,
                width: 64,
            },
            value: Expr::bin(
                BinOp::Shr,
                Expr::reg(TEMPORARIES[3], 64),
                Expr::constant(32),
            ),
            at: None,
        },
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: low,
                width: 64,
            },
            value: super::arm32::low(Expr::reg(TEMPORARIES[3], 64)),
            at: None,
        },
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

pub(super) fn split_remainder() -> [Stmt; 2] {
    [
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 2,
                width: 64,
            },
            value: super::arm32::low(Expr::reg(TEMPORARIES[2], 64)),
            at: None,
        },
        Stmt::Assign {
            dest: vlk_ir::ir::RegRef {
                index: 3,
                width: 64,
            },
            value: Expr::bin(
                BinOp::Shr,
                Expr::reg(TEMPORARIES[2], 64),
                Expr::constant(32),
            ),
            at: None,
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(isa: Isa, abi: vlk_base::target::FloatAbi, params: &[CType]) -> Vec<String> {
        locations(isa, abi, params)
            .expect("scalar parameters have places")
            .into_iter()
            .map(|(location, pair)| match location {
                Location::Register(register) => format!("r{register}"),
                Location::Stack(offset) => format!("sp+{offset}"),
                Location::Split(register, offset) => format!("r{register}:sp+{offset}"),
                Location::Float(first) if pair => format!("d{}", first / 2),
                Location::Float(first) => format!("s{first}"),
            })
            .collect()
    }

    fn places(isa: Isa, words_before: usize) -> Vec<String> {
        let mut params = vec![CType::U32; words_before];
        params.extend([CType::U64, CType::U32]);
        named(isa, vlk_base::target::FloatAbi::Double, &params).split_off(words_before)
    }

    fn arm(params: &str) -> Vec<String> {
        let params: Vec<CType> = params
            .chars()
            .map(|kind| match kind {
                'f' => CType::Named("float".to_owned()),
                'd' => CType::Named("double".to_owned()),
                'l' => CType::U64,
                _ => CType::I32,
            })
            .collect();
        named(Isa::Arm32, vlk_base::target::FloatAbi::Double, &params)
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
