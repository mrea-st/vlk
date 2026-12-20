//! Where the values of a declared signature live when a function is
//! entered and left: the registers that carry the words of each logical
//! parameter, the objects passed in memory, and the object a result is
//! built in. The analysis records these facts and reads the objects in
//! memory through variables that hold their addresses; the IR keeps its
//! physical parameters and result.

use rustc_hash::FxHashSet;

use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_types::types::{
    AbiLocation, AbiPiece, AbiProfile, CType, Member, Param, Passing, RegisterClass, ValueAbi,
    sanitize,
};

use super::abi_objects;

mod fields;
mod words;

/// A register word of a logical parameter.
#[derive(Clone, Debug)]
pub struct Capture {
    pub register: u16,
    pub piece: AbiPiece,
    /// How the word is declared: as the register's whole 64 bits, or, on
    /// a 32-bit target, as the word or member the register holds.
    pub ty: CType,
    /// The logical parameter the word is of.
    pub parameter: usize,
    /// The 32-bit field of the parameter the word is, when the body reads
    /// the fields one at a time.
    pub field: Option<String>,
    /// The integer members the word holds, in order.
    pub parts: Vec<Member>,
    /// Whether the body may read the parameter itself for the word.
    pub direct: bool,
}

/// A variable that holds the address of an object passed in memory.
#[derive(Clone, Debug)]
pub struct Pointer {
    pub register: u16,
    pub offset: u64,
    /// The logical parameter the object is; `None` for the result.
    pub parameter: Option<usize>,
}

/// The object a result is built in.
#[derive(Clone, Debug)]
pub struct ResultObject {
    pub ty: CType,
    /// The register pieces it is returned in.
    pub pieces: Vec<AbiPiece>,
    /// Whether it is returned through memory the caller provides.
    pub indirect: bool,
    /// The 32-bit fields the body sets one at a time.
    pub fields: Vec<String>,
    /// The integer members each piece holds.
    pub parts: Vec<Vec<Member>>,
}

/// A logical parameter the body reads as a physical parameter of its own.
#[derive(Clone, Copy, Debug)]
pub struct Fixed {
    pub position: usize,
    /// Its register, or `None` for the stack parameter at that position.
    pub register: Option<u16>,
}

#[derive(Clone, Debug)]
pub struct Plan {
    /// The logical parameters, with the names the declaration gives them.
    pub params: Vec<(String, CType)>,
    pub variadic: bool,
    pub captures: Vec<Capture>,
    pub pointers: Vec<Pointer>,
    pub result: Option<ResultObject>,
    pub big_endian: bool,
    /// Whether the target is 32-bit, where each register is a word.
    pub words: bool,
    pub fixed: Vec<Fixed>,
    /// The parameters that arrive in a register of their own.
    pub kept: Vec<Param>,
    pub ret: CType,
    /// The register holding the address of the result object, which the
    /// body reads and writes it through, when it builds a result returned in
    /// memory as it would in the memory its caller passes.
    pub result_address: Option<u16>,
}

fn mask(value: &ValueAbi, piece: &AbiPiece) -> u64 {
    let start = piece.object_offset * 8;
    let end = start + piece.bytes * 8;
    let mut mask = 0;
    for &(offset, count) in &value.defined_bits {
        let low = offset.max(start);
        let high = (offset + count).min(end);
        if low < high {
            let bits = high - low;
            let range = u64::MAX >> (64 - bits);
            mask |= range << (low - start);
        }
    }
    mask
}

fn logical_type(ty: &CType, value: &ValueAbi, returned: bool) -> Option<CType> {
    if value.aggregate {
        return Some(ty.clone());
    }
    let wide_signed = match ty {
        CType::Int { bytes: 16, signed } => Some(*signed),
        CType::Named(name) => match name.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["__int128"] | ["signed", "__int128"] | ["__int128", "signed"] => Some(true),
            ["unsigned", "__int128"] | ["__int128", "unsigned"] => Some(false),
            _ => None,
        },
        _ => None,
    };
    if value.size > 8 || wide_signed.is_some() {
        let Some(signed) = wide_signed else {
            return None;
        };
        if value.size != 16
            || value.alignment != 16
            || !matches!(value.defined_bits.as_slice(), [(0, 128)])
        {
            return None;
        }
        let Passing::Direct(pieces) = &value.passing else {
            return None;
        };
        let registers = pieces.len() == 2
            && pieces[0].location != pieces[1].location
            && pieces.iter().enumerate().all(|(index, piece)| {
                matches!(piece.location, AbiLocation::Register(_))
                    && piece.class == Some(RegisterClass::Integer)
                    && piece.object_offset == index as u64 * 8
                    && piece.bytes == 8
            });
        let stack = !returned
            && matches!(
                pieces.as_slice(),
                [AbiPiece {
                    location: AbiLocation::Stack(_),
                    object_offset: 0,
                    bytes: 16,
                    class: None,
                }]
            );
        if !registers && !stack {
            return None;
        }
        return Some(CType::Named(
            if signed {
                "__int128"
            } else {
                "unsigned __int128"
            }
            .to_owned(),
        ));
    }
    if ty
        .integer()
        .is_some_and(|(bits, _)| u64::from(bits) != value.size * 8)
    {
        return None;
    }
    Some(ty.clone())
}

struct ValidatedAbi<'ir> {
    signature: &'ir vlk_types::types::DeclaredSignature,
    params: Vec<(String, CType)>,
    ret: CType,
    demanded: rustc_hash::FxHashMap<u16, u64>,
    captured: FxHashSet<u16>,
    /// The words whose padding the body reads.
    padded: FxHashSet<u16>,
}

/// Whether the definition is printed with the parameters its declaration
/// gives rather than those the analysis recovered.
#[must_use]
pub fn prints_declaration(ir: &FunctionIr) -> bool {
    validate(ir).is_some()
}

fn validate(ir: &FunctionIr) -> Option<ValidatedAbi<'_>> {
    let Some(signature) = ir.declared_signature.as_ref() else {
        return None;
    };
    let Ok(abi) = signature.abi.as_ref() else {
        return None;
    };
    if signature.params.len() != abi.arguments.len()
        || !abi
            .arguments
            .iter()
            .chain(&abi.result)
            .any(|value| value.aggregate)
        || signature.variadic
        || (abi.profile != AbiProfile::Aapcs32
            && ir
                .blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(stmt, Stmt::Call { .. })))
    {
        return None;
    }
    for (ty, value) in signature
        .params
        .iter()
        .map(|(_, ty)| ty)
        .zip(&abi.arguments)
        .chain(abi.result.iter().map(|value| (&signature.ret, value)))
    {
        if value.validate().is_err() {
            return None;
        }
        if value.aggregate {
            let Some(definition) = ir
                .definitions
                .iter()
                .find(|definition| definition.name == ty.to_string())
            else {
                return None;
            };
            if definition.size != value.size
                || definition.alignment != Some(value.alignment)
                || !definition.compatible_profiles.contains(&abi.profile)
            {
                return None;
            }
        }
    }
    let params: Option<Vec<_>> = signature
        .params
        .iter()
        .zip(&abi.arguments)
        .map(|((name, ty), value)| logical_type(ty, value, false).map(|ty| (sanitize(name), ty)))
        .collect();
    let Some(params) = params else { return None };
    let ret = match &abi.result {
        Some(value) => match logical_type(&signature.ret, value, true) {
            Some(ty) => ty,
            None => return None,
        },
        None => signature.ret.clone(),
    };
    if abi.result.as_ref().is_some_and(|value| matches!(&value.passing, Passing::Direct(pieces) if pieces.iter().any(|piece| !matches!(piece.location, AbiLocation::Register(_))))) {
        return None;
    }
    let return_masks: Vec<_> = match abi.result.as_ref().map(|value| (&value.passing, value)) {
        // The body returns a scalar as one value, whatever words carry it.
        Some((Passing::Direct(_), value))
            if abi.profile == AbiProfile::Aapcs32 && !value.aggregate =>
        {
            vec![u64::MAX >> (64 - value.size.min(8) * 8)]
        }
        Some((Passing::Direct(pieces), value)) => {
            pieces.iter().map(|piece| mask(value, piece)).collect()
        }
        _ => vec![0],
    };
    let Some(demanded) = crate::ssa::entry_demands(ir, &return_masks) else {
        return None;
    };
    let mut captured = FxHashSet::default();
    let mut padded = FxHashSet::default();
    for value in &abi.arguments {
        // A scalar on a 32-bit target stays the parameter the body reads.
        if abi.profile == AbiProfile::Aapcs32 && !value.aggregate {
            continue;
        }
        if let Passing::Direct(pieces) = &value.passing {
            for piece in pieces {
                let AbiLocation::Register(index) = piece.location else {
                    continue;
                };
                if !captured.insert(index) {
                    return None;
                }
                if demanded.get(&index).copied().unwrap_or(0) & !mask(value, piece) != 0 {
                    // Copied whole, a word carries the padding the object has.
                    if abi.profile != AbiProfile::Aapcs32 {
                        return None;
                    }
                    padded.insert(index);
                }
            }
        }
    }
    Some(ValidatedAbi {
        signature,
        params,
        ret,
        demanded,
        captured,
        padded,
    })
}

/// The plan of a function whose declared signature has an aggregate the
/// plan covers, reading the objects passed in memory through variables
/// that hold their addresses and the 32-bit fields of word pairs as
/// variables of their own; `None` leaves the function as it was.
pub fn prepare(ir: &mut FunctionIr) -> Option<Plan> {
    let Some(ValidatedAbi {
        signature,
        params,
        ret,
        demanded,
        captured,
        padded,
    }) = validate(ir)
    else {
        return returned_object(ir);
    };
    let Ok(abi) = signature.abi.as_ref() else {
        unreachable!("ABI validation requires a supported signature");
    };
    let words = abi.profile == AbiProfile::Aapcs32;
    let variadic = signature.variadic;
    let (mut storage, kept, fixed) = if words {
        words::storage(ir, &abi.arguments)?
    } else {
        (parameter_storage(&abi.arguments)?, Vec::new(), Vec::new())
    };
    let Some(result) = result_object(abi.result.as_ref(), &ret, &mut storage) else {
        return None;
    };
    let Storage {
        objects,
        pointer_parameters,
        captures,
    } = storage;
    let pointer_registers: FxHashSet<_> = objects
        .iter()
        .filter_map(|object| match object.source {
            abi_objects::Source::Register(index) => Some(index),
            abi_objects::Source::Stack(_) => None,
        })
        .collect();
    if ir.params.iter().any(|param| {
        !captured.contains(&param.index)
            && !pointer_registers.contains(&param.index)
            && !kept.iter().any(|kept| kept.index == param.index)
            && !captures
                .iter()
                .any(|capture| capture.register == param.index)
            && demanded.get(&param.index).copied().unwrap_or(0) != 0
    }) {
        return None;
    }
    let mut rewritten = ir.clone();
    let Some(bindings) = abi_objects::prepare(&mut rewritten, &objects) else {
        return None;
    };
    let pointers = bindings
        .into_iter()
        .zip(pointer_parameters)
        .map(|(binding, parameter)| Pointer {
            register: binding.register,
            offset: binding.offset,
            parameter,
        })
        .collect();
    let mut plan = Plan {
        params,
        variadic,
        captures,
        pointers,
        result,
        big_endian: ir.big_endian,
        words,
        fixed,
        kept,
        ret,
        result_address: None,
    };
    fields::project(&mut rewritten, &mut plan);
    fields::captures(&rewritten, &mut plan);
    for capture in &mut plan.captures {
        if padded.contains(&capture.register) {
            capture.parts.clear();
        }
    }
    mark_direct_captures(&rewritten, &mut plan);
    *ir = rewritten;
    Some(plan)
}

/// The plan of a function that returns by value the structure its result
/// address points at: the body builds it in an object of its own, which it
/// reaches through the variables the address passes to where that can be
/// followed, else through one variable holding the object's address in
/// place of the caller's, and keeps its other parameters as they are.
fn returned_object(ir: &mut FunctionIr) -> Option<Plan> {
    let register = ir.convention.indirect_result()?;
    let CType::Named(name) = &ir.ret_type else {
        return None;
    };
    let tag = name.strip_prefix("struct ")?.to_owned();
    let address = ir.params.iter().find(|param| param.index == register)?;
    if address.ty.pointee_struct() != Some(tag.as_str())
        || !ir.stack_params.is_empty()
        || ir.variadic
    {
        return None;
    }
    let kept: Vec<Param> = ir
        .params
        .iter()
        .filter(|param| param.index != register)
        .cloned()
        .collect();
    let size = ir
        .structures
        .iter()
        .find(|structure| structure.name == tag)
        .and_then(|structure| {
            structure.size.or_else(|| {
                structure
                    .fields
                    .iter()
                    .map(|(offset, ty)| {
                        offset
                            + CType::pointer_to(ty.clone())
                                .pointee_size()
                                .map_or(8, u64::from)
                    })
                    .max()
            })
        })?;
    let mut rewritten = ir.clone();
    let pointers = abi_objects::prepare(
        &mut rewritten,
        &[abi_objects::Object {
            offset: 0,
            size,
            source: abi_objects::Source::Register(register),
            output: true,
            defined_bits: vec![(0, size * 8)],
        }],
    )
    .map(|bindings| {
        *ir = rewritten;
        bindings
            .into_iter()
            .map(|binding| Pointer {
                register: binding.register,
                offset: binding.offset,
                parameter: None,
            })
            .collect::<Vec<_>>()
    });
    Some(Plan {
        params: kept
            .iter()
            .map(|param| (param.name.clone(), param.ty.clone()))
            .collect(),
        variadic: false,
        captures: Vec::new(),
        result_address: pointers.is_none().then_some(register),
        pointers: pointers.unwrap_or_default(),
        result: Some(ResultObject {
            ty: ir.ret_type.clone(),
            pieces: Vec::new(),
            indirect: true,
            fields: Vec::new(),
            parts: Vec::new(),
        }),
        big_endian: ir.big_endian,
        words: false,
        fixed: kept
            .iter()
            .enumerate()
            .map(|(position, param)| Fixed {
                position,
                register: Some(param.index),
            })
            .collect(),
        kept,
        ret: ir.ret_type.clone(),
    })
}

/// Where the values of a signature live on entry: the registers that
/// carry their bits and the objects passed in memory.
#[derive(Default)]
struct Storage {
    objects: Vec<abi_objects::Object>,
    /// The parameter each object stands for; `None` for the result.
    pointer_parameters: Vec<Option<usize>>,
    captures: Vec<Capture>,
}

/// The storage of each parameter; `None` where a parameter is split
/// between registers and the stack or its stack pieces do not line up.
fn parameter_storage(arguments: &[ValueAbi]) -> Option<Storage> {
    let mut storage = Storage::default();
    for (parameter, value) in arguments.iter().enumerate() {
        match &value.passing {
            Passing::Direct(pieces) => {
                let mut stack_base = None;
                for piece in pieces {
                    match piece.location {
                        AbiLocation::Register(register) => storage.captures.push(Capture {
                            register,
                            piece: piece.clone(),
                            ty: CType::U64,
                            parameter,
                            field: None,
                            parts: Vec::new(),
                            direct: false,
                        }),
                        AbiLocation::Stack(offset) => {
                            let Ok(object_offset) = i64::try_from(piece.object_offset) else {
                                return None;
                            };
                            let Some(base) = offset.checked_sub(object_offset) else {
                                return None;
                            };
                            if stack_base
                                .replace(base)
                                .is_some_and(|previous| previous != base)
                            {
                                return None;
                            }
                        }
                    }
                }
                if let Some(offset) = stack_base {
                    if pieces
                        .iter()
                        .any(|piece| matches!(piece.location, AbiLocation::Register(_)))
                    {
                        return None;
                    }
                    storage.objects.push(abi_objects::Object {
                        offset: 0,
                        size: value.size,
                        defined_bits: value.defined_bits.clone(),
                        source: abi_objects::Source::Stack(offset),
                        output: false,
                    });
                    storage.pointer_parameters.push(Some(parameter));
                }
            }
            Passing::Indirect { pointer, .. } => {
                storage.objects.push(abi_objects::Object {
                    offset: 0,
                    size: value.size,
                    defined_bits: value.defined_bits.clone(),
                    source: match pointer {
                        AbiLocation::Register(index) => abi_objects::Source::Register(*index),
                        AbiLocation::Stack(_) => return None,
                    },
                    output: false,
                });
                storage.pointer_parameters.push(Some(parameter));
            }
        }
    }
    Some(storage)
}

/// The object an aggregate or 16-byte result is built in, adding to
/// `storage` the memory a caller passes for it. The outer `None` is a
/// result passed in a way the plan does not cover.
fn result_object(
    value: Option<&ValueAbi>,
    ret: &CType,
    storage: &mut Storage,
) -> Option<Option<ResultObject>> {
    let result = match value {
        Some(value) if value.aggregate || value.size == 16 => {
            let (pieces, indirect) = match &value.passing {
                Passing::Direct(pieces) => (pieces.clone(), false),
                Passing::Indirect {
                    pointer: AbiLocation::Register(index),
                    ..
                } => {
                    storage.objects.push(abi_objects::Object {
                        offset: 0,
                        size: value.size,
                        defined_bits: value.defined_bits.clone(),
                        source: abi_objects::Source::Register(*index),
                        output: true,
                    });
                    storage.pointer_parameters.push(None);
                    (Vec::new(), true)
                }
                _ => return None,
            };
            Some(ResultObject {
                ty: ret.clone(),
                pieces,
                indirect,
                fields: Vec::new(),
                parts: Vec::new(),
            })
        }
        _ => None,
    };
    Some(result)
}

/// Lets a capture read as its parameter directly where it holds the whole
/// 64-bit value, the body never writes its register, and the parameter is
/// not volatile.
fn mark_direct_captures(ir: &FunctionIr, plan: &mut Plan) {
    let writes: FxHashSet<_> = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .flat_map(vlk_ir::ir::visit::statement_writes)
        .collect();
    let volatile = |ty: &CType| matches!(ty, CType::Named(name) if name.split_whitespace().any(|word| word == "volatile"));
    for capture in &mut plan.captures {
        if writes.contains(&capture.register)
            || capture.field.is_some()
            || capture.piece.bytes != 8
            || capture.ty != CType::U64
        {
            continue;
        }
        let ty = &plan.params[capture.parameter].1;
        if volatile(ty) || capture.parts.iter().any(|member| volatile(&member.ty)) {
            continue;
        }
        capture.direct = (capture.piece.object_offset == 0 && ty.integer() == Some((64, false)))
            || matches!(capture.parts.as_slice(), [member] if member.ty.integer() == Some((64, false)));
    }
}

#[cfg(test)]
mod tests;
