//! Calls of functions that take or return a structure or union by value:
//! the call passes each such value as the words its storage
//! holds, which the printed call gathers back into the value.

use super::arguments::Parameters;
use super::outputs;
use crate::render::expr::Ctx;
use crate::render::globals::View;
use crate::render::int::{ALL, Int, Printed};
use crate::render::lines::Body;
use crate::render::stmt::Assignment;
use vlk_analysis::types::layouts::Leaf;
use vlk_arch::arch::RegisterIndex;
use vlk_ir::ir::memory::split_offset;
use vlk_ir::ir::{Call, CallOutput, Expr, Operation, Stmt};
use vlk_types::types::{
    Abi, AbiLocation, AbiPiece, CType, Convention, DeclaredSignature, Passing, Precision,
    RegisterClass, ValueAbi, type_of,
};

pub(super) fn signature<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a DeclaredSignature> {
    let Some(Call {
        target: Some(target),
        through: None,
        ..
    }) = call.call()
    else {
        return None;
    };
    ctx.ir.callee_composite(*target)
}

/// The declaration of the function a call reaches through a pointer whose type says that it
/// returns a vector, as far as its result.
pub(super) fn pointed_vector(call: &Stmt, ctx: &Ctx<'_>) -> Option<DeclaredSignature> {
    let Call { convention, .. } = call.call()?;
    let (_, ret) = super::pointer_function(call, ctx)?;
    ret.vector_bytes()?;
    let layout = vlk_analysis::conventions::undescribed::value_layout(ret, ctx.isa)?;
    // Every format has the vectors of a convention in the same registers.
    let abi = Abi {
        floats: ctx.ir.float_abi,
        big_endian: ctx.ir.big_endian,
        ..Abi::new(*convention, vlk_base::target::Format::Elf)
    };
    Some(DeclaredSignature {
        params: Vec::new(),
        ret: ret.unqualified(),
        variadic: false,
        abi: abi.place(&[], None, Some(&layout)),
    })
}

/// Whether the declaration of the function `call` reaches has a part of the result in
/// `register`.
pub(super) fn returns_in(call: &Stmt, register: RegisterIndex, ctx: &Ctx<'_>) -> bool {
    let pointed = pointed_vector(call, ctx);
    let abi = signature(call, ctx).or(pointed.as_ref());
    let abi = abi.and_then(|signature| signature.abi.as_ref().ok());
    let result = abi.and_then(|abi| abi.result.as_ref());
    matches!(result.map(|result| &result.passing), Some(Passing::Direct(pieces))
        if pieces.iter().any(|piece| piece.location == AbiLocation::Register(register)))
}

/// Whether the declaration is one the program's code shows rather than its
/// debug information: that of a callee returning a structure recovered here.
pub(in crate::render) fn recovered(
    signature: &DeclaredSignature,
    ir: &vlk_ir::ir::FunctionIr,
) -> bool {
    signature
        .ret
        .structure()
        .is_some_and(|name| (ir.types.structures.iter()).any(|structure| structure.name == name))
}

/// The output a call of such a function returns a scalar in: the register
/// its declaration places the result in, which for a float depends on the
/// float convention.
pub(super) fn scalar_output<'a>(call: &'a Stmt, ctx: &Ctx<'_>) -> Option<Option<&'a CallOutput>> {
    let abi = signature(call, ctx)?.abi.as_ref().ok()?;
    let Some(result) = &abi.result else {
        return Some(None);
    };
    if result.aggregate || result.size > 8 {
        return Some(None);
    }
    let Passing::Direct(pieces) = &result.passing else {
        return Some(None);
    };
    let Some(AbiLocation::Register(register)) = pieces.first().map(|piece| piece.location) else {
        return Some(None);
    };
    Some(
        call.call_outputs()
            .iter()
            .find(|output| output.register == register),
    )
}

/// The address a callee returning its value in memory is passed, and the
/// arguments as the callee declares them; `None` where the words the call
/// passes do not match the declaration.
pub(super) fn arguments<'a>(
    call: &'a Stmt,
    signature: &DeclaredSignature,
    scalar: &dyn Fn(usize, &Expr, &CType) -> String,
    ctx: &Ctx<'_>,
) -> Option<(Option<&'a Expr>, Vec<String>)> {
    let Some(Call {
        args: Some(all),
        convention,
        ..
    }) = call.call()
    else {
        return None;
    };
    let abi = signature.abi.as_ref().ok()?;
    let mut values = all.iter();
    let mut last = all.len();
    let address = match abi.result.as_ref().map(|value| &value.passing) {
        Some(Passing::Indirect { pointer, .. }) if last_address(pointer, *convention) => {
            last -= 1;
            Some(values.next_back()?)
        }
        Some(Passing::Indirect { .. }) => Some(values.next()?),
        _ => None,
    };
    let mut printed = Vec::new();
    let params = signature.params.iter().zip(&abi.arguments);
    for (position, ((_, ty), value)) in params.enumerate() {
        let Passing::Direct(pieces) = &value.passing else {
            let address = crate::render::argument(values.next()?, ctx).text;
            printed.push(format!("*({} *)({address})", ty.to_string().trim_end()));
            continue;
        };
        if !value.aggregate && value.size <= 8 {
            printed.push(if in_float_register(pieces) {
                scalar(
                    position,
                    values.next()?,
                    &ty.held(ctx.isa, ctx.ir.float_abi),
                )
            } else {
                scalar(position, values.next()?, ty)
            });
            continue;
        }
        let words: Vec<&Expr> = (0..pieces.len())
            .map(|_| values.next())
            .collect::<Option<_>>()?;
        printed.push(aggregate(ty, value, pieces, &words, abi.convention, ctx));
    }
    let further = values.len();
    if signature.variadic && further != 0 {
        let each = super::arguments::arguments(call, &Parameters::Untyped, None, ctx);
        let further = each.iter().take(last).skip(last - further);
        printed.extend(further.map(|argument| argument.text(ctx)));
        return Some((address, printed));
    }
    (further == 0).then_some((address, printed))
}

fn in_float_register(pieces: &[AbiPiece]) -> bool {
    matches!(pieces, [piece] if piece.class == Some(RegisterClass::Simd)
        && matches!(piece.location, AbiLocation::Register(_)))
}

/// Whether a call passes the address of the result memory last: in a
/// register of its own, which calls list after the arguments.
fn last_address(pointer: &AbiLocation, convention: Convention) -> bool {
    matches!(pointer, AbiLocation::Register(register) if convention.indirect_result() == Some(*register))
}

/// The bytes of each word: four, or eight for a double register or where a
/// big-endian 64-bit register holds the bytes of a structure from its top.
fn word_bytes(pieces: &[AbiPiece], convention: Convention, big_endian: bool) -> u64 {
    if pieces.iter().any(|piece| {
        piece.bytes > 4
            || big_endian
                && !convention.splits_wide_arguments()
                && piece.class != Some(RegisterClass::Simd)
    }) {
        8
    } else {
        4
    }
}

/// The structure or union of type `ty` that `words` are read from where they are its bytes in
/// order, the first at an address with the alignment of the type. A scalar may be declared
/// with less alignment than its printed type has.
fn in_one_piece(
    ty: &CType,
    value: &ValueAbi,
    pieces: &[AbiPiece],
    words: &[&Expr],
    ctx: &Ctx<'_>,
) -> Option<String> {
    if ty.record().is_none() || pieces.first()?.bytes < value.alignment {
        return None;
    }
    let mut end = 0;
    let mut start: Option<&Expr> = None;
    for (piece, word) in pieces.iter().zip(words) {
        let Expr::Load { addr, width, .. } = word else {
            return None;
        };
        let (base, offset) = split_offset(addr);
        let (first, from) = split_offset(start.get_or_insert(addr));
        if piece.object_offset != end
            || u64::from(*width) != piece.bytes
            || crate::render::expr::copy_address(addr, *width, ctx).is_some()
            || base != first
            || offset.wrapping_sub(from) as u64 != end
        {
            return None;
        }
        end += piece.bytes;
    }
    // A global is declared by what else is read there.
    let start = start.filter(|start| end == value.size && !matches!(start, Expr::Const(..)))?;
    let text = crate::render::transfers::copy_address(start, end, View::Unsigned(1), ctx)?;
    Some(format!("*({} *)({text})", ty.to_string().trim_end()))
}

/// A compound literal of `ty` naming each member with the bits of the word
/// that holds it, or, where a member spans words, the words reinterpreted.
fn aggregate(
    ty: &CType,
    value: &ValueAbi,
    pieces: &[AbiPiece],
    words: &[&Expr],
    convention: Convention,
    ctx: &Ctx<'_>,
) -> String {
    if let Some(object) = in_one_piece(ty, value, pieces, words, ctx) {
        return object;
    }
    let word = word_bytes(pieces, convention, ctx.ir.big_endian);
    if let Some(mut leaves) =
        vlk_analysis::types::layouts::leaves(&ctx.ir.types.members, ty, &value.defined_bits)
    {
        let mut members = Vec::new();
        let complete = leaves.all(|leaf| {
            let Some((piece, value)) = pieces.iter().zip(words).find(|(piece, _)| {
                piece.object_offset <= leaf.offset
                    && leaf.offset + leaf.width <= piece.object_offset + piece.bytes
            }) else {
                return false;
            };
            let offset = leaf.offset - piece.object_offset;
            let text = if let Some(precision) = leaf.ty.precision() {
                if offset != 0 || leaf.width != piece.bytes {
                    return false;
                }
                let precision = if in_float_register(std::slice::from_ref(piece)) {
                    precision.held(ctx.isa, ctx.ir.float_abi)
                } else {
                    precision
                };
                crate::render::expr::float_operand(value, precision, ctx, 0, false)
            } else {
                let Some((bits, signed)) = leaf.ty.integer() else {
                    return false;
                };
                let shift = if ctx.ir.big_endian {
                    (word - piece.start(word, true) - offset - leaf.width) * 8
                } else {
                    offset * 8
                };
                if shift == 0 {
                    let declared = crate::render::expr::Declared {
                        bits,
                        signed,
                        param: false,
                        integer: true,
                        truth: false,
                    };
                    crate::render::expr::print_declared_value(value, ctx, Some(declared)).text
                } else {
                    let whole =
                        crate::render::expr::print_value_at(value, ctx, word as u32 * 8, false)
                            .address_integer()
                            .text;
                    format!(
                        "({})(({whole}) >> {shift})",
                        type_of(leaf.width as u8, signed)
                    )
                }
            };
            members.push(format!(".{} = {text}", leaf.path));
            true
        });
        if complete {
            return format!("({ty}){{ {} }}", members.join(", "));
        }
    }
    let words: Vec<_> = pieces
        .iter()
        .zip(words.iter().copied())
        .map(|(piece, value)| {
            let single = (piece.bytes == 4 && in_float_register(std::slice::from_ref(piece)))
                .then_some(Precision::Single)
                .filter(|single| single.held(ctx.isa, ctx.ir.float_abi) != *single)
                .map(|to| {
                    let from = Precision::Double;
                    Expr::apply(Operation::FloatConvert { from, to }, vec![value.clone()])
                });
            let value = single.as_ref().unwrap_or(value);
            let text = crate::render::expr::print_value_at(value, ctx, word as u32 * 8, false)
                .address_integer()
                .text;
            match piece.start(word, ctx.ir.big_endian) * 8 {
                0 => text,
                shift => format!("({})({text}) << {shift}", type_of(word as u8, false)),
            }
        })
        .collect();
    of_words(ty, word as u8, &words)
}

/// The value of type `ty` that `words` of `bytes` make up.
fn of_words(ty: &CType, bytes: u8, words: &[String]) -> String {
    format!(
        "((union {{ {} words[{}]; {}; }}){{ .words = {{ {} }} }}).value",
        type_of(bytes, false),
        words.len(),
        crate::render::declaration(ty, "value"),
        words.join(", ")
    )
}

/// The structure `ty` that a callee shown to take one on the stack is passed
/// in the register-wide `words`. A member of another type than its word takes
/// the bits of it.
pub(super) fn gathered(ty: &CType, words: &[Expr], ctx: &Ctx<'_>) -> String {
    let bytes = vlk_arch::arch::pointer_bytes(ctx.isa);
    let bits = u32::from(bytes) * 8;
    let integer = crate::render::expr::Declared {
        bits,
        signed: true,
        param: false,
        integer: true,
        truth: false,
    };
    let values: Vec<_> = words
        .iter()
        .map(|word| crate::render::expr::print_declared_value(word, ctx, Some(integer)).text)
        .collect();
    let whole = |field: &CType| {
        !field.is_pointer() && field.integer().is_some_and(|(width, _)| width == bits)
    };
    let one_by_one = ctx.ir.types.structures.iter().any(|structure| {
        ty.structure() == Some(structure.name.as_str())
            && structure.fields.len() == words.len()
            && structure.fields.iter().all(|(_, field)| whole(field))
    });
    if one_by_one {
        return format!("({ty}){{ {} }}", values.join(", "));
    }
    of_words(ty, bytes, &values)
}

/// The statement of a call whose callee returns a structure or union: the
/// value stored where the caller passed its address, or its words taken
/// into the registers the caller reads them from.
pub(super) fn returned(
    call: &Stmt,
    signature: &DeclaredSignature,
    text: &str,
    used: &[&CallOutput],
    assign: &dyn Fn(&CallOutput, Printed) -> Assignment,
    ctx: &Ctx<'_>,
) -> Option<Body> {
    let abi = signature.abi.as_ref().ok()?;
    let result = abi
        .result
        .as_ref()
        .filter(|value| value.aggregate || value.size > 8)?;
    let ty = &signature.ret;
    if let Passing::Indirect {
        pointer,
        returned_pointer,
    } = &result.passing
    {
        let Some(Call {
            args: Some(values),
            convention,
            ..
        }) = call.call()
        else {
            return None;
        };
        let address = if last_address(pointer, *convention) {
            values.last()?
        } else {
            values.first()?
        };
        let object = ctx
            .place(address)
            .and_then(|place| place.structure.as_ref());
        let address = crate::render::argument(address, ctx).text;
        if let [output] = used
            && *returned_pointer == Some(output.register)
        {
            let name = &ctx.call_outputs.temporary;
            let pointer = CType::pointer_to(ty.clone());
            return Some(Body::of_text(&format!(
                "{{\n    {} = ({pointer})({address});\n    *{name} = {text};\n    {}\n}}",
                crate::render::declaration(&pointer, name),
                assign(output, outputs::declared(name.clone(), &pointer)).statement(),
            )));
        }
        if let Some((local, _)) = object.filter(|(_, local)| local == ty) {
            return Some(Body::of(format!("{local} = {text};")));
        }
        // A structure padded past what it defines, to be returned in memory
        // at all, is copied into the caller's memory only as far as that.
        let defined = result.defined_bytes();
        if defined.next_multiple_of(result.alignment) < result.size {
            let name = &ctx.call_outputs.temporary;
            return Some(Body::of_text(&format!(
                "{{\n    {} = {text};\n    __builtin_memcpy({address}, &{name}, {defined});\n}}",
                crate::render::declaration(ty, name)
            )));
        }
        return Some(Body::of_text(&format!(
            "*({} *)({address}) = {text};",
            ty.to_string().trim_end()
        )));
    }
    let Passing::Direct(pieces) = &result.passing else {
        return None;
    };
    if used.is_empty() {
        return Some(Body::of_text(&format!("{text};")));
    }
    let word = word_bytes(pieces, abi.convention, ctx.ir.big_endian);
    if let Some(named) = named(signature, used, ctx) {
        let taken = |output: &CallOutput, leaf: &Leaf, value: &str| {
            assign(output, member(value, leaf, ctx))
        };
        if let [(output, leaf)] = named.as_slice() {
            return Some(Body::of(taken(output, leaf, text)));
        }
        let name = &ctx.call_outputs.temporary;
        let lines: Vec<_> = named
            .iter()
            .map(|(output, leaf)| format!("    {}\n", taken(output, leaf, name).statement()))
            .collect();
        return Some(Body::of_text(&format!(
            "{{\n    {} = {text};\n{}}}",
            crate::render::declaration(ty, name),
            lines.concat()
        )));
    }
    // Only a member tells the float a PowerPC register holds as a double.
    if ctx.isa.powerpc()
        && pieces
            .iter()
            .any(|piece| piece.class == Some(RegisterClass::Simd) && piece.bytes < 8)
    {
        return None;
    }
    let unsigned = type_of(word as u8, false);
    let name = &ctx.call_outputs.temporary;
    let mut lines = vec![
        "{".to_owned(),
        format!(
            "    union {{ {} words[{}]; {}; }} {name} = {{ .value = {text} }};",
            unsigned,
            result.size.div_ceil(word),
            crate::render::declaration(ty, "value"),
        ),
    ];
    for output in used {
        let mut parts = Vec::new();
        let mut strength = 9;
        for piece in pieces {
            let index = piece.object_offset / word;
            let AbiLocation::Register(register) = piece.location else {
                return None;
            };
            let (holder, high) = register_half(register);
            if holder != output.register {
                continue;
            }
            // A float is in the low bits of its register whatever the order, and so is a
            // structure of less than a word under some conventions.
            let unused = piece.start(word, ctx.ir.big_endian) * 8;
            // The bytes of the word past the structure are not set here, but the caller may
            // know that the callee leaves them zero.
            let short =
                unused == 0 && piece.bytes < word && piece.bytes * 8 < u64::from(output.dest.width);
            parts.push(if unused != 0 {
                format!("{name}.words[{index}] >> {unused}")
            } else if high {
                format!("(uint64_t){name}.words[{index}] << 32")
            } else if short {
                strength = 6;
                let below = if ctx.ir.big_endian {
                    word - piece.bytes
                } else {
                    0
                };
                let set = vlk_ir::ir::semantics::mask(piece.bytes as u32 * 8) << (below * 8);
                format!("{name}.words[{index}] & {set:#x}")
            } else {
                format!("{name}.words[{index}]")
            });
        }
        if parts.is_empty() {
            return None;
        }
        if parts.len() > 1 {
            strength = 4;
        }
        let joined = Printed::new(parts.join(" | "), Int::U64, ALL, strength);
        lines.push(format!("    {}", assign(output, joined).statement()));
    }
    lines.push("}".to_owned());
    Some(Body::of_text(&lines.join("\n")))
}

/// The member of the structure `signature` returns in registers that each of `used` takes.
fn named<'a>(
    signature: &DeclaredSignature,
    used: &[&'a CallOutput],
    ctx: &Ctx<'_>,
) -> Option<Vec<(&'a CallOutput, Leaf)>> {
    let abi = signature.abi.as_ref().ok()?;
    let result = abi.result.as_ref()?;
    let Passing::Direct(pieces) = &result.passing else {
        return None;
    };
    let end = pieces
        .iter()
        .map(|piece| piece.object_offset + piece.bytes)
        .max()?;
    let leaves: Vec<Leaf> = vlk_analysis::types::layouts::leaves(
        &ctx.ir.types.members,
        &signature.ret,
        &result.defined_bits,
    )?
    .take_while(|leaf| leaf.offset < end)
    .collect();
    let word = word_bytes(pieces, abi.convention, ctx.ir.big_endian);
    used.iter()
        .map(|output| {
            let mut held = pieces
                .iter()
                .filter(|piece| piece.location == AbiLocation::Register(output.register));
            let (piece, None) = (held.next()?, held.next()) else {
                return None;
            };
            let whole =
                |leaf: &&Leaf| leaf.offset == piece.object_offset && leaf.width == piece.bytes;
            if let Some(leaf) = leaves
                .iter()
                .find(|leaf| whole(leaf) && leaf.ty.precision().is_some())
            {
                return Some((*output, leaf.clone()));
            }
            // The low bits of the register are the member there where it has as many as the
            // variable that takes them.
            let declared = ctx.known(output.dest.index).declared.as_ref();
            let leaf = leaves
                .iter()
                .find(|leaf| lowest(leaf, piece, word, ctx.ir.big_endian))?;
            (whole(&leaf)
                || declared.is_some_and(|declared| u64::from(declared.bits) == leaf.width * 8))
            .then(|| (*output, leaf.clone()))
        })
        .collect()
}

/// The member `leaf` of the structure printed as `value`.
pub(super) fn member(value: &str, leaf: &Leaf, ctx: &Ctx<'_>) -> Printed {
    let ty = leaf.ty.held(ctx.isa, ctx.ir.float_abi);
    outputs::declared(format!("{value}.{}", leaf.path), &ty)
}

/// The one member that is read of the structure `call` returns in registers, and the
/// output that takes it.
pub(super) fn member_output<'a>(call: &'a Stmt, ctx: &Ctx<'_>) -> Option<(&'a CallOutput, Leaf)> {
    let signature = signature(call, ctx)?;
    if !signature.abi.as_ref().ok()?.result.as_ref()?.aggregate {
        return None;
    }
    let mut used = call.call_outputs().iter().filter(|output| {
        ctx.call_outputs.used(call, output) && !super::identity_output(call, output, ctx)
    });
    let (output, None) = (used.next()?, used.next()) else {
        return None;
    };
    named(signature, &[output], ctx)?.pop()
}

/// Whether the lowest bits of the register of `word` bytes that holds `piece` are `leaf`.
fn lowest(leaf: &Leaf, piece: &AbiPiece, word: u64, big_endian: bool) -> bool {
    let Some(offset) = leaf.offset.checked_sub(piece.object_offset) else {
        return false;
    };
    if big_endian {
        piece.start(word, true) + offset + leaf.width == word
    } else {
        offset == 0
    }
}

/// The register a result piece comes back in, and whether it is the upper
/// half of it: a single float is a half of its double register.
fn register_half(register: RegisterIndex) -> (RegisterIndex, bool) {
    let d0 = vlk_arch::arch::arm32::D0;
    match register.checked_sub(vlk_ir::ir::SINGLE_PARAMETER_BASE) {
        Some(single) if single < 32 => (d0 + single / 2, single % 2 == 1),
        _ => (register, false),
    }
}
