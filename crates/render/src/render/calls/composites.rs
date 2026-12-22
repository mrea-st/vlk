//! Calls of 32-bit ARM functions that take or return a structure or union
//! by value: the call passes each such value as the words its storage
//! holds, which the printed call gathers back into the value.

use crate::render::expr::Ctx;
use vlk_ir::ir::{CallOutput, Expr, Stmt};
use vlk_types::types::{
    AbiLocation, AbiPiece, CType, DeclaredSignature, Passing, ValueAbi, type_of,
};

pub(super) fn signature<'a>(call: &Stmt, ctx: &'a Ctx<'_>) -> Option<&'a DeclaredSignature> {
    let Stmt::Call {
        target: Some(target),
        through: None,
        ..
    } = call
    else {
        return None;
    };
    ctx.ir.callee_composites.get(target)
}

/// Whether the declaration is one the program's code shows rather than its
/// debug information: that of a callee returning a structure recovered here.
pub(in crate::render) fn recovered(
    signature: &DeclaredSignature,
    ir: &vlk_ir::ir::FunctionIr,
) -> bool {
    matches!(&signature.ret, CType::Named(name)
        if name.strip_prefix("struct ").is_some_and(|name| ir.structures.iter().any(|structure| structure.name == name)))
}

/// The output a call of such a function returns a scalar in: the register
/// its declaration places the result in, which for a float depends on the
/// float convention.
pub(super) fn scalar_output<'a>(call: &'a Stmt, ctx: &Ctx<'_>) -> Option<Option<&'a CallOutput>> {
    let abi = signature(call, ctx)?.abi.as_ref().ok()?;
    let Some(result) = &abi.result else {
        return Some(None);
    };
    if result.aggregate {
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
    scalar: &dyn Fn(&Expr, &CType) -> String,
    ctx: &Ctx<'_>,
) -> Option<(Option<&'a Expr>, Vec<String>)> {
    let Stmt::Call {
        args: Some(values),
        convention,
        ..
    } = call
    else {
        return None;
    };
    let abi = signature.abi.as_ref().ok()?;
    let mut values = values.iter();
    let address = match abi.result.as_ref().map(|value| &value.passing) {
        Some(Passing::Indirect { pointer, .. }) if last_address(pointer, *convention) => {
            Some(values.next_back()?)
        }
        Some(Passing::Indirect { .. }) => Some(values.next()?),
        _ => None,
    };
    let mut printed = Vec::new();
    for ((_, ty), value) in signature.params.iter().zip(&abi.arguments) {
        let Passing::Direct(pieces) = &value.passing else {
            return None;
        };
        if !value.aggregate {
            printed.push(scalar(values.next()?, ty));
            continue;
        }
        let words: Vec<&Expr> = (0..pieces.len())
            .map(|_| values.next())
            .collect::<Option<_>>()?;
        printed.push(aggregate(ty, value, pieces, &words, ctx));
    }
    values.next().is_none().then_some((address, printed))
}

/// Whether a call passes the address of the result memory last: in a
/// register of its own, which calls list after the arguments.
fn last_address(pointer: &AbiLocation, convention: vlk_types::types::Convention) -> bool {
    matches!(pointer, AbiLocation::Register(register) if convention.indirect_result() == Some(*register))
}

/// The bytes of each word: four, or eight for a double register.
fn word_bytes(pieces: &[AbiPiece]) -> u64 {
    if pieces.iter().any(|piece| piece.bytes > 4) {
        8
    } else {
        4
    }
}

/// A compound literal of `ty` naming each member with the bits of the word
/// that holds it, or, where a member spans words, the words reinterpreted.
fn aggregate(
    ty: &CType,
    value: &ValueAbi,
    pieces: &[AbiPiece],
    words: &[&Expr],
    ctx: &Ctx<'_>,
) -> String {
    let word = word_bytes(pieces);
    if let Some(leaves) =
        vlk_analysis::analysis::layouts::leaves(&ctx.ir.members, ty, &value.defined_bits)
    {
        let mut members = Vec::new();
        let complete = leaves.iter().all(|leaf| {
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
                crate::render::expr::float_operand(value, precision, ctx, 0, false)
            } else {
                let Some((bits, signed)) = leaf.ty.integer() else {
                    return false;
                };
                let shift = if ctx.ir.big_endian {
                    (word - offset - leaf.width) * 8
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
    let words: Vec<_> = words
        .iter()
        .map(|value| crate::render::expr::print_value_at(value, ctx, word as u32 * 8, false).text)
        .collect();
    format!(
        "((union {{ {} words[{}]; {}; }}){{ .words = {{ {} }} }}).value",
        type_of(word as u8, false),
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
    let values = values.join(", ");
    let whole = |field: &CType| {
        !field.is_pointer() && field.integer().is_some_and(|(width, _)| width == bits)
    };
    let one_by_one = ctx.ir.structures.iter().any(|structure| {
        matches!(ty, CType::Named(name) if name.strip_prefix("struct ") == Some(&structure.name))
            && structure.fields.len() == words.len()
            && structure.fields.iter().all(|(_, field)| whole(field))
    });
    if one_by_one {
        return format!("({ty}){{ {values} }}");
    }
    format!(
        "((union {{ {} words[{}]; {}; }}){{ .words = {{ {values} }} }}).value",
        type_of(bytes, false),
        words.len(),
        crate::render::declaration(ty, "value"),
    )
}

/// The statement of a call whose callee returns a structure or union: the
/// value stored where the caller passed its address, or its words taken
/// into the registers the caller reads them from.
pub(super) fn returned(
    call: &Stmt,
    signature: &DeclaredSignature,
    text: &str,
    used: &[&CallOutput],
    assign: &dyn Fn(&CallOutput, String) -> String,
    ctx: &Ctx<'_>,
) -> Option<String> {
    let abi = signature.abi.as_ref().ok()?;
    let result = abi.result.as_ref().filter(|value| value.aggregate)?;
    let ty = &signature.ret;
    if let Passing::Indirect { .. } = result.passing {
        let Stmt::Call {
            args: Some(values),
            convention,
            ..
        } = call
        else {
            return None;
        };
        let Passing::Indirect { pointer, .. } = &result.passing else {
            return None;
        };
        let address = if last_address(pointer, *convention) {
            values.last()?
        } else {
            values.first()?
        };
        let address = crate::render::argument(address, ctx);
        if let Some((local, _)) = ctx
            .local_structures
            .get(&address)
            .filter(|(_, local)| local == ty)
        {
            return Some(format!("{local} = {text};"));
        }
        // A structure padded past what it defines, to be returned in memory
        // at all, is copied into the caller's memory only as far as that.
        let defined = result.defined_bytes();
        if defined.next_multiple_of(result.alignment) < result.size {
            let name = &ctx.call_outputs.temporary;
            return Some(format!(
                "{{\n    {} = {text};\n    __builtin_memcpy({address}, &{name}, {defined});\n}}",
                crate::render::declaration(ty, name)
            ));
        }
        return Some(format!(
            "*({} *)({address}) = {text};",
            ty.to_string().trim_end()
        ));
    }
    let Passing::Direct(pieces) = &result.passing else {
        return None;
    };
    if used.is_empty() {
        return Some(format!("{text};"));
    }
    let word = word_bytes(pieces);
    let unsigned = type_of(word as u8, false);
    let name = &ctx.call_outputs.temporary;
    let mut lines = vec![
        "{".to_owned(),
        format!(
            "    union {{ {} words[{}]; {}; }} {name} = {{ .value = {text} }};",
            unsigned,
            pieces.len(),
            crate::render::declaration(ty, "value"),
        ),
    ];
    for output in used {
        let mut parts = Vec::new();
        for (index, piece) in pieces.iter().enumerate() {
            let AbiLocation::Register(register) = piece.location else {
                return None;
            };
            let (holder, high) = register_half(register);
            if holder != output.register {
                continue;
            }
            parts.push(if high {
                format!("(uint64_t){name}.words[{index}] << 32")
            } else {
                format!("{name}.words[{index}]")
            });
        }
        if parts.is_empty() {
            return None;
        }
        lines.push(format!("    {}", assign(output, parts.join(" | "))));
    }
    lines.push("}".to_owned());
    Some(lines.join("\n"))
}

/// The register a result piece comes back in, and whether it is the upper
/// half of it: a single float is a half of its double register.
fn register_half(register: u16) -> (u16, bool) {
    let d0 = vlk_arch::arch::arm32::D0;
    match register.checked_sub(vlk_analysis::lift::pairs32::SINGLE_PARAMETER_BASE) {
        Some(single) if single < 32 => (d0 + single / 2, single % 2 == 1),
        _ => (register, false),
    }
}
