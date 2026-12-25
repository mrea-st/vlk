mod assignment;
mod stores;

pub(super) use assignment::Assignment;

use super::body::case_labels;
use super::lines::Body;
use super::{
    BinOp, CType, Ctx, Expr, Stmt, StmtKind, calls, condition, expr, int, naming, render_value,
    type_of,
};
use int::Printed;
use vlk_arch::arch::RegisterIndex;

/// A call's argument as the complete value of its physical operand.
pub(super) fn argument(value: &Expr, ctx: &Ctx<'_>) -> Printed {
    if let Expr::Reg { index, .. } = value
        && let Some(original) = &ctx.known(*index).go_word
    {
        return conformed(
            value,
            expr::print_value_at(value, ctx, 64, false),
            Some(original),
            ctx,
        );
    }
    if vlk_arch::arch::pointer_bytes(ctx.isa) == 4
        && matches!(
            value,
            Expr::Reg { width: ..=32, .. } | Expr::Load { width: ..=4, .. }
        )
    {
        return expr::print_value_at(value, ctx, 32, false);
    }
    // C passes an argument whose type has 64 bits in two words, also one whose value fits in
    // one.
    if vlk_arch::arch::pointer_bytes(ctx.isa) == 4
        && !matches!(
            value,
            Expr::Reg { .. } | Expr::Load { .. } | Expr::Const(..)
        )
        && int::value_width(value, ctx) <= 32
    {
        let printed = expr::print_value_at(value, ctx, 32, false);
        return if printed.kind == int::ValueKind::Integer && printed.ty.bits == 64 {
            printed.cast(32, false, int::ALL)
        } else {
            printed
        };
    }
    expr::print_value_at(value, ctx, 64, false)
}

/// A returned value, of which the caller sees what the return type holds.
pub(super) fn returned(value: &Expr, ctx: &Ctx<'_>) -> String {
    let printed = expr::print_declared_value(value, ctx, ctx.returned);
    conformed(value, printed, ctx.return_pointer_type.as_ref(), ctx).text
}

/// The value as C takes it into a pointer of type `pointer`, or into an
/// integer when that is None: C converts between the two only by a cast.
pub(super) fn conformed(
    value: &Expr,
    printed: Printed,
    pointer: Option<&CType>,
    ctx: &Ctx<'_>,
) -> Printed {
    let Some(CType::Pointer(target)) = pointer else {
        return printed.address_integer();
    };
    let mut printed = printed;
    if let Expr::Reg {
        index,
        width: width @ (8 | 16 | 32),
    } = value
        && ctx.known(*index).pointer.is_some()
    {
        printed = expr::print_value_at(&Expr::reg(*index, 64), ctx, 64, false);
        if u32::from(vlk_arch::arch::pointer_bits(ctx.isa)) > u32::from(*width) {
            let mask = vlk_ir::ir::semantics::mask(u32::from(*width));
            let address = printed.address_integer().within(6, false).text;
            return Printed::opaque(format!("({address} & 0x{mask:x})"), 13).pointing(target);
        }
    }
    let taken = expr::as_pointer(value, ctx);
    if let Some(address) = expr::local_offset_integer(taken, ctx).or_else(|| {
        // An end of a local already printed as one, as a loop's bound is; an
        // address printed otherwise may lie outside every local.
        ctx.bound_at(value)
            .filter(|bound| **bound == printed.text)
            .cloned()
    }) {
        return Printed::opaque(format!("({address})"), 13).pointing(target);
    }
    if matches!(value, Expr::Const(1.., _)) && !printed.is_pointer() {
        printed = expr::print_address(value, ctx);
    }
    match (&printed.kind, &printed.form) {
        (int::ValueKind::Pointer(_), _) => printed.converted_to(target),
        // Memory read whole is read as the pointer it holds.
        (_, int::Form::Memory(address)) if printed.ty.bits == 64 => Printed::pointer(
            format!(
                "*({}){address}",
                CType::pointer_to(CType::pointer_to(target.as_ref().clone()))
            ),
            12,
            Some(target.as_ref().clone()),
        ),
        _ if matches!(value, Expr::Const(0, _)) => printed,
        _ => expr::pointer_source(value, printed.address_integer().assigned(64)).pointing(target),
    }
}

pub(super) fn value_precision(value: &Expr, ctx: &Ctx<'_>) -> Option<vlk_types::types::Precision> {
    match value {
        Expr::Apply { op, .. } => op.result_precision(),
        Expr::Reg { index, .. } => ctx.known(*index).float,
        Expr::Load { addr, width, .. } => ctx
            .variable_at(addr)
            .and_then(|variable| variable.precision())
            .filter(|precision| precision.bits() / 8 == *width),
        _ => None,
    }
}

pub(super) fn stored_value(value: &Expr, bits: u32, ctx: &Ctx<'_>) -> int::Printed {
    if matches!(value, Expr::Const(..)) {
        let value = value.clone().low(bits.min(64) as u8);
        return expr::print_value_at(&value, ctx, bits, false);
    }
    let Some(precision) = value_precision(value, ctx) else {
        return expr::print_value_at(value, ctx, bits, false);
    };
    let value = expr::float_assignment(value, precision, ctx);
    expr::float_bits(value, precision)
}

pub(super) fn narrow_write(
    index: RegisterIndex,
    width: u8,
    value: String,
    ctx: &Ctx<'_>,
) -> String {
    if width < 64 && ctx.abi.is_some_and(|abi| abi.integer_capture(index)) {
        format!("({})({value})", type_of(width / 8, false))
    } else {
        value
    }
}

/// The values a word joins for `members`, each masked and shifted to its place in the
/// `word` bytes.
fn joined_members<'e>(
    value: &'e Expr,
    members: &[vlk_types::types::Member],
    piece: &vlk_types::types::AbiPiece,
    word: u64,
    big_endian: bool,
) -> Option<Vec<&'e Expr>> {
    use vlk_ir::ir::semantics::mask;
    fn masked(value: &Expr) -> (&Expr, u64) {
        match value {
            Expr::Bin {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } if let Some(kept) = rhs.known_bits() => (lhs.as_ref(), kept),
            value => (value, u64::MAX),
        }
    }
    fn terms<'e>(value: &'e Expr, out: &mut Vec<&'e Expr>) {
        match value {
            Expr::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
                ..
            } => {
                terms(lhs, out);
                terms(rhs, out);
            }
            value => out.push(value),
        }
    }
    let shift_of = |member: &vlk_types::types::Member| {
        let offset = piece.start(word, big_endian) + member.offset as u64 - piece.object_offset;
        8 * if big_endian {
            word - offset - member.width
        } else {
            offset
        }
    };
    let bits_of =
        |member: &vlk_types::types::Member| mask(member.width as u32 * 8) << shift_of(member);
    // Nothing reads what a term leaves in the other bits of the word.
    let returned = members
        .iter()
        .fold(0, |bits, member| bits | bits_of(member));
    let mut joined = Vec::new();
    terms(value, &mut joined);
    let mut values = vec![None; members.len()];
    for term in joined {
        let (term, kept) = match masked(term) {
            (shifted @ Expr::Bin { op: BinOp::Shl, .. }, kept) => (shifted, kept),
            _ => (term, u64::MAX),
        };
        let (part, shift) = match term {
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
                ..
            } => match rhs.as_ref() {
                Expr::Const(shift @ 0..64, _) => (lhs.as_ref(), *shift),
                _ => return None,
            },
            term => (term, 0),
        };
        let place = members
            .iter()
            .position(|member| shift_of(member) == shift)?;
        let bits = bits_of(&members[place]);
        let (inner, inner_kept) = masked(part);
        let held = mask(vlk_ir::ir::semantics::width(part)) & inner_kept;
        if kept & bits != bits || kept & held << shift & returned & !bits != 0 {
            return None;
        }
        let part = if inner_kept & bits >> shift == bits >> shift {
            inner
        } else {
            part
        };
        if values[place].replace(part).is_some() {
            return None;
        }
    }
    values.into_iter().collect()
}

fn aggregate_return(value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let abi = ctx.abi?;
    let result = abi.result.as_ref()?;
    if result.indirect {
        return Some(format!("return {};", result.name));
    }
    let values: &[Expr] = match value {
        Expr::Apply {
            op: vlk_ir::ir::Operation::Results,
            args,
        } => args,
        value => std::slice::from_ref(value),
    };
    if values.len() != result.pieces.len() {
        return None;
    }
    let float_members: Vec<_> = result
        .pieces
        .iter()
        .map(|(piece, _)| {
            let structure = result.ty.structure()?;
            if !ctx.arrays.contains_key(structure) {
                return None;
            }
            let offset = i64::try_from(piece.object_offset).ok()?;
            let member = ctx.members.get(&(structure.to_owned(), offset))?;
            let place = naming::Place::named(
                format!("{}.{}", result.name, member.name),
                member.ty.clone(),
            );
            let precision = place.precision()?;
            (member.width == piece.bytes
                && u64::from(precision.bits()) == piece.bytes.saturating_mul(8))
            .then_some((place.text, precision))
        })
        .collect();
    let joined: Vec<_> = result
        .pieces
        .iter()
        .zip(values)
        .enumerate()
        .map(|(index, ((piece, _), value))| {
            let members = result.parts.get(index).filter(|parts| parts.len() > 1)?;
            let word = u64::from(abi.result_word(piece));
            joined_members(value, members, piece, word, abi.big_endian)
        })
        .collect();
    let mut lines = Vec::new();
    let mut declares = false;
    let named_values = result.pieces.iter().zip(values).enumerate();
    for (index, ((_, name), value)) in named_values {
        if let Some((target, precision)) = &float_members[index] {
            lines.push(format!(
                "{target} = {};",
                expr::float_assignment(value, *precision, ctx).text
            ));
            continue;
        }
        let word = abi.result_word(&result.pieces[index].0);
        if let Some(members) = &joined[index] {
            for (member, value) in result.parts[index].iter().zip(members) {
                lines.push(format!(
                    "{}.{} = {};",
                    result.name,
                    member.name,
                    stored_value(value, member.width as u32 * 8, ctx).text
                ));
            }
            continue;
        }
        declares = true;
        lines.push(format!(
            "{} {name} = {};",
            type_of(word, false),
            stored_value(value, u32::from(word) * 8, ctx).text
        ));
    }
    for (index, (piece, name)) in result.pieces.iter().enumerate() {
        if float_members[index].is_some() || joined[index].is_some() {
            continue;
        }
        if let Some(members) = result
            .parts
            .get(index)
            .filter(|members| !members.is_empty())
        {
            let word = u64::from(abi.result_word(piece));
            for member in members {
                let offset =
                    piece.start(word, abi.big_endian) + member.offset as u64 - piece.object_offset;
                let shift = if abi.big_endian {
                    (word - offset - member.width) * 8
                } else {
                    offset * 8
                };
                let value = if shift == 0 {
                    name.clone()
                } else {
                    format!("{name} >> {shift}")
                };
                lines.push(format!("{}.{} = {value};", result.name, member.name));
            }
            continue;
        }
        let start = piece.start(u64::from(abi.result_word(piece)), abi.big_endian);
        let from = if start == 0 {
            format!("&{name}")
        } else {
            format!("(unsigned char *)&{name} + 0x{start:x}")
        };
        lines.push(format!(
            "__builtin_memcpy((unsigned char *)&{} + 0x{:x}, {from}, {});",
            result.name, piece.object_offset, piece.bytes
        ));
    }
    lines.push(format!("return {};", result.name));
    // The block keeps the names it declares apart from those of another return.
    Some(if declares {
        format!("{{\n    {}\n}}", lines.join("\n    "))
    } else {
        lines.join("\n")
    })
}

/// What `stmt` assigns: `None` for a variable that already holds its value or
/// is written otherwise, and for a statement of another kind.
pub(super) fn assignment(stmt: &Stmt, ctx: &Ctx<'_>) -> Option<Assignment> {
    let (dest, value) = match &stmt.kind {
        StmtKind::Assign { dest, value, .. } => (dest, value),
        StmtKind::Store {
            addr, value, width, ..
        } => return stores::assignment(addr, value, *width, ctx),
        _ => return None,
    };
    if ctx.known(dest.index).bound
        || ctx
            .goroutine
            .as_ref()
            .is_some_and(|goroutine| goroutine.is(dest.index))
        || ctx.extended_values.contains_key(&dest.index)
        || matches!(value, Expr::Reg { index, .. }
            if ctx.known(dest.index).parameter == Some(*index))
    {
        return None;
    }
    let plain = |target, text| Some(Assignment::plain(target, Printed::opaque(text, 0)));
    // A destination whose readers only use the low 32 bits takes its
    // 32-bit register name.
    let target = if ctx.known(dest.index).low {
        ctx.register(dest.index, 32)
    } else {
        ctx.register(dest.index, dest.width)
    };
    if ctx.abi.is_some_and(|abi| abi.integer_capture(dest.index)) {
        let value = stored_value(value, u32::from(dest.width), ctx).text;
        return plain(target, narrow_write(dest.index, dest.width, value, ctx));
    }
    if ctx.raw_vector(dest.index) {
        let value = expr::print(value, ctx, 64).address_integer().text;
        let value = if dest.width < 64 {
            format!(
                "(uint64_t)({value}) & 0x{:x}",
                vlk_ir::ir::semantics::mask(u32::from(dest.width))
            )
        } else {
            value
        };
        return plain(target, value);
    }
    if let Some(precision) = ctx.known(dest.index).float {
        return Some(Assignment::plain(
            target,
            expr::float_assignment(value, precision, ctx),
        ));
    }
    // The stack pointer moving reads as arithmetic, not a local's address.
    if dest.index == vlk_arch::arch::stack_pointer(ctx.isa) {
        return plain(
            target,
            expr::print_address(value, ctx).address_integer().text,
        );
    }
    // C keeps of the value what the destination is declared to hold.
    let declared = ctx.known(dest.index).declared;
    let pointer = ctx.known(dest.index).pointer.as_ref();
    let updates = vlk_ir::ir::visit::reads_register(value, dest.index);
    let declared = declared.map(|declared| expr::Declared {
        bits: if updates && ctx.known(dest.index).wraps {
            32
        } else {
            declared.bits
        },
        ..declared
    });
    let bits = declared.map_or(64, |declared| declared.bits);
    // The register keeps its own bits of the value, where the variable holds more. An address
    // of a 32-bit target is a whole pointer in C.
    let kept = u32::from(dest.width);
    let cut = (kept < bits && !ctx.known(dest.index).address && !expr::fits(value, kept, ctx))
        .then(|| value.clone().low(dest.width));
    let value = cut.as_ref().unwrap_or(value);
    let printed = expr::print_declared_value(value, ctx, declared);
    Some(Assignment::of(
        target,
        conformed(value, printed, pointer, ctx),
        bits,
        || never_overflows(stmt, bits, ctx),
    ))
}

/// Whether `stmt` adds a constant to a variable of `bits` bits and stays within its signed
/// type.
fn never_overflows(stmt: &Stmt, bits: u32, ctx: &Ctx<'_>) -> bool {
    let (Some(at), Some((register, by))) =
        (stmt.at, vlk_analysis::analysis::counters::step(stmt, bits))
    else {
        return false;
    };
    ctx.loops().exact_steps.get(&(at, register, bits)) == Some(&by)
}

pub(super) fn render_stmt(stmt: &Stmt, ctx: &Ctx<'_>) -> Body {
    if let (
        Stmt {
            kind: StmtKind::Ret { value, .. },
            ..
        },
        Some(plan),
    ) = (stmt, ctx.variadic)
    {
        if ctx.void_return {
            return Body::of_text(&format!("{}return;", plan.end("\n")));
        }
        let printed = match ctx.float_return {
            Some(precision) => expr::float_assignment(value, precision, ctx).text,
            None => returned(value, ctx),
        };
        // Reading an argument, or memory the list may be in, comes first.
        if super::variadic::unchanged_by_end(value, ctx) {
            return Body::of_text(&format!("{}return {printed};", plan.end("\n")));
        }
        return Body::of(format!(
            "{{ {} {} = {printed}; {}return {}; }}",
            ctx.return_type,
            plan.result,
            plan.end(" "),
            plan.result
        ));
    }
    let text = match &stmt.kind {
        StmtKind::Assign { dest, value, .. } if ctx.extended_values.contains_key(&dest.index) => {
            return Body::of(expr::extended::assignment(dest.index, value, ctx));
        }
        StmtKind::Assign { .. } => {
            if let Some(lines) = ctx
                .goroutine
                .as_ref()
                .and_then(|goroutine| goroutine.set(stmt, ctx))
            {
                return lines;
            }
            return assignment(stmt, ctx).map_or_else(Body::default, Body::of);
        }
        StmtKind::Store {
            addr, value, width, ..
        } => return Body::of(stores::render(addr, value, *width, ctx)),
        StmtKind::Brif {
            cond,
            width,
            lhs,
            rhs,
            target,
            ..
        } => format!(
            "if ({}) {{ {} }}",
            condition(*cond, *width, lhs, rhs, ctx),
            super::jumps::branch(*target, ctx)
        ),
        StmtKind::BrifFlags { cond, target, .. } => {
            format!(
                "if ({}(\"{}\")) {{ {} }}",
                ctx.condition_provider,
                cond.text(),
                super::jumps::branch(*target, ctx)
            )
        }
        StmtKind::Br { target, .. } => super::jumps::branch(*target, ctx),
        StmtKind::BrIndirect { target, .. } => super::jumps::indirect(target, ctx),
        StmtKind::Switch {
            width,
            index,
            cases,
            default,
            open,
            ..
        } => {
            let printed = expr::switch_index(index, *width, ctx);
            let mut text = format!("switch ({}) {{\n", printed.text);
            let mut start = 0;
            while start < cases.len() {
                let target = cases[start].1;
                let mut end = start + 1;
                while end < cases.len() && cases[end].1 == target {
                    end += 1;
                }
                let values: Vec<i64> = cases[start..end].iter().map(|(value, _)| *value).collect();
                for label in case_labels(&values, printed.ty) {
                    text.push_str(&format!(
                        "    {label}: {}\n",
                        super::jumps::branch(target, ctx)
                    ));
                }
                start = end;
            }
            if let Some(target) = default {
                text.push_str(&format!(
                    "    default: {}\n",
                    super::jumps::branch(*target, ctx)
                ));
            } else if *open {
                text.push_str("    default: __builtin_trap();\n");
            }
            text.push('}');
            text
        }
        StmtKind::Call(_) => return calls::render(stmt, ctx),
        StmtKind::Ret { value, .. } if ctx.abi.is_some_and(|abi| abi.result.is_some()) => {
            aggregate_return(value, ctx).expect("validated aggregate result pieces")
        }
        StmtKind::Ret {
            value:
                Expr::Apply {
                    op: vlk_ir::ir::Operation::Results,
                    args,
                },
            ..
        } if ctx.abi.is_some() && args.len() == 1 => {
            if let Some(precision) = ctx.float_return {
                format!(
                    "return {};",
                    expr::float_assignment(&args[0], precision, ctx).text
                )
            } else {
                format!("return {};", returned(&args[0], ctx))
            }
        }
        StmtKind::Ret {
            value:
                Expr::Apply {
                    op: vlk_ir::ir::Operation::Results,
                    args,
                },
            ..
        } if !ctx.results.is_empty()
            && super::results::slots(&ctx.results, ctx.isa) == args.len() =>
        {
            let mut args = args.iter();
            let values: Vec<String> = (ctx.results.iter())
                .map(|result| {
                    let words = args.by_ref().take(result.slots(ctx.isa).len());
                    let words: Vec<String> = words
                        .map(|arg| match result.ty.precision() {
                            Some(precision) => expr::float_assignment(arg, precision, ctx).text,
                            None => conformed(arg, stored_value(arg, 64, ctx), None, ctx).text,
                        })
                        .collect();
                    let words = words.join(", ");
                    if result.ty.vector_bytes().is_some() && ctx.results.len() > 1 {
                        format!("{{ {words} }}")
                    } else {
                        words
                    }
                })
                .collect();
            format!(
                "return ({}){{ {} }};",
                super::results::type_name(&ctx.results),
                values.join(", ")
            )
        }
        // Several values, the further ones in a comment.
        StmtKind::Ret {
            value:
                Expr::Apply {
                    op: vlk_ir::ir::Operation::Results,
                    args,
                },
            ..
        } if !ctx.void_return && !args.is_empty() => {
            let further: Vec<String> = args[1..].iter().map(|arg| render_value(arg, ctx)).collect();
            format!(
                "return {}; /* also returns {} */",
                returned(&args[0], ctx),
                further.join(", ")
            )
        }
        StmtKind::Ret { value, .. } => {
            // A function that returns nothing carries no meaningful value.
            if ctx.void_return {
                "return;".to_owned()
            } else if let Some(precision) = ctx.float_return {
                format!(
                    "return {};",
                    expr::float_assignment(value, precision, ctx).text
                )
            } else {
                format!("return {};", returned(value, ctx))
            }
        }
        StmtKind::Machine {
            instruction,
            inputs,
            outputs,
            ..
        } => return super::machine::render(*instruction, inputs, outputs, ctx),
        StmtKind::Unsupported { text, .. } => format!("/* unsupported: {text} */"),
        StmtKind::Trap(_) => "__builtin_trap();".to_owned(),
        StmtKind::ExceptionReturn => "vlk_exception_return();".to_owned(),
    };
    let mut body = Body::of_text(&text);
    if let Some(first) = body.lines.first_mut() {
        first.jumps = jumps(stmt, ctx);
    }
    body
}

/// The labels `stmt` jumps to.
fn jumps(stmt: &Stmt, ctx: &Ctx<'_>) -> Vec<u64> {
    let mut targets = match &stmt.kind {
        StmtKind::Br { target, .. }
        | StmtKind::Brif { target, .. }
        | StmtKind::BrifFlags { target, .. } => vec![*target],
        StmtKind::Switch { cases, default, .. } => cases
            .iter()
            .map(|(_, target)| *target)
            .chain(*default)
            .collect(),
        _ => Vec::new(),
    };
    targets.retain(|target| ctx.block_addresses.contains(target));
    targets
}
