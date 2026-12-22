mod stores;

use super::body::case_labels;
use super::{
    BinOp, CType, Ctx, Expr, Stmt, calls, condition, expr, int, naming, render_expr, render_value,
    type_of,
};

/// A store of `op(load(same address), rhs)` is a compound assignment.
fn update_of_same_location<'e>(
    addr: &Expr,
    value: &'e Expr,
    width: u8,
    ctx: &Ctx<'_>,
) -> Option<(&'static str, &'e Expr)> {
    // A mask to the stored width is the store's own truncation.
    let fits = |mask: &Expr| matches!(mask, Expr::Const(mask) if width < 8 && *mask == (1u64 << (u32::from(width) * 8)) - 1);
    let unmasked = |expr: &'e Expr| match expr {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if fits(rhs) => lhs.as_ref(),
        other => other,
    };
    let Expr::Bin { op, lhs, rhs } = unmasked(value) else {
        return None;
    };
    // Keep explicit address conversions and byte scaling on pointer updates.
    if expr::print(lhs, ctx, 64).is_pointer() || expr::print(rhs, ctx, 64).is_pointer() {
        return None;
    }
    let symbol = match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::And => "&",
        BinOp::Or => "|",
        BinOp::Xor => "^",
        BinOp::Mul => "*",
        _ => return None,
    };
    let reads_place = |operand: &'e Expr| matches!(unmasked(operand), Expr::Load { addr: read, width: read_width, .. } if expr::unmasked_object_address(read, ctx).as_ref() == addr && *read_width == width);
    if reads_place(lhs) {
        return Some((symbol, rhs));
    }
    // `x = y + x` is `x += y` where the operands commute.
    let commutes = matches!(
        op,
        BinOp::Add | BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Mul
    );
    (commutes && reads_place(rhs)).then_some((symbol, lhs))
}

fn without_update_mask(value: &Expr, bits: u32) -> &Expr {
    match value {
        Expr::Bin {
            op: BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(mask)
                if *mask == vlk_ir::ir::semantics::mask(bits)) =>
        {
            lhs
        }
        value => value,
    }
}

/// A call's argument as the complete value of its physical operand.
pub(super) fn argument(value: &Expr, ctx: &Ctx<'_>) -> String {
    if let Expr::Reg { index, .. } = value
        && let Some(original) = ctx.go_word_types.get(index)
    {
        let pointer = original.is_pointer().then(|| original.to_string());
        return conformed(
            value,
            expr::print_value_at(value, ctx, 64, false),
            pointer.as_deref(),
            ctx,
        );
    }
    if vlk_arch::arch::pointer_bytes(ctx.isa) == 4
        && matches!(
            value,
            Expr::Reg { width: ..=32, .. } | Expr::Load { width: ..=4, .. }
        )
    {
        return expr::render_value_at(value, ctx, 32, false);
    }
    render_value(value, ctx)
}

/// A returned value, of which the caller sees what the return type holds.
pub(super) fn returned(value: &Expr, ctx: &Ctx<'_>) -> String {
    let printed = expr::print_declared_value(value, ctx, ctx.returned);
    conformed(value, printed, ctx.return_pointer_type.as_deref(), ctx)
}

/// The value as C takes it into a pointer of type `pointer`, or into an
/// integer when that is None: C converts between the two only by a cast.
/// Whether a pointer to `target` is a pointer of type `ty`, however the two spell an
/// integer, or differs from it only in the signedness of an integer it points to, which
/// C converts without a cast.
fn same_pointer_up_to_sign(target: &CType, ty: &str) -> bool {
    fn pointed(ty: &str) -> (String, usize) {
        let base = ty.trim_end_matches(['*', ' ']);
        let depth = ty.bytes().filter(|byte| *byte == b'*').count();
        let base = vlk_types::types::fixed_width_integer(base)
            .map_or_else(|| base.to_owned(), |ty| ty.to_string());
        (base, depth)
    }
    let spelled = CType::pointer_to(target.clone()).to_string();
    if spelled.trim_end() == ty.trim_end() {
        return true;
    }
    if [spelled.as_str(), ty].iter().any(|ty| ty.contains('(')) {
        return false;
    }
    let (from, to) = (pointed(&spelled), pointed(ty));
    let unsigned = |(base, depth): &(String, usize)| match base.strip_prefix("int") {
        Some(width) if *depth == 1 && width.ends_with("_t") => (format!("uint{width}"), 1),
        _ => (base.clone(), *depth),
    };
    from == to || unsigned(&from) == unsigned(&to)
}

pub(super) fn conformed(
    value: &Expr,
    printed: int::Printed,
    pointer: Option<&str>,
    ctx: &Ctx<'_>,
) -> String {
    if let Some(ty) = pointer
        && let Expr::Reg {
            index,
            width: width @ (8 | 16 | 32),
        } = value
        && u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8 > u32::from(*width)
        && ctx.pointer_types.contains_key(index)
    {
        let address =
            expr::print_value_at(&Expr::reg(*index, 64), ctx, 64, false).address_integer();
        let mask = vlk_ir::ir::semantics::mask(u32::from(*width));
        return format!("({ty})({} & 0x{mask:x})", address.within(6, false).text);
    }
    let pointer_value = if pointer.is_some()
        && vlk_arch::arch::pointer_bytes(ctx.isa) == 4
        && let Expr::Reg { index, width: 32 } = value
        && ctx.pointer_types.contains_key(index)
    {
        Some(Expr::reg(*index, 64))
    } else {
        None
    };
    let value = pointer_value.as_ref().unwrap_or(value);
    let printed = if pointer_value.is_some() {
        expr::print_value_at(value, ctx, 64, false)
    } else {
        printed
    };
    if let Some(ty) = pointer
        && let Some(address) = expr::local_offset_integer(value, ctx).or_else(|| {
            // An end of a local already printed as one, as a loop's bound is; an
            // address printed otherwise may lie outside every local.
            ctx.frame_bounds
                .get(&expr::render_expr(value, ctx))
                .filter(|bound| **bound == printed.text)
                .cloned()
        })
    {
        return format!("({ty})({address})");
    }
    let printed = if pointer.is_some() && matches!(value, Expr::Const(_)) && !printed.is_pointer() {
        expr::print_address(value, ctx)
    } else {
        printed
    };
    if pointer.is_some_and(|ty| matches!(ty.trim(), "char *" | "const char *"))
        && printed.is_pointer()
        && printed.text.starts_with('"')
        && matches!(value, Expr::Const(address) if ctx.strings.contains_key(address))
    {
        return printed.text;
    }
    if pointer.is_some_and(|ty| declared_functions(value, ty, ctx)) {
        return printed.text;
    }
    let target = naming::pointer_target(value, ctx);
    if printed.is_pointer()
        && !function_address(value, ctx)
        && target
            .as_ref()
            .is_none_or(|ty| !matches!(ty, CType::Function { .. }))
        && ((pointer == Some("const void *")
            && !target
                .as_ref()
                .is_some_and(|ty| qualified_target(ty, &["volatile"])))
            || (pointer == Some("void *")
                && !target
                    .as_ref()
                    .is_some_and(|ty| qualified_target(ty, &["const", "volatile"])))
            || target.as_ref().is_some_and(|target| {
                pointer.is_some_and(|parameter| implicit_pointer_qualification(target, parameter))
            })
            || (target == Some(CType::Void) && pointer.is_some_and(|ty| ty.ends_with('*'))))
    {
        return printed.text;
    }
    match pointer {
        Some(ty)
            if printed.is_pointer()
                && (((matches!(value, Expr::Const(_) | Expr::Select { .. })
                    || (matches!(value, Expr::Bin { .. }) && ty.trim_end() != "void *"))
                    && naming::pointer_target(value, ctx).is_none())
                    || naming::pointer_target(value, ctx)
                        .is_some_and(|target| !same_pointer_up_to_sign(&target, ty))) =>
        {
            format!("({ty}){}", printed.within(12, false).text)
        }
        // Memory read whole is read as the pointer it holds.
        Some(ty)
            if !printed.is_pointer()
                && let Expr::Load { addr, width: 8, .. } = value
                && expr::copy_address(addr, 8, ctx).is_none()
                && let Some(address) = printed
                    .text
                    .strip_prefix("*(uint64_t *)")
                    .or_else(|| printed.text.strip_prefix("*(int64_t *)")) =>
        {
            format!("*({}){address}", pointer_to(ty))
        }
        Some(ty) if !printed.is_pointer() && !matches!(value, Expr::Const(0)) => {
            format!(
                "({ty}){}",
                expr::pointer_source(value, printed.assigned(64))
                    .within(12, false)
                    .text
            )
        }
        None => printed.address_integer().text,
        _ => printed.text,
    }
}

/// The type, written as `ty` is, of a pointer to a `ty`.
fn pointer_to(ty: &str) -> String {
    match ty.split_once("(*") {
        Some((ret, declarator)) => format!("{ret}(**{declarator}"),
        None => format!("{ty}*"),
    }
}

/// Whether `value` names functions each declared as `ty` points to, which
/// C converts to the pointer without a cast.
fn declared_functions(value: &Expr, ty: &str, ctx: &Ctx<'_>) -> bool {
    match value {
        Expr::Const(address) => ctx.callee_signatures.get(address).is_some_and(|signature| {
            CType::pointer_to(CType::Function {
                params: signature.params.iter().map(|(_, ty)| ty.clone()).collect(),
                ret: Box::new(signature.ret.clone()),
                variadic: signature.variadic,
                convention: vlk_types::types::Convention::Cdecl,
            })
            .to_string()
                == ty.trim_end()
        }),
        Expr::Select { then, els, .. } => {
            declared_functions(then, ty, ctx) && declared_functions(els, ty, ctx)
        }
        _ => false,
    }
}

fn function_address(value: &Expr, ctx: &Ctx<'_>) -> bool {
    match value {
        Expr::Const(address) => {
            ctx.symbols.functions.contains_key(address) && !ctx.number(*address)
        }
        Expr::Select { then, els, .. } => function_address(then, ctx) || function_address(els, ctx),
        _ => false,
    }
}

fn qualified_target(ty: &CType, qualifiers: &[&str]) -> bool {
    match ty {
        CType::Array(element) => qualified_target(element, qualifiers),
        CType::Named(name) => name
            .split_whitespace()
            .any(|word| qualifiers.contains(&word)),
        _ => false,
    }
}

fn implicit_pointer_qualification(target: &CType, parameter: &str) -> bool {
    let Some(parameter) = parameter.trim_end().strip_suffix('*') else {
        return false;
    };
    let source = target.to_string();
    if source.contains(['*', '[', '(', ')']) || parameter.contains(['*', '[', '(', ')']) {
        return false;
    }
    for qualifier in ["const", "volatile"] {
        if source.split_whitespace().any(|word| word == qualifier)
            && !parameter.split_whitespace().any(|word| word == qualifier)
        {
            return false;
        }
    }
    let unqualified = |word: &&str| !matches!(*word, "const" | "volatile");
    source
        .split_whitespace()
        .filter(unqualified)
        .eq(parameter.split_whitespace().filter(unqualified))
}

pub(super) fn value_precision(value: &Expr, ctx: &Ctx<'_>) -> Option<vlk_types::types::Precision> {
    match value {
        Expr::Apply { op, .. } => op.result_precision(),
        Expr::Reg { index, .. } => ctx.floats.get(index).copied(),
        Expr::Load { addr, width, .. } => ctx
            .slots
            .get(&render_expr(addr, ctx))
            .and_then(|name| ctx.local_floats.get(name))
            .filter(|precision| precision.bits() / 8 == *width)
            .copied(),
        _ => None,
    }
}

pub(super) fn stored_value(value: &Expr, bits: u32, ctx: &Ctx<'_>) -> int::Printed {
    if let Expr::Const(value) = value {
        let value = Expr::Const(value & vlk_ir::ir::semantics::mask(bits));
        return expr::print_value_at(&value, ctx, bits, false);
    }
    let Some(precision) = value_precision(value, ctx) else {
        return expr::print_value_at(value, ctx, bits, false);
    };
    let value = expr::float_assignment(value, precision, ctx);
    expr::float_bits(value, precision)
}

pub(super) fn narrow_write(index: u16, width: u8, value: String, ctx: &Ctx<'_>) -> String {
    if width < 64 && ctx.abi.is_some_and(|abi| abi.integer_capture(index)) {
        format!("({})({value})", type_of(width / 8, false))
    } else {
        value
    }
}

/// The 32-bit words a value joins, in address order: each a word masked
/// and shifted to its place in the eight bytes.
fn result_words(value: &Expr, count: usize, big_endian: bool) -> Option<Vec<&Expr>> {
    fn terms<'e>(value: &'e Expr, out: &mut Vec<&'e Expr>) {
        match value {
            Expr::Bin {
                op: BinOp::Or,
                lhs,
                rhs,
            } => {
                terms(lhs, out);
                terms(rhs, out);
            }
            value => out.push(value),
        }
    }
    let mut joined = Vec::new();
    terms(value, &mut joined);
    let mut words = vec![None; count];
    for term in joined {
        let (word, shift) = match term {
            Expr::Bin {
                op: BinOp::Shl,
                lhs,
                rhs,
            } => match rhs.as_ref() {
                Expr::Const(shift) => (lhs.as_ref(), *shift),
                _ => return None,
            },
            term => (term, 0),
        };
        let Expr::Bin {
            op: BinOp::And,
            lhs: word,
            rhs: mask,
        } = word
        else {
            return None;
        };
        if !matches!(mask.as_ref(), Expr::Const(0xffff_ffff)) || shift % 32 != 0 {
            return None;
        }
        let place = usize::try_from(shift / 32).ok()?;
        let field = if big_endian {
            count.checked_sub(place + 1)?
        } else {
            place
        };
        if words.get_mut(field)?.replace(word.as_ref()).is_some() {
            return None;
        }
    }
    words.into_iter().collect()
}

fn aggregate_return(value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let Some(abi) = ctx.abi else {
        return None;
    };
    let Some(result) = abi.result.as_ref() else {
        return None;
    };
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
    if let [joined] = values
        && let Some(words) = result_words(joined, result.fields.len(), abi.big_endian)
    {
        let mut lines = vec!["{".to_owned()];
        for (field, value) in result.fields.iter().zip(words) {
            lines.push(format!(
                "    {}.{field} = {};",
                result.name,
                stored_value(value, 32, ctx).text
            ));
        }
        lines.push(format!("    return {};", result.name));
        lines.push("}".to_owned());
        return Some(lines.join("\n"));
    }
    if values.len() != result.pieces.len() {
        return None;
    }
    let float_members: Vec<_> = result
        .pieces
        .iter()
        .map(|(piece, _)| {
            let CType::Named(ty) = &result.ty else {
                return None;
            };
            let Some(structure) = ty.strip_prefix("struct ") else {
                return None;
            };
            if !ctx.arrays.contains_key(structure) {
                return None;
            }
            let Ok(offset) = i64::try_from(piece.object_offset) else {
                return None;
            };
            let Some(member) = ctx.members.get(&(structure.to_owned(), offset)) else {
                return None;
            };
            let place = naming::Place {
                text: format!("{}.{}", result.name, member.name),
                ty: member.ty.clone(),
            };
            let Some(precision) = place.precision() else {
                return None;
            };
            (member.width == piece.bytes
                && u64::from(precision.bits()) == piece.bytes.saturating_mul(8))
            .then_some((place.text, precision))
        })
        .collect();
    let mut lines = vec!["{".to_owned()];
    let named_values = result.pieces.iter().zip(values).enumerate();
    for (index, ((_, name), value)) in named_values {
        if let Some((target, precision)) = &float_members[index] {
            lines.push(format!(
                "    {target} = {};",
                expr::float_assignment(value, *precision, ctx)
            ));
            continue;
        }
        let word = abi.result_word(&result.pieces[index].0);
        lines.push(format!(
            "    {} {name} = {};",
            type_of(word, false),
            stored_value(value, u32::from(word) * 8, ctx).text
        ));
    }
    for (index, (piece, name)) in result.pieces.iter().enumerate() {
        if float_members[index].is_some() {
            continue;
        }
        if let Some(members) = result
            .parts
            .get(index)
            .filter(|members| !members.is_empty())
        {
            let word = u64::from(abi.result_word(piece));
            for member in members {
                let offset = member.offset as u64 - piece.object_offset;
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
                lines.push(format!("    {}.{} = {value};", result.name, member.name));
            }
            continue;
        }
        lines.push(format!(
            "    __builtin_memcpy((unsigned char *)&{} + 0x{:x}, &{name}, {});",
            result.name, piece.object_offset, piece.bytes
        ));
    }
    lines.push(format!("    return {};", result.name));
    lines.push("}".to_owned());
    Some(lines.join("\n"))
}

pub(crate) fn render_stmt(stmt: &Stmt, ctx: &Ctx<'_>) -> String {
    if let (Stmt::Ret { value, .. }, Some(plan)) = (stmt, ctx.variadic) {
        if ctx.void_return {
            return format!("va_end({});\nreturn;", plan.name);
        }
        let printed = match ctx.float_return {
            Some(precision) => expr::float_assignment(value, precision, ctx),
            None => returned(value, ctx),
        };
        // Reading an argument, or memory the list may be in, comes first.
        if super::variadic::unchanged_by_end(value, ctx) {
            return format!("va_end({});\nreturn {printed};", plan.name);
        }
        return format!(
            "{{ {} {} = {printed}; va_end({}); return {}; }}",
            ctx.return_type, plan.result, plan.name, plan.result
        );
    }
    match stmt {
        Stmt::Assign {
            dest,
            value: Expr::Reg { index, .. },
            ..
        } if ctx.parameter_variables.get(&dest.index) == Some(index) => String::new(),
        Stmt::Assign { dest, .. } if ctx.declared_bindings.contains(&dest.index) => String::new(),
        Stmt::Assign { dest, value, .. } if ctx.extended_values.contains_key(&dest.index) => {
            expr::extended::assignment(dest.index, value, ctx)
        }
        Stmt::Assign { dest, value, .. } => {
            // A destination whose readers only use the low 32 bits takes its
            // 32-bit register name.
            let target = if ctx.narrow_registers.contains(&dest.index)
                && dest.index != 0
                && !ctx.wide_parameters.contains(&dest.index)
            {
                ctx.register(dest.index, 32)
            } else {
                ctx.register(dest.index, dest.width)
            };
            if ctx.abi.is_some_and(|abi| abi.integer_capture(dest.index)) {
                let value = stored_value(value, u32::from(dest.width), ctx).text;
                return format!(
                    "{target} = {};",
                    narrow_write(dest.index, dest.width, value, ctx)
                );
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
                return format!("{target} = {value};");
            }
            if let Some(precision) = ctx.floats.get(&dest.index) {
                return format!(
                    "{target} = {};",
                    expr::float_assignment(value, *precision, ctx)
                );
            }
            // The stack pointer moving reads as arithmetic, not a local's address.
            if dest.index == vlk_arch::arch::stack_pointer(ctx.isa) {
                return format!(
                    "{target} = {};",
                    expr::print_address(value, ctx).address_integer().text
                );
            }
            // C keeps of the value what the destination is declared to hold.
            let declared = ctx.declared.get(&dest.index);
            if let Some((_, bits)) = vlk_analysis::analysis::counters::step(stmt)
                && declared.is_some_and(|declared| declared.signed && declared.bits == bits)
                && stmt
                    .origin()
                    .is_some_and(|at| ctx.exact_steps.contains(&(at, dest.index)))
            {
                return format!("++{target};");
            }
            let pointer = ctx.pointer_types.get(&dest.index).map(String::as_str);
            // Pointer arithmetic of a 32-bit target wraps at 32 bits itself.
            let value = match value {
                Expr::Bin {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } if pointer.is_some()
                    && vlk_arch::arch::pointer_bytes(ctx.isa) == 4
                    && matches!(rhs.as_ref(), Expr::Const(0xffff_ffff))
                    && expr::print(lhs, ctx, 64).is_pointer() =>
                {
                    lhs.as_ref()
                }
                value => value,
            };
            let printed = expr::print_declared_value(value, ctx, declared.copied());
            let bits = declared.map_or(64, |declared| declared.bits);
            let printed_strength = printed.precedence;
            let text = conformed(value, printed, pointer, ctx);
            if let Expr::Bin { op, lhs, .. } = without_update_mask(value, bits)
                && matches!(without_update_mask(lhs, bits), Expr::Reg { index, .. } if *index == dest.index)
                && let Some((symbol, strength)) = match op {
                    BinOp::Add if text.starts_with(&format!("{target} - ")) => Some(("-", 10)),
                    BinOp::Add => Some(("+", 10)),
                    BinOp::Sub => Some(("-", 10)),
                    BinOp::Mul => Some(("*", 11)),
                    BinOp::And => Some(("&", 6)),
                    BinOp::Or => Some(("|", 4)),
                    BinOp::Xor => Some(("^", 5)),
                    BinOp::Shl => Some(("<<", 9)),
                    BinOp::Shr | BinOp::Sar => Some((">>", 9)),
                    _ => None,
                }
                && (pointer.is_none() || matches!(op, BinOp::Add | BinOp::Sub))
                && printed_strength == strength
                && let Some(rhs) = text.strip_prefix(&format!("{target} {symbol} "))
            {
                // Keep the arithmetic printer's casts, masks and parentheses.
                return match (symbol, rhs) {
                    ("+", "1" | "0x1") => format!("++{target};"),
                    ("-", "1" | "0x1") => format!("--{target};"),
                    _ => format!("{target} {symbol}= {rhs};"),
                };
            }
            format!("{target} = {text};")
        }
        Stmt::Store {
            addr, value, width, ..
        } => stores::render(addr, value, width, ctx),
        Stmt::Brif {
            cond,
            lhs,
            rhs,
            target,
            ..
        } => format!(
            "if ({}) {{ {} }}",
            condition(*cond, lhs, rhs, ctx),
            super::jumps::branch(*target, ctx)
        ),
        Stmt::BrifFlags { cond, target, .. } => {
            format!(
                "if (/* {} */ true) {{ {} }}",
                cond.text(),
                super::jumps::branch(*target, ctx)
            )
        }
        Stmt::Br { target, .. } => match target {
            Some(target) => super::jumps::branch(*target, ctx),
            None => "goto <dynamic>;".to_owned(),
        },
        Stmt::BrIndirect { target, .. } => super::jumps::indirect(target, ctx),
        Stmt::Switch {
            index,
            cases,
            default,
            ..
        } => {
            let printed = expr::switch_index(index, ctx);
            let mut text = format!("switch ({}) {{\n", printed.text);
            let mut start = 0;
            while start < cases.len() {
                let target = cases[start].1;
                let mut end = start + 1;
                while end < cases.len() && cases[end].1 == target {
                    end += 1;
                }
                let values: Vec<i64> = cases[start..end].iter().map(|(value, _)| *value).collect();
                for label in case_labels(&values, printed.ty.signed) {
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
            }
            text.push('}');
            text
        }
        Stmt::Call { .. } => calls::render(stmt, ctx),
        Stmt::Ret { value, .. } if ctx.abi.is_some_and(|abi| abi.result.is_some()) => {
            aggregate_return(value, ctx).expect("validated aggregate result pieces")
        }
        Stmt::Ret {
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
                    expr::float_assignment(&args[0], precision, ctx)
                )
            } else {
                format!("return {};", returned(&args[0], ctx))
            }
        }
        Stmt::Ret {
            value:
                Expr::Apply {
                    op: vlk_ir::ir::Operation::Results,
                    args,
                },
            ..
        } if ctx.results > 0 && ctx.results == args.len() => {
            let values: Vec<String> = args
                .iter()
                .map(|arg| conformed(arg, stored_value(arg, 64, ctx), None, ctx))
                .collect();
            format!(
                "return ({}){{ {} }};",
                super::results::type_name(ctx.results),
                values.join(", ")
            )
        }
        // Several values, the further ones in a comment.
        Stmt::Ret {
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
        Stmt::Ret { value, .. } => {
            // A function that returns nothing carries no meaningful value.
            if ctx.void_return {
                "return;".to_owned()
            } else if let Some(precision) = ctx.float_return {
                format!("return {};", expr::float_assignment(value, precision, ctx))
            } else {
                format!("return {};", returned(value, ctx))
            }
        }
        Stmt::Machine {
            instruction,
            inputs,
            outputs,
            ..
        } => super::machine::render(*instruction, inputs, outputs, ctx),
        Stmt::Unsupported { text, .. } => format!("/* unsupported: {text} */"),
        Stmt::Trap { .. } => "__builtin_trap();".to_owned(),
        Stmt::ExceptionReturn { .. } => "vlk_exception_return();".to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::{pointer_to, same_pointer_up_to_sign};
    use vlk_types::types::CType;

    #[test]
    fn a_pointer_to_a_function_pointer_doubles_its_star() {
        assert_eq!(pointer_to("void *"), "void **");
        assert_eq!(pointer_to("int (*)(int)"), "int (**)(int)");
    }

    #[test]
    fn pointers_to_one_integer_spelled_two_ways_convert_without_a_cast() {
        let named = |name: &str| CType::Named(name.to_owned());
        assert!(same_pointer_up_to_sign(
            &named("short unsigned int"),
            "uint16_t *"
        ));
        assert!(same_pointer_up_to_sign(
            &CType::int(1, false),
            "unsigned char *"
        ));
        assert!(same_pointer_up_to_sign(
            &CType::pointer_to(named("unsigned int")),
            "uint32_t **"
        ));
        // `long` and `long long` are types of their own, as `char` is.
        for (target, ty) in [
            ("long unsigned int", "uint64_t *"),
            ("char", "int8_t *"),
            ("const unsigned char", "uint8_t *"),
            ("short unsigned int", "uint32_t *"),
        ] {
            assert!(!same_pointer_up_to_sign(&named(target), ty), "{target}");
        }
        assert!(!same_pointer_up_to_sign(
            &named("short unsigned int"),
            "uint16_t **"
        ));
    }

    #[test]
    fn pointers_differing_only_in_integer_signedness_convert_without_a_cast() {
        assert!(same_pointer_up_to_sign(&CType::int(8, true), "uint64_t *"));
        assert!(same_pointer_up_to_sign(&CType::int(1, false), "int8_t *"));
        assert!(same_pointer_up_to_sign(&CType::int(4, false), "uint32_t *"));
        assert!(!same_pointer_up_to_sign(&CType::int(8, true), "uint16_t *"));
        let pointer = CType::pointer_to(CType::int(4, true));
        assert!(!same_pointer_up_to_sign(&pointer, "uint32_t **"));
        assert!(!same_pointer_up_to_sign(
            &CType::Named("_Bool".into()),
            "int8_t *"
        ));
        assert!(!same_pointer_up_to_sign(
            &CType::Named("double".into()),
            "uint64_t *"
        ));
    }
}
