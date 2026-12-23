use rustc_hash::FxHashSet;

use super::{expression, identity_output, return_type, scalar_fusion, scalar_output};
use crate::render::expr::{self, Ctx};
use crate::render::int::{ALL, Int, Printed, Range, ValueKind};
use crate::render::stmt::Assignment;
use vlk_ir::ir::{Call, CallOutput, Expr, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::CType;

pub(super) fn precision(
    ty: Option<&vlk_types::types::CType>,
) -> Option<vlk_types::types::Precision> {
    let Some(ty) = ty else { return None };
    match ty.to_string().as_str() {
        "float" => Some(vlk_types::types::Precision::Single),
        "double" => Some(vlk_types::types::Precision::Double),
        _ => None,
    }
}

/// The value of a register when no variable is known to hold another type.
fn held(index: u16, ctx: &Ctx<'_>) -> Printed {
    let text = ctx.register(index, 64);
    if let Some(precision) = ctx.floats.get(&index) {
        Printed::float(text, *precision, 13)
    } else if let Some(CType::Pointer(target)) = ctx.pointer_types.get(&index) {
        Printed::pointer(text, 13, Some(target.as_ref().clone()))
    } else if let Some(declared) = ctx.declared.get(&index) {
        integer(text, declared.bits, declared.signed, ALL)
    } else {
        Printed::word(text)
    }
}

fn integer(text: String, bits: u32, signed: bool, exact: u32) -> Printed {
    Printed::new(text, Int::promoted(bits, signed), exact, 13).ranging(if signed {
        Range::Signed(bits)
    } else {
        Range::Unsigned(bits)
    })
}

/// The name of something declared as `ty`.
pub(super) fn declared(text: String, ty: &CType) -> Printed {
    if let Some(precision) = ty.precision() {
        Printed::float(text, precision, 13)
    } else if let CType::Pointer(target) = ty {
        Printed::pointer(text, 13, Some(target.as_ref().clone()))
    } else if let Some((bits, signed)) = ty.integer() {
        integer(text, bits, signed, ALL)
    } else {
        Printed::opaque(text, 13)
    }
}

/// A member of the structure that holds several results.
fn member(structure: &str, position: usize) -> Printed {
    integer(format!("{structure}.r{position}"), 64, true, ALL)
}

/// The low `width` bits of `value`, which a register that wide takes.
fn projected(value: Printed, width: u8) -> Printed {
    let value = value.address_integer();
    let width = u32::from(width);
    if width == 64 {
        return if value.exact < 64 {
            let exact = value.exact;
            value.cast(exact, false, ALL)
        } else {
            value
        };
    }
    if value.kind == ValueKind::Integer && value.unsigned_bits() <= width {
        return value;
    }
    match width {
        8 | 16 | 32 => value.cast(width, false, ALL),
        width => Printed::new(
            format!(
                "(uint64_t){} & 0x{:x}",
                value.within(12, false).text,
                vlk_ir::ir::semantics::mask(width)
            ),
            Int::U64,
            ALL,
            6,
        ),
    }
}

/// The low `bits` bits of `value`, in whatever type a destination converts from.
fn converting(value: Printed, bits: u32) -> Printed {
    let value = value.address_integer();
    if value.exact < bits {
        projected(value, 64)
    } else {
        value
    }
}

/// `value` as the variable that takes the output holds it.
fn assigned_value(output: &CallOutput, value: Printed, ctx: &Ctx<'_>) -> Printed {
    let (index, width) = (output.dest.index, output.dest.width);
    if let Some(precision) = ctx.floats.get(&index) {
        return if value.kind == ValueKind::Float(*precision) && width >= precision.bits() {
            value
        } else {
            let bits = projected(value, width);
            expr::bits_to_float(bits, *precision)
        };
    }
    if let Some(CType::Pointer(target)) = ctx.pointer_types.get(&index) {
        return if width == 64 && value.is_pointer() {
            value.converted_to(target)
        } else {
            projected(value, width).converted_to(target)
        };
    }
    match ctx.declared.get(&index) {
        // A byte may be a `_Bool`, whose conversion tests the whole value.
        Some(declared)
            if declared.integer
                && u32::from(width) >= declared.bits
                && (declared.bits > 8
                    || value.ty == Int::promoted(declared.bits, declared.signed)) =>
        {
            converting(value, declared.bits)
        }
        _ => projected(value, width),
    }
}

fn render_assignment(output: &CallOutput, value: Printed, ctx: &Ctx<'_>) -> String {
    Assignment::plain(
        ctx.register(output.dest.index, output.dest.width),
        assigned_value(output, value, ctx),
    )
    .statement()
}

/// The call as the value of its scalar result: the first member when the
/// callee returns several values in a structure.
fn value(call: &Stmt, ctx: &Ctx<'_>) -> Printed {
    let text = expression(call, ctx);
    if super::results(call, ctx).is_some() {
        return member(&text, 0);
    }
    let ty = return_type(call, ctx);
    if let Some(precision) = precision(ty) {
        return Printed::float(text, precision, 13);
    }
    if let Some(CType::Pointer(target)) = ty {
        return Printed::pointer(text, 13, Some(target.as_ref().clone()));
    }
    let Some((bits, signed)) = ty.and_then(CType::integer) else {
        return if super::expression::returns_word(call, ctx) {
            let word = u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8;
            integer(text, word, false, ALL)
        } else {
            Printed::opaque(text, 13)
        };
    };
    // A callee printed here leaves the whole register, of which its signed
    // type says the low half.
    let zero_extended = ctx.virtual_tables.signature(call, ctx).is_some()
        || matches!(
            &call.kind,
            StmtKind::Call(Call { target: Some(target), through: None, .. })
                if ctx.callee_signatures.contains_key(target)
                    || ctx.symbols.unused_parameters.get(target)
                        .is_some_and(|prototype| prototype.params.is_empty())
                    || *target == ctx.ir.addr
        );
    let exact = if zero_extended && signed && bits == 32 {
        32
    } else {
        ALL
    };
    integer(text, bits, signed, exact)
}

/// The lines that take what a callee returning a structure returns into
/// the destinations of `used`, when each is a member of it.
fn members(
    call: &Stmt,
    used: &[(usize, &CallOutput)],
    preserved: &[(usize, u16)],
    ctx: &Ctx<'_>,
) -> Option<String> {
    let Some(count) = super::results(call, ctx) else {
        return None;
    };
    // A register past what the callee returns is no member: it keeps a
    // line of its own.
    let mut positions = Vec::new();
    let mut past = Vec::new();
    for (index, output) in used {
        if preserved.iter().any(|(at, _)| at == index) {
            return None;
        }
        match super::result_position(call, output) {
            Some(position) if position < count => positions.push((*output, position)),
            _ => past.push(*output),
        }
    }
    if positions.is_empty() {
        return None;
    }
    let text = expression(call, ctx);
    let mut lines = Vec::new();
    if let [(output, position)] = positions.as_slice() {
        lines.push(render_assignment(output, member(&text, *position), ctx));
    } else {
        let Some(name) = ctx.call_outputs.results.get(&count) else {
            return None;
        };
        lines.push(format!("{name} = {text};"));
        for (output, position) in positions {
            lines.push(render_assignment(output, member(name, position), ctx));
        }
    }
    for output in past {
        let Some(source) = ctx.call_outputs.sources.get(&output.register) else {
            return None;
        };
        lines.push(format!(
            "{} /* also returned by the call */",
            render_assignment(output, Printed::word(source.clone()), ctx)
        ));
    }
    Some(lines.join("\n"))
}

/// The call as it is read in place of the variable it is assigned to.
pub(in crate::render) fn captured(call: &Stmt, ctx: &Ctx<'_>) -> Option<Printed> {
    let dest = scalar_fusion(call, ctx)?;
    if ctx.floats.contains_key(&dest.index) {
        return None;
    }
    let output = scalar_output(call, ctx)?;
    Some(assigned_value(output, value(call, ctx), ctx))
}

/// The return of the call itself, when `value` is every value the callee
/// returns in its structure, each as the call left it.
fn passed_on(call: &Stmt, value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    let Expr::Apply {
        op: vlk_ir::ir::Operation::Results,
        args,
    } = value
    else {
        return None;
    };
    if ctx.results != args.len()
        || super::results(call, ctx) != Some(ctx.results)
        || !call.preserved_output_sources().is_empty()
    {
        return None;
    }
    for (position, arg) in args.iter().enumerate() {
        let output = call
            .call_outputs()
            .iter()
            .find(|output| super::result_position(call, output) == Some(position));
        if !output.is_some_and(|output| *arg == Expr::reg(output.dest.index, 64)) {
            return None;
        }
    }
    Some(format!("return {};", expression(call, ctx)))
}

/// The return of the call itself, when `value` is the structure the callee
/// returns in registers, each as the call left it.
fn structure_passed_on(call: &Stmt, value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    use vlk_types::types::{AbiLocation, Passing};
    let own = ctx.abi?.result.as_ref()?;
    let signature = super::composites::signature(call, ctx)?;
    let result = signature.abi.as_ref().ok()?.result.as_ref()?;
    let Passing::Direct(pieces) = &result.passing else {
        return None;
    };
    let Expr::Apply {
        op: vlk_ir::ir::Operation::Results,
        args,
    } = value
    else {
        return None;
    };
    let same = signature.ret == own.ty
        && pieces.len() == args.len()
        && pieces.iter().zip(args).all(|(piece, arg)| {
            call.call_outputs().iter().any(|output| {
                piece.location == AbiLocation::Register(output.register)
                    && matches!(arg, Expr::Reg { index, width }
                        if *index == output.dest.index
                            && u64::from(*width) >= piece.bytes * 8
                            && *width <= output.dest.width)
            })
        });
    same.then(|| format!("return {};", expression(call, ctx)))
}

pub(in crate::render) fn returned(call: &Stmt, value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    // `va_end` comes between the call and the return.
    if ctx.variadic.is_some() {
        return None;
    }
    if let Some(text) =
        passed_on(call, value, ctx).or_else(|| structure_passed_on(call, value, ctx))
    {
        return Some(text);
    }
    let Some(dest) = scalar_fusion(call, ctx) else {
        return None;
    };
    if ctx.void_return || ctx.float_return.is_some() {
        return None;
    }
    if let (Expr::Reg { index, width }, Some(returned), Some(stored)) =
        (value, ctx.returned, ctx.declared.get(&dest.index))
        && *index == dest.index
        && *width <= dest.width
        && returned.integer
        && stored.integer
        && stored.bits >= returned.bits.min(u32::from(*width))
    {
        let value = self::value(call, ctx);
        let value = if u32::from(*width) >= returned.bits {
            converting(value, returned.bits)
        } else {
            projected(value, *width)
        };
        return Some(format!("return {};", value.text));
    }
    if *value != Expr::reg(dest.index, dest.width) {
        return None;
    }
    let captured = captured(call, ctx)?;
    let name = expression(call, ctx);
    let text = super::read_in(captured, dest.index, ctx, || {
        crate::render::returned(value, ctx)
    });
    super::reads_once([text.as_str()], &name, &ctx.register(dest.index, 64))
        .then(|| format!("return {text};"))
}

pub(in crate::render) fn render(call: &Stmt, ctx: &Ctx<'_>) -> String {
    let used: Vec<_> = call
        .call_outputs()
        .iter()
        .enumerate()
        .filter(|(_, output)| {
            ctx.call_outputs.used(call, output) && !identity_output(call, output, ctx)
        })
        .collect();
    let void = return_type(call, ctx) == Some(&vlk_types::types::CType::Void);
    let undefined =
        crate::render::render_value(&Expr::apply(vlk_ir::ir::Operation::Undefined, vec![]), ctx);
    let text = expression(call, ctx);
    if let Some(signature) = super::composites::signature(call, ctx) {
        let outputs: Vec<_> = used.iter().map(|(_, output)| *output).collect();
        let assign = |output: &CallOutput, value: Printed| render_assignment(output, value, ctx);
        if let Some(lines) =
            super::composites::returned(call, signature, &text, &outputs, &assign, ctx)
        {
            return lines;
        }
    }
    if used.is_empty() {
        return format!("{text};");
    }
    let scalar = scalar_output(call, ctx);
    let preserved = call.preserved_output_sources();
    if let Some(lines) = members(call, &used, &preserved, ctx) {
        return lines;
    }
    let scalar_value = self::value(call, ctx);
    if let [(index, output)] = used.as_slice()
        && scalar == Some(*output)
        && !preserved.iter().any(|(preserved, _)| preserved == index)
    {
        return render_assignment(output, scalar_value, ctx);
    }
    let mut reads = vlk_ir::ir::visit::statement_reads(call);
    reads.extend(
        call.call_outputs()
            .iter()
            .filter_map(|output| (scalar != Some(output)).then_some(output.register)),
    );
    let mut destinations = FxHashSet::default();
    if used.iter().all(|(_, output)| {
        output.dest.index >= VARIABLE_BASE
            && !ctx
                .declared
                .get(&output.dest.index)
                .is_some_and(|ty| ty.param)
            && destinations.insert(output.dest.index)
            && !reads.contains(&output.dest.index)
    }) {
        let primary = scalar.filter(|output| {
            used.iter()
                .any(|(index, used)| used == output && !preserved.iter().any(|(at, _)| at == index))
        });
        let mut lines = match primary {
            Some(output) => vec![render_assignment(output, scalar_value, ctx)],
            None => vec![format!("{text};")],
        };
        for (index, output) in &used {
            if primary == Some(*output) {
                continue;
            }
            let source = match preserved.iter().find(|(at, _)| at == index) {
                Some((_, source)) if ctx.names.contains_key(source) => held(*source, ctx),
                None if void => Printed::word(undefined.clone()),
                _ => Printed::word(ctx.call_outputs.sources[&output.register].clone()),
            };
            lines.push(format!(
                "{}{}",
                render_assignment(output, source, ctx),
                if void || preserved.iter().any(|(at, _)| at == index) {
                    ""
                } else {
                    " /* also returned by the call */"
                },
            ));
        }
        return lines.join("\n");
    }
    let temporary = &ctx.call_outputs.temporary;
    ctx.call_outputs
        .snapshot_sizes
        .borrow_mut()
        .insert(used.len());
    let mut lines = vec![
        "{".to_owned(),
        format!("    uint64_t {temporary}[{}];", used.len()),
    ];
    for (at, (index, _)) in used.iter().enumerate() {
        if let Some((_, source)) = preserved.iter().find(|(preserved, _)| preserved == index) {
            let value = match ctx.names.get(source) {
                Some(_) => held(*source, ctx).address_integer().text,
                None => ctx.call_outputs.sources[source].clone(),
            };
            lines.push(format!("    {temporary}[{at}] = {value};"));
        }
    }
    let scalar_at = used.iter().enumerate().find(|(_, (index, output))| {
        scalar == Some(*output) && !preserved.iter().any(|(preserved, _)| preserved == index)
    });
    match scalar_at {
        Some((at, _)) => lines.push(format!(
            "    {temporary}[{at}] = {};",
            scalar_value.address_integer().text
        )),
        None => lines.push(format!("    {text};")),
    }
    for (at, (index, output)) in used.iter().enumerate() {
        if preserved.iter().any(|(preserved, _)| preserved == index) || scalar == Some(*output) {
            continue;
        }
        let (source, comment) = if void {
            (undefined.clone(), "")
        } else {
            (
                ctx.call_outputs.sources[&output.register].clone(),
                " /* also returned by the call */",
            )
        };
        lines.push(format!("    {temporary}[{at}] = {source};{comment}"));
    }
    for (at, (_, output)) in used.iter().enumerate() {
        lines.push(format!(
            "    {}",
            render_assignment(output, Printed::word(format!("{temporary}[{at}]")), ctx)
        ));
    }
    lines.push("}".to_owned());
    lines.join("\n")
}
