use rustc_hash::FxHashSet;
use vlk_arch::arch::RegisterIndex;

use super::{expression, identity_output, return_type, scalar_fusion, scalar_output};
use crate::render::expr::{self, Ctx};
use crate::render::int::{ALL, Int, Printed, Range, ValueKind};
use crate::render::lines::{Body, Code};
use crate::render::stmt::Assignment;
use vlk_base::target::Isa;
use vlk_ir::ir::{Call, CallOutput, Expr, ResultRegister, Stmt, StmtKind, VARIABLE_BASE};
use vlk_types::types::CType;

/// The value of a register when no variable is known to hold another type.
fn held(index: RegisterIndex, ctx: &Ctx<'_>) -> Printed {
    let text = ctx.register(index, 64);
    if let Some(precision) = ctx.known(index).float {
        Printed::float(text, precision, 13)
    } else if let Some(CType::Pointer(target)) = ctx.known(index).pointer.as_ref() {
        Printed::pointer(text, 13, Some(target.as_ref().clone()))
    } else if let Some(declared) = ctx.known(index).declared {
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

/// A member of the `structure` that holds several results, or the only result: of a vector
/// its word `part`.
fn member(
    structure: &str,
    results: &[ResultRegister],
    (position, part): (usize, usize),
) -> Printed {
    let text = if results.len() > 1 {
        format!("{structure}.r{position}")
    } else {
        structure.to_owned()
    };
    let ty = &results[position].ty;
    if ty.vector_bytes().is_some() {
        return declared(format!("{text}[{part}]"), &CType::U64);
    }
    declared(text, ty)
}

/// Which of `results` is in `register`, and which part of it.
fn place(results: &[ResultRegister], register: RegisterIndex, isa: Isa) -> Option<(usize, usize)> {
    results.iter().enumerate().find_map(|(position, result)| {
        let mut slots = result.slots(isa).into_iter();
        Some((position, slots.position(|slot| slot == register)?))
    })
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
    if let Some(precision) = ctx.known(index).float {
        return if value.kind == ValueKind::Float(precision) && width >= precision.bits() {
            value
        } else {
            let bits = projected(value, width);
            expr::bits_to_float(bits, precision)
        };
    }
    // An address of a 32-bit target is a whole pointer in C.
    let address = value.is_pointer() && width >= vlk_arch::arch::pointer_bits(ctx.isa);
    if let Some(CType::Pointer(target)) = ctx.known(index).pointer.as_ref() {
        return if address {
            value.converted_to(target)
        } else {
            projected(value, width).converted_to(target)
        };
    }
    if address && ctx.known(index).address {
        return value.address_integer();
    }
    match ctx.known(index).declared {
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

fn assignment(output: &CallOutput, value: Printed, ctx: &Ctx<'_>) -> Assignment {
    Assignment::plain(
        ctx.register(output.dest.index, output.dest.width),
        assigned_value(output, value, ctx),
    )
}

/// The call, printed as `text`, where a result of it is read.
fn read(call: &Stmt, text: &str) -> String {
    match super::system::helper(call) {
        Some(helper) => format!("{helper}({text})"),
        None => text.to_owned(),
    }
}

/// The call, printed as `text`, as the value of its scalar result: the first member when
/// the callee returns several values in a structure.
fn value(call: &Stmt, text: &str, ctx: &Ctx<'_>) -> Printed {
    let text = read(call, text);
    if let Some(results) = super::members(call, ctx) {
        return member(&text, &results, (0, 0));
    }
    if let Some(precision) = super::returned_bits(call, ctx) {
        return crate::render::expr::float_bits(Printed::float(text, precision, 13), precision);
    }
    let callee = match &call.kind {
        StmtKind::Call(call)
            if let Call {
                target: Some(target),
                through: None,
                ..
            } = &**call =>
        {
            ctx.ir.callee(*target)
        }
        _ => None,
    };
    let narrow = callee.is_some_and(|callee| callee.word);
    let ty = return_type(call, ctx).or(narrow.then_some(&CType::I32));
    let word = u32::from(vlk_arch::arch::pointer_bits(ctx.isa));
    let undeclared = if super::joins_registers(call, ctx.isa) {
        8
    } else {
        vlk_arch::arch::pointer_bytes(ctx.isa)
    };
    let read = ty.map_or_else(
        || Some(CType::int(undeclared, false)),
        |ty| (ty.is_pointer() || ty.integer().is_some()).then(|| ty.clone()),
    );
    let text = match (call.call(), read) {
        (
            Some(Call {
                target: Some(target),
                through: None,
                ..
            }),
            Some(read),
        ) => {
            let callee = ctx.symbols.function_name(*target);
            super::open::result(&callee, read, text, &ctx.opened)
        }
        _ => text,
    };
    let Some((bits, signed)) = ty.and_then(CType::integer) else {
        return if let Some(ty) = ty.filter(|ty| ty.is_pointer() || ty.precision().is_some()) {
            declared(text, &ty.held(ctx.isa, ctx.ir.float_abi))
        } else if super::expression::returns_word(call, ctx) {
            integer(text, word, false, ALL)
        } else {
            Printed::opaque(text, 13)
        };
    };
    // A callee printed here leaves the whole register, of which its signed
    // type says the low half, unless its convention has it extend the word by the type.
    let zero_extended = ctx.virtual_tables.signature(call, ctx).is_some()
        || matches!(call.call(), Some(Call { target: Some(target), through: None, .. })
                if *target == ctx.ir.addr
                    || ctx.ir.callee(*target).is_some_and(|callee| {
                        callee.signature.is_some()
                            || callee.unread.as_ref()
                                .is_some_and(|unread| unread.params.is_empty())
                    })
        );
    let sign_extended = call.call().is_some_and(|call| {
        call.convention
            .result_extension(&CType::I32)
            .is_some_and(|extension| extension.width == 64)
    });
    let exact = if (narrow || zero_extended) && !sign_extended && signed && bits == 32 {
        32
    } else {
        ALL
    };
    integer(text, bits, signed, exact)
}

const ALSO_RETURNED: &str = " /* also returned by the call */";

/// The lines that take what a callee returning a structure returns into
/// the destinations of `used`, when each is a member of it.
fn members(
    call: &Stmt,
    text: &str,
    used: &[(usize, &CallOutput)],
    preserved: &[(usize, RegisterIndex)],
    ctx: &Ctx<'_>,
) -> Option<Body> {
    let results = super::members(call, ctx)?;
    // A register past what the callee returns is no member: it keeps a
    // line of its own.
    let mut positions = Vec::new();
    let mut past = Vec::new();
    for (index, output) in used {
        if preserved.iter().any(|(at, _)| at == index) {
            return None;
        }
        match place(&results, output.register, ctx.isa) {
            Some(position) => positions.push((*output, position)),
            None => past.push(*output),
        }
    }
    if positions.is_empty() {
        return None;
    }
    let text = read(call, text);
    let mut lines = Body::default();
    if let [(output, position)] = positions.as_slice() {
        lines.line(
            0,
            assignment(output, member(&text, &results, *position), ctx),
            None,
        );
    } else {
        let key = (results.len(), crate::render::results::type_name(&results));
        let name = ctx.call_outputs.results.get(&key)?;
        lines.line(0, format!("{name} = {text};"), None);
        for (output, position) in positions {
            lines.line(
                0,
                assignment(output, member(name, &results, position), ctx),
                None,
            );
        }
    }
    for output in past {
        let source = ctx.call_outputs.sources.get(&output.register)?;
        let value = Printed::word(source.clone());
        lines.line(
            0,
            Code::Assignment(assignment(output, value, ctx), ALSO_RETURNED.to_owned()),
            None,
        );
    }
    Some(lines)
}

/// The lines that take the `long double` the call, printed as `text`, returns into the
/// destinations of its words, where nothing but those is `used`.
fn extended(call: &Stmt, text: &str, used: &[(usize, &CallOutput)], ctx: &Ctx<'_>) -> Option<Body> {
    let [low, high] = super::extended_outputs(call, ctx)?;
    if !used
        .iter()
        .all(|(_, output)| *output == low || *output == high)
    {
        return None;
    }
    if ctx.extended_values.get(&low.dest.index) == Some(&high.dest.index) {
        return Some(Body::of(Assignment::plain(
            ctx.register(high.dest.index, 64),
            Printed::opaque(text.to_owned(), 13),
        )));
    }
    let word = |output: &CallOutput, value: &str| {
        assignment(
            output,
            expr::extended::word(value, output == high, ctx),
            ctx,
        )
    };
    if let [(_, output)] = used {
        return Some(Body::of(word(output, text)));
    }
    let held = &ctx.call_outputs.temporary;
    let mut lines = Body::default();
    lines.line(0, "{".to_owned(), None);
    lines.line(1, format!("long double {held} = {text};"), None);
    for (_, output) in used {
        lines.line(1, word(output, held), None);
    }
    lines.line(0, "}".to_owned(), None);
    Some(lines)
}

/// The one value read of the call, printed as `text`, and the output that takes it: its
/// scalar result, or a member of the structure it returns in registers.
fn one_value<'a>(call: &'a Stmt, text: &str, ctx: &Ctx<'_>) -> Option<(&'a CallOutput, Printed)> {
    if let Some((output, leaf)) = super::composites::member_output(call, ctx) {
        return Some((output, super::composites::member(text, &leaf, ctx)));
    }
    Some((scalar_output(call, ctx)?, value(call, text, ctx)))
}

/// The call as it is read in place of the variable it is assigned to.
pub(in crate::render) fn captured(call: &Stmt, ctx: &Ctx<'_>) -> Option<Printed> {
    captured_as(call, ctx).map(|(_, value)| value)
}

/// As [`captured`], with the call as it is printed in it.
fn captured_as(call: &Stmt, ctx: &Ctx<'_>) -> Option<(String, Printed)> {
    let dest = scalar_fusion(call, ctx)?;
    if ctx.known(dest.index).float.is_some() {
        return None;
    }
    let text = expression(call, ctx);
    let (output, value) = one_value(call, &text, ctx)?;
    let value = assigned_value(output, value, ctx);
    Some((text, value))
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
    if ctx.results.is_empty()
        || crate::render::results::slots(&ctx.results, ctx.isa) != args.len()
        || super::results(call, ctx) != Some(ctx.results.as_slice())
        || call.preserved_output_sources().next().is_some()
    {
        return None;
    }
    let slots = ctx.results.iter().flat_map(|result| {
        let slots = result.slots(ctx.isa).into_iter();
        slots.map(move |slot| (result, slot))
    });
    for ((result, slot), arg) in slots.zip(args) {
        let output = call
            .call_outputs()
            .iter()
            .find(|output| output.register == slot);
        let bits = result
            .ty
            .precision()
            .map_or(64, |precision| precision.bits());
        if !output.is_some_and(|output| *arg == Expr::reg(output.dest.index, bits)) {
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
    if !ctx.void_return
        && let Some(words) = super::extended_outputs(call, ctx)
        && let Expr::Apply {
            op: vlk_ir::ir::Operation::LongDouble,
            args,
        } = value
        && args
            .iter()
            .eq(&words.map(|output| Expr::reg(output.dest.index, 64)))
    {
        return Some(format!("return {};", expression(call, ctx)));
    }
    let dest = scalar_fusion(call, ctx)?;
    if ctx.void_return || ctx.float_return.is_some() {
        return None;
    }
    if let (Expr::Reg { index, width }, Some(returned), Some(stored)) =
        (value, ctx.returned, ctx.known(dest.index).declared)
        && *index == dest.index
        && *width <= dest.width
        && returned.integer
        && stored.integer
        && stored.bits >= returned.bits.min(u32::from(*width))
    {
        let (_, value) = one_value(call, &expression(call, ctx), ctx)?;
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
    let (name, captured) = captured_as(call, ctx)?;
    let text = super::read_in(captured, dest.index, ctx, || {
        crate::render::returned(value, ctx)
    });
    super::reads_once([text.as_str()], &name, &ctx.register(dest.index, 64))
        .then(|| format!("return {text};"))
}

pub(in crate::render) fn render(call: &Stmt, ctx: &Ctx<'_>) -> Body {
    let (switched, used): (Vec<_>, Vec<_>) = call
        .call_outputs()
        .iter()
        .enumerate()
        .filter(|(_, output)| {
            ctx.call_outputs.used(call, output) && !identity_output(call, output, ctx)
        })
        .partition(|(_, output)| {
            let goroutine = ctx.goroutine.as_ref();
            goroutine.is_some_and(|goroutine| goroutine.is(output.dest.index))
        });
    let mut lines = results(call, &used, ctx);
    if let Some(goroutine) = ctx.goroutine.as_ref().filter(|_| !switched.is_empty()) {
        lines.line(0, goroutine.read_again(ctx), None);
    }
    lines
}

/// The call with the lines that take what it returns into the destinations of `used`.
fn results(call: &Stmt, used: &[(usize, &CallOutput)], ctx: &Ctx<'_>) -> Body {
    let void = return_type(call, ctx) == Some(&vlk_types::types::CType::Void);
    let undefined =
        crate::render::render_value(&Expr::apply(vlk_ir::ir::Operation::Undefined, vec![]), ctx);
    let text = expression(call, ctx);
    let pointed = super::composites::pointed_vector(call, ctx);
    if let Some(signature) = super::composites::signature(call, ctx).or(pointed.as_ref()) {
        let outputs: Vec<_> = used.iter().map(|(_, output)| *output).collect();
        let assign = |output: &CallOutput, value: Printed| assignment(output, value, ctx);
        if let Some(lines) =
            super::composites::returned(call, signature, &text, &outputs, &assign, ctx)
        {
            return lines;
        }
    }
    if used.is_empty() {
        return Body::of(format!("{text};"));
    }
    if let Some(lines) = extended(call, &text, used, ctx) {
        return lines;
    }
    let scalar = scalar_output(call, ctx);
    let preserved: Vec<_> = call.preserved_output_sources().collect();
    if let Some(lines) = members(call, &text, used, &preserved, ctx) {
        return lines;
    }
    let scalar_value = value(call, &text, ctx);
    if let [(index, output)] = used
        && scalar == Some(*output)
        && !preserved.iter().any(|(preserved, _)| preserved == index)
    {
        return Body::of(assignment(output, scalar_value, ctx));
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
                .known(output.dest.index)
                .declared
                .is_some_and(|ty| ty.param)
            && destinations.insert(output.dest.index)
            && !reads.contains(&output.dest.index)
    }) {
        let primary = scalar.filter(|output| {
            used.iter()
                .any(|(index, used)| used == output && !preserved.iter().any(|(at, _)| at == index))
        });
        let mut lines = match primary {
            Some(output) => Body::of(assignment(output, scalar_value, ctx)),
            None => Body::of(format!("{text};")),
        };
        for (index, output) in used {
            if primary == Some(*output) {
                continue;
            }
            let kept = preserved.iter().find(|(at, _)| at == index);
            let source = match kept {
                Some((_, source)) if ctx.names.contains_key(source) => held(*source, ctx),
                None if void => Printed::word(undefined.clone()),
                _ => Printed::word(ctx.call_outputs.sources[&output.register].clone()),
            };
            let comment = if void || kept.is_some() {
                ""
            } else {
                ALSO_RETURNED
            };
            lines.line(
                0,
                Code::Assignment(assignment(output, source, ctx), comment.to_owned()),
                None,
            );
        }
        return lines;
    }
    let temporary = &ctx.call_outputs.temporary;
    let most = &ctx.call_outputs.most_held;
    most.set(most.get().max(used.len()));
    let mut lines = vec!["{".to_owned()];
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
                ALSO_RETURNED,
            )
        };
        lines.push(format!("    {temporary}[{at}] = {source};{comment}"));
    }
    for (at, (_, output)) in used.iter().enumerate() {
        lines.push(format!(
            "    {}",
            assignment(output, Printed::word(format!("{temporary}[{at}]")), ctx).statement()
        ));
    }
    lines.push("}".to_owned());
    Body::of_text(&lines.join("\n"))
}
