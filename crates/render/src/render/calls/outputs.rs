use rustc_hash::FxHashSet;

use super::{expression, identity_output, only_word, return_type, scalar_fusion, scalar_output};
use crate::render::expr::Ctx;
use crate::render::int::{Printed, ValueKind};
use vlk_ir::ir::{CallOutput, Expr, Stmt, VARIABLE_BASE};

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

enum ValueType {
    Integer {
        bits: u32,
        signed: bool,
        zero_extended: bool,
    },
    Pointer(String),
    Float(vlk_types::types::Precision),
}

impl ValueType {
    fn returned(call: &Stmt, ctx: &Ctx<'_>) -> Self {
        if super::results(call, ctx).is_some() {
            return Self::Integer {
                bits: 64,
                signed: true,
                zero_extended: false,
            };
        }
        let ty = return_type(call, ctx);
        if let Some(precision) = precision(ty) {
            Self::Float(precision)
        } else if let Some(ty) = ty.filter(|ty| ty.is_pointer()) {
            Self::Pointer(ty.to_string().trim_end().to_owned())
        } else {
            let word = if super::expression::returns_word(call, ctx) {
                u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8
            } else {
                64
            };
            let (bits, signed) = ty
                .and_then(vlk_types::types::CType::integer)
                .unwrap_or((word, false));
            Self::Integer {
                bits,
                signed,
                zero_extended: ctx.virtual_tables.signature(call, ctx).is_some()
                    || matches!(
                        call,
                        Stmt::Call { target: Some(target), through: None, .. }
                            if ctx.callee_signatures.contains_key(target)
                                || ctx.symbols.unused_parameters.get(target)
                                    .is_some_and(|prototype| prototype.params.is_empty())
                                || *target == ctx.ir.addr
                    ),
            }
        }
    }

    fn register(index: u16, ctx: &Ctx<'_>) -> Self {
        if let Some(precision) = ctx.floats.get(&index) {
            Self::Float(*precision)
        } else if let Some(ty) = ctx.pointer_types.get(&index) {
            Self::Pointer(ty.clone())
        } else {
            let declared = ctx.declared.get(&index);
            Self::Integer {
                bits: declared.map_or(64, |ty| ty.bits),
                signed: declared.is_some_and(|ty| ty.signed),
                zero_extended: false,
            }
        }
    }
}

fn bits(text: String, ty: &ValueType) -> String {
    match ty {
        ValueType::Float(precision) => crate::render::expr::float_bits(text, *precision).text,
        ValueType::Pointer(_) => format!("(uint64_t){text}"),
        ValueType::Integer { .. } => text,
    }
}

fn projected(value: String, width: u8, ty: &ValueType) -> String {
    let value = bits(value, ty);
    if let ValueType::Integer {
        bits: 32,
        signed: true,
        zero_extended: true,
    } = ty
        && width == 64
    {
        return format!("(uint32_t)({value})");
    }
    if matches!(ty, ValueType::Integer { bits, signed: false, .. } if *bits == u32::from(width)) {
        return value;
    }
    match width {
        64 => value,
        width @ (8 | 16 | 32) => format!("({})({value})", crate::render::type_of(width / 8, false)),
        width => format!(
            "((uint64_t)({value}) & 0x{:x})",
            vlk_ir::ir::semantics::mask(u32::from(width))
        ),
    }
}

fn assigned_value(output: &CallOutput, value: String, ty: &ValueType, ctx: &Ctx<'_>) -> String {
    if let ValueType::Integer { bits, signed, .. } = ty
        && u32::from(output.dest.width) >= *bits
        && ctx.declared.get(&output.dest.index).is_some_and(|stored| {
            stored.integer && stored.bits == *bits && stored.signed == *signed
        })
    {
        return value;
    }
    if let ValueType::Float(precision) = ty
        && output.dest.width >= precision.bits()
        && ctx.floats.get(&output.dest.index) == Some(precision)
    {
        return value;
    }
    if output.dest.width == 64
        && let ValueType::Pointer(source) = ty
        && let Some(target) = ctx.pointer_types.get(&output.dest.index)
    {
        return if source == target || implicit_void_pointer_conversion(source, target) {
            value
        } else {
            format!("({target})({value})")
        };
    }
    if output.dest.width == 64
        && matches!(ty, ValueType::Integer { .. })
        && let Some(target) = ctx.pointer_types.get(&output.dest.index)
    {
        let value = projected(value, output.dest.width, ty);
        return format!("({target})({value})");
    }
    let value = projected(value, output.dest.width, ty);
    if let Some(precision) = ctx.floats.get(&output.dest.index) {
        crate::render::expr::bits_to_float(
            crate::render::int::Printed::opaque(value, 13),
            *precision,
        )
    } else if let Some(target) = ctx.pointer_types.get(&output.dest.index) {
        if matches!(output.dest.width, 8 | 16 | 32)
            || matches!(ty, ValueType::Integer { bits, .. } if *bits < 64)
            || matches!(ty, ValueType::Float(vlk_types::types::Precision::Single))
        {
            format!("({target})(uintptr_t)({value})")
        } else {
            format!("({target})({value})")
        }
    } else {
        value
    }
}

fn render_assignment(output: &CallOutput, value: String, ty: &ValueType, ctx: &Ctx<'_>) -> String {
    let value = assigned_value(output, value, ty, ctx);
    format!(
        "{} = {value};",
        ctx.register(output.dest.index, output.dest.width)
    )
}

fn implicit_void_pointer_conversion(source: &str, target: &str) -> bool {
    let Some(source) = source.trim().strip_suffix('*').map(str::trim) else {
        return false;
    };
    let Some(target) = target.trim().strip_suffix('*').map(str::trim) else {
        return false;
    };
    if source.contains('*') || target.contains('*') {
        return false;
    }
    let source_base: Vec<_> = source
        .split_whitespace()
        .filter(|word| !matches!(*word, "const" | "volatile"))
        .collect();
    let target_base: Vec<_> = target
        .split_whitespace()
        .filter(|word| !matches!(*word, "const" | "volatile"))
        .collect();
    if source_base != ["void"] && target_base != ["void"] {
        return false;
    }
    let source_qualifiers: Vec<_> = source
        .split_whitespace()
        .filter(|word| matches!(*word, "const" | "volatile"))
        .collect();
    let target_qualifiers: Vec<_> = target
        .split_whitespace()
        .filter(|word| matches!(*word, "const" | "volatile"))
        .collect();
    source_qualifiers
        .iter()
        .all(|qualifier| target_qualifiers.contains(qualifier))
}

/// The call as the value of its scalar result: the first member when the
/// callee returns several values in a structure.
fn value(call: &Stmt, ctx: &Ctx<'_>) -> String {
    let text = expression(call, ctx);
    if super::results(call, ctx).is_some() {
        format!("{text}.r0")
    } else {
        text
    }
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
    let word = ValueType::Integer {
        bits: 64,
        signed: true,
        zero_extended: false,
    };
    let text = expression(call, ctx);
    let mut lines = Vec::new();
    if let [(output, position)] = positions.as_slice() {
        lines.push(render_assignment(
            output,
            format!("{text}.r{position}"),
            &word,
            ctx,
        ));
    } else {
        let Some(name) = ctx.call_outputs.results.get(&count) else {
            return None;
        };
        lines.push(format!("{name} = {text};"));
        for (output, position) in positions {
            lines.push(render_assignment(
                output,
                format!("{name}.r{position}"),
                &word,
                ctx,
            ));
        }
    }
    for output in past {
        let Some(source) = ctx.call_outputs.sources.get(&output.register) else {
            return None;
        };
        let ty = ValueType::Integer {
            bits: 64,
            signed: false,
            zero_extended: false,
        };
        lines.push(format!(
            "{} /* also returned by the call */",
            render_assignment(output, source.clone(), &ty, ctx)
        ));
    }
    Some(lines.join("\n"))
}

/// A call written where the variable it is assigned to is read.
pub(in crate::render) struct Captured {
    value: String,
    /// The integer type of the variable as bits and sign, when the call's
    /// value is cast to it because it is not known to have it.
    cast: Option<(u32, bool)>,
    /// The integer type the callee returns, as bits and sign, when known.
    returns: Option<(u32, bool)>,
}

impl Captured {
    pub(in crate::render) fn new(value: String) -> Self {
        Self {
            value,
            cast: None,
            returns: None,
        }
    }

    pub(in crate::render) fn value(&self) -> &str {
        &self.value
    }

    pub(in crate::render) fn casts(&self) -> bool {
        self.cast.is_some()
    }

    pub(in crate::render) fn text(&self) -> String {
        match self.cast {
            Some((bits, signed)) => format!(
                "({})({})",
                crate::render::type_of((bits / 8) as u8, signed),
                self.value
            ),
            None => self.value.clone(),
        }
    }

    /// The call read in place of `variable`, the variable printed as `name`.
    /// An integer destination converts the call's value as the cast to the
    /// variable's type would, so it may leave the cast out.
    pub(in crate::render) fn read_as(&self, variable: Printed, name: &str) -> Printed {
        let text = self.text();
        let text = if text.starts_with('(') {
            format!("({text})")
        } else {
            text
        };
        if variable.kind == ValueKind::Integer
            && variable.text == name
            && let Some((bits, _)) = self.cast
        {
            let operand = match self.returns {
                Some((bits, signed)) => Printed::new(
                    self.value.clone(),
                    crate::render::int::Int::promoted(bits, signed),
                    bits,
                    13,
                )
                .ranging(if signed {
                    crate::render::int::Range::Signed(bits)
                } else {
                    crate::render::int::Range::Unsigned(bits)
                }),
                None => Printed::opaque(self.value.clone(), 13),
            };
            return variable.spelled_cast(text, operand, bits);
        }
        let Some(at) = only_word(&variable.text, name) else {
            return variable;
        };
        Printed {
            text: format!(
                "{}{text}{}",
                &variable.text[..at],
                &variable.text[at + name.len()..]
            ),
            ..variable
        }
    }
}

pub(in crate::render) fn captured(call: &Stmt, ctx: &Ctx<'_>) -> Option<Captured> {
    let Some(dest) = scalar_fusion(call, ctx) else {
        return None;
    };
    if ctx.floats.contains_key(&dest.index) {
        return None;
    }
    let Some(output) = scalar_output(call, ctx) else {
        return None;
    };
    let value = value(call, ctx);
    let ty = ValueType::returned(call, ctx);
    if let Some(declared) = ctx.declared.get(&dest.index)
        && declared.integer
        && (declared.bits < 64 || dest.width < 64)
    {
        let value = if declared.bits <= u32::from(dest.width) {
            bits(value, &ty)
        } else {
            projected(value, dest.width, &ty)
        };
        let cast = !(u32::from(dest.width) >= declared.bits
            && matches!(ty, ValueType::Integer { bits, signed, .. } if bits == declared.bits && signed == declared.signed));
        let returns = match ty {
            ValueType::Integer { bits, signed, .. } if bits < 64 => Some((bits, signed)),
            _ => None,
        };
        return Some(Captured {
            value,
            cast: cast.then_some((declared.bits, declared.signed)),
            returns,
        });
    }
    let value = assigned_value(output, value, &ty, ctx);
    // What reads the call in place of the variable computes at the variable's type.
    let known = if super::results(call, ctx).is_some() {
        Some((64, true))
    } else {
        return_type(call, ctx).and_then(vlk_types::types::CType::integer)
    };
    let cast = ctx.declared.get(&dest.index).and_then(|declared| {
        (declared.integer && declared.bits == 64 && known != Some((declared.bits, declared.signed)))
            .then_some((64, declared.signed))
    });
    Some(Captured {
        value,
        cast,
        returns: None,
    })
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

pub(in crate::render) fn returned(call: &Stmt, value: &Expr, ctx: &Ctx<'_>) -> Option<String> {
    // `va_end` comes between the call and the return.
    if ctx.variadic.is_some() {
        return None;
    }
    if let Some(text) = passed_on(call, value, ctx) {
        return Some(text);
    }
    let Some(dest) = scalar_fusion(call, ctx) else {
        return None;
    };
    if let Expr::Reg { index, width } = value
        && *index == dest.index
        && let Some(returned) = ctx.returned
        && returned.integer
        && returned.bits == 32
        && u32::from(*width) >= returned.bits
        && *width <= dest.width
        && ctx
            .declared
            .get(index)
            .is_some_and(|stored| stored.integer && stored.bits >= returned.bits)
    {
        let value = bits(self::value(call, ctx), &ValueType::returned(call, ctx));
        return Some(format!("return {value};"));
    }
    if *value != Expr::reg(dest.index, dest.width) || ctx.void_return || ctx.float_return.is_some()
    {
        return None;
    }
    if dest.width == 64
        && let Some(pointer) = &ctx.return_pointer_type
        && ctx.pointer_types.get(&dest.index) == Some(pointer)
    {
        let Some(value) = captured(call, ctx) else {
            return None;
        };
        return Some(format!("return {};", value.text()));
    }
    if let (Some(returned), Some(stored)) = (ctx.returned, ctx.declared.get(&dest.index))
        && returned.integer
        && stored.integer
        && matches!(returned.bits, 8 | 16 | 32 | 64)
        && u32::from(dest.width) >= returned.bits
        && stored.bits >= returned.bits
    {
        let value = self::value(call, ctx);
        let ty = ValueType::returned(call, ctx);
        let value = if returned.bits == 64 {
            projected(value, 64, &ty)
        } else {
            bits(value, &ty)
        };
        return Some(format!("return {value};"));
    }
    if let (Some(returned), Some(stored)) = (ctx.returned, ctx.declared.get(&dest.index))
        && returned.integer
        && stored.integer
        && matches!(returned.bits, 32 | 64)
        && dest.width < 64
        && stored.bits >= u32::from(dest.width)
    {
        return Some(format!(
            "return {};",
            projected(
                self::value(call, ctx),
                dest.width,
                &ValueType::returned(call, ctx)
            )
        ));
    }
    let Some(captured) = captured(call, ctx) else {
        return None;
    };
    let text = super::read_in(captured, dest.index, ctx, || {
        crate::render::returned(value, ctx)
    });
    text.map(|text| format!("return {text};"))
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
        let assign = |output: &CallOutput, value: String| {
            render_assignment(
                output,
                value,
                &ValueType::Integer {
                    bits: 64,
                    signed: false,
                    zero_extended: false,
                },
                ctx,
            )
        };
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
    let scalar_type = ValueType::returned(call, ctx);
    let scalar_text = self::value(call, ctx);
    if let [(index, output)] = used.as_slice()
        && scalar == Some(*output)
        && !preserved.iter().any(|(preserved, _)| preserved == index)
    {
        return render_assignment(output, scalar_text, &scalar_type, ctx);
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
            Some(output) => vec![render_assignment(output, scalar_text, &scalar_type, ctx)],
            None => vec![format!("{text};")],
        };
        for (index, output) in &used {
            if primary == Some(*output) {
                continue;
            }
            let (source, ty) = match preserved.iter().find(|(at, _)| at == index) {
                Some((_, source)) if ctx.names.contains_key(source) => {
                    (ctx.register(*source, 64), ValueType::register(*source, ctx))
                }
                _ if void && !preserved.iter().any(|(at, _)| at == index) => (
                    undefined.clone(),
                    ValueType::Integer {
                        bits: 64,
                        signed: false,
                        zero_extended: false,
                    },
                ),
                _ => (
                    ctx.call_outputs.sources[&output.register].clone(),
                    ValueType::Integer {
                        bits: 64,
                        signed: false,
                        zero_extended: false,
                    },
                ),
            };
            lines.push(format!(
                "{}{}",
                render_assignment(output, source, &ty, ctx),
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
                Some(_) => bits(
                    ctx.register(*source, 64),
                    &ValueType::register(*source, ctx),
                ),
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
            bits(scalar_text, &scalar_type)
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
            render_assignment(
                output,
                format!("{temporary}[{at}]"),
                &ValueType::Integer {
                    bits: 64,
                    signed: false,
                    zero_extended: false
                },
                ctx
            )
        ));
    }
    lines.push("}".to_owned());
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use super::implicit_void_pointer_conversion;

    #[test]
    fn implicit_void_pointer_conversion_keeps_qualifiers_and_levels() {
        for (source, target, expected) in [
            ("uint8_t *", "void *", true),
            ("const void *", "const uint8_t *", true),
            ("void *", "const uint8_t *", true),
            ("const void *", "uint8_t *", false),
            ("uint8_t *", "const void *", true),
            ("uint8_t **", "void **", false),
            ("void *", "const uint8_t **", false),
            ("volatile void *", "const uint8_t *", false),
        ] {
            assert_eq!(
                implicit_void_pointer_conversion(source, target),
                expected,
                "{source} to {target}"
            );
        }
    }
}
