use rustc_hash::FxHashMap;

use super::super::expr::{float_operand, print_address, print_value_at, render_value_at};
use super::super::stmt::value_precision;
use super::super::{conformed, variadic};
use super::{Call, Ctx, Expr, Stmt, StmtKind, precision};
use vlk_prototypes::prototypes::{Conversion, Prototype};
use vlk_types::types::{CType, Convention, Precision};

/// One argument of a call: its value and what decides how C writes it.
pub(super) struct Argument<'a> {
    value: Option<&'a Expr>,
    /// The number that a register of the value holds the bits of.
    number: Option<Precision>,
    kind: Kind<'a>,
    /// Whether it is passed as an untyped pointer whatever its type.
    untyped: bool,
    /// What the value stands for, as a comment after it.
    note: Option<String>,
}

enum Kind<'a> {
    /// The function's own argument list, for a callee that takes one or, with the type it
    /// declares, for one that does not.
    List {
        taken: bool,
        ty: Option<&'a CType>,
    },
    /// Memory longer than the text it starts with.
    Memory,
    Declared(&'a CType, ParameterTypes),
    Library {
        ty: &'a CType,
        retyped: bool,
    },
    /// A value a constant format converts.
    Converted(Conversion, vlk_arch::arch::DataModel),
    /// For a callee nothing declares; `whole` where it reads more than an `int` of it.
    Undeclared {
        convention: Convention,
        whole: bool,
    },
    Value,
}

/// The parameters of a callee, from the source that says most about them.
pub(super) enum Parameters<'a> {
    Types(Vec<&'a CType>, ParameterTypes),
    Library {
        prototype: &'a Prototype,
        /// The prototype of the standard function of that name.
        standard: Option<&'a Prototype>,
    },
    Unknown,
    /// Of a callee that reads none of them, whose declaration leaves them open.
    Untyped,
}

/// The arguments of `call` in the order the machine code passes them. `declared` are the
/// parameter types known for the callee, also where their number does not fit the call.
pub(super) fn arguments<'a>(
    call: &'a Stmt,
    parameters: &Parameters<'a>,
    declared: Option<&[&'a CType]>,
    ctx: &'a Ctx<'_>,
) -> Vec<Argument<'a>> {
    let StmtKind::Call(Call {
        target,
        through,
        args: Some(values),
        convention,
        ..
    }) = &call.kind
    else {
        return Vec::new();
    };
    let direct = target.filter(|_| through.is_none());
    let numbers = numbers(call, values, ctx);
    let list = variadic::takes_list(call, ctx.symbols);
    let conversions = match parameters {
        Parameters::Library { prototype, .. } => conversions(values, prototype, *convention, ctx),
        _ => FxHashMap::default(),
    };
    values
        .iter()
        .enumerate()
        .map(|(position, value)| {
            let kind = if matches!(parameters, Parameters::Untyped) {
                Kind::Value
            } else if vlk_ir::ir::va_list::is_list(value) {
                Kind::List {
                    taken: list == Some(position),
                    ty: declared
                        .and_then(|types| types.get(position))
                        .copied()
                        .filter(|ty| ty.is_pointer()),
                }
            } else if direct
                .is_some_and(|target| ctx.ir.untyped_parameters.contains(&(target, position)))
                && longer_than_literal(value, values.get(position + 1), ctx)
            {
                Kind::Memory
            } else {
                match parameters {
                    Parameters::Types(types, known) => Kind::Declared(types[position], *known),
                    Parameters::Library {
                        prototype,
                        standard,
                    } => match (prototype.params.get(position), conversions.get(&position)) {
                        (_, Some((conversion, model))) => {
                            Kind::Converted(conversion.clone(), *model)
                        }
                        (Some(ty), None) => Kind::Library {
                            ty,
                            retyped: standard.and_then(|prototype| prototype.params.get(position))
                                != Some(ty),
                        },
                        (None, None) => Kind::Value,
                    },
                    Parameters::Untyped => unreachable!("handled above"),
                    Parameters::Unknown => Kind::Undeclared {
                        convention: *convention,
                        whole: direct.is_some_and(|target| {
                            ctx.ir.wide_parameters.contains(&(target, position))
                        }),
                    },
                }
            };
            Argument {
                value: Some(value),
                number: numbers[position],
                kind,
                untyped: false,
                note: None,
            }
        })
        .collect()
}

/// For each value of a call, the precision of the number whose bits it passes.
fn numbers(call: &Stmt, values: &[Expr], ctx: &Ctx<'_>) -> Vec<Option<Precision>> {
    let mut numbers = vec![None; values.len()];
    let Stmt {
        at,
        kind: StmtKind::Call(Call {
            target, through, ..
        }),
    } = call
    else {
        return numbers;
    };
    // The last arguments of a Go function that takes some in
    // floating-point registers are numbers, not their bits.
    if through.is_none()
        && let Some(floats) = target.and_then(|target| ctx.ir.callee_floats.get(&target))
        && let Some(first) = values.len().checked_sub(*floats)
    {
        for (number, value) in numbers.iter_mut().zip(values).skip(first) {
            *number = value_precision(value, ctx);
        }
    }
    // A float passed as raw bits, in an integer or a float register, goes as them.
    if let Some((floats, _)) = super::expression::callee_address(call, ctx)
        .and_then(|callee| ctx.ir.callee_float_bits.get(&callee))
    {
        for (number, precision) in numbers.iter_mut().zip(floats) {
            *number = precision.or(*number);
        }
    }
    // So do the parameters handed on in float registers, and the doubles a
    // variadic function takes.
    let calls = [&ctx.ir.undecided_calls, &ctx.ir.double_arguments];
    for position in calls
        .iter()
        .filter_map(|calls| calls.get(at.as_ref()?))
        .flatten()
    {
        if let Some(number) = numbers.get_mut(*position) {
            *number = Some(Precision::Double);
        }
    }
    numbers
}

impl Argument<'_> {
    /// Zero, for a parameter the call sets nothing for and the callee does not read.
    pub(super) fn missing() -> Self {
        Self {
            value: None,
            number: None,
            kind: Kind::Value,
            untyped: false,
            note: None,
        }
    }

    pub(super) fn untyped(&mut self) {
        self.untyped = true;
    }

    pub(super) fn noted(&mut self, note: String) {
        self.note = Some(note);
    }

    /// Whether the call leaves the argument's place unset.
    pub(super) fn is_unset(&self) -> bool {
        matches!(
            self.value,
            Some(Expr::Apply {
                op: vlk_ir::ir::Operation::Undefined,
                ..
            })
        )
    }

    pub(super) fn text(&self, ctx: &Ctx<'_>) -> String {
        let text = self
            .value
            .map_or_else(|| "0".to_owned(), |value| self.value_text(value, ctx));
        let text = if self.untyped && !text.starts_with("(void *)") {
            format!("(void *)({text})")
        } else {
            text
        };
        match &self.note {
            Some(note) => format!("{text} /* {note} */"),
            None => text,
        }
    }

    fn value_text(&self, value: &Expr, ctx: &Ctx<'_>) -> String {
        let plain = || match self.number {
            Some(precision) => float_operand(value, precision, ctx, 0, false),
            None => super::super::argument(value, ctx),
        };
        match &self.kind {
            Kind::List { taken: true, .. } => variadic::list_name(ctx),
            Kind::List { ty: Some(ty), .. } => format!("({ty}){}", variadic::list_name(ctx)),
            Kind::List { .. } => variadic::address(ctx),
            Kind::Memory => {
                let ty = CType::pointer_to(CType::Named("const void".to_owned()));
                conformed(value, print_address(value, ctx), Some(&ty), ctx).text
            }
            Kind::Declared(ty, known) => {
                declared_argument(value, ty, *known, ctx).unwrap_or_else(plain)
            }
            Kind::Library { ty, retyped } => prototype_argument(value, ty, *retyped, ctx),
            Kind::Converted(conversion, model) => {
                converted(value, conversion, *model, ctx).unwrap_or_else(plain)
            }
            // On the stack of i386 a double takes the two words its bits do.
            Kind::Undeclared { .. }
                if ctx.isa == vlk_base::target::Isa::I386
                    && value_precision(value, ctx) == Some(Precision::Double) =>
            {
                float_operand(value, Precision::Double, ctx, 0, false)
            }
            Kind::Undeclared { convention, whole } => {
                let text = plain();
                extended_argument(value, &text, *convention, ctx)
                    .or_else(|| {
                        whole
                            .then(|| zero_extended_argument(value, &text, *convention, ctx))
                            .flatten()
                    })
                    .unwrap_or(text)
            }
            Kind::Value => plain(),
        }
    }
}

/// What is known of the callee's parameter types.
#[derive(Clone, Copy)]
pub(super) struct ParameterTypes {
    /// They were recovered rather than declared.
    pub(super) recovered: bool,
    /// The callee reads none of its parameters, whose types only take what
    /// its callers pass.
    pub(super) unread: bool,
}

/// Whether `value` names memory that reads as a string, with a length after it that reaches
/// past the string's end: a literal would not hold all of it.
fn longer_than_literal(value: &Expr, next: Option<&Expr>, ctx: &Ctx<'_>) -> bool {
    let (Expr::Const(address), Some(Expr::Const(length))) = (value, next) else {
        return false;
    };
    ctx.strings
        .get(address)
        .is_some_and(|text| *length > text.len() as u64 + 1)
}

/// The low byte of `value` for a `_Bool` parameter, where the value may have other bits set:
/// several conventions leave those undefined, while C makes one of any nonzero value.
fn truth_value(value: &Expr, ty: &CType, ctx: &Ctx<'_>) -> Option<String> {
    let truth = ty.is_bool() && !ty.is_pointer();
    if !truth || crate::render::int::value_width(value, ctx) <= 8 {
        return None;
    }
    let printed = print_value_at(value, ctx, 64, false);
    if !printed.is_pointer() && printed.ty.bits <= 8 && !printed.ty.signed {
        return None;
    }
    let low = match value {
        Expr::Bin {
            op: vlk_ir::ir::BinOp::And,
            lhs,
            rhs,
        } if matches!(rhs.as_ref(), Expr::Const(mask) if mask & 0xff == 0xff) => lhs,
        _ => value,
    };
    let low = Expr::bin(vlk_ir::ir::BinOp::And, low.clone(), Expr::constant(0xff));
    Some(print_value_at(&low, ctx, 64, false).text)
}

/// How `value` prints as the argument of a parameter of type `ty`; `None`
/// keeps the text it has without the parameter's type.
pub(super) fn declared_argument(
    value: &Expr,
    ty: &CType,
    known: ParameterTypes,
    ctx: &Ctx<'_>,
) -> Option<String> {
    if !known.unread
        && let Some(text) = truth_value(value, ty, ctx)
    {
        return Some(text);
    }
    if known.recovered
        && let Some(precision) = precision(Some(ty))
    {
        return Some(float_operand(value, precision, ctx, 0, false));
    }
    if known.recovered
        && ty.integer().is_some()
        && !matches!(value, Expr::Reg { index, .. } if ctx.go_word_types.contains_key(index))
        && (ty.is_bool() || !print_value_at(value, ctx, 64, false).is_pointer())
    {
        // A parameter of two words reads the bits above the first.
        return ty
            .integer()
            .filter(|(bits, _)| *bits > u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8)
            .map(|_| render_value_at(value, ctx, 64, false));
    }
    if let Some((bits, signed)) = ty.integer()
        && !ty.is_pointer()
    {
        let declared = crate::render::expr::Declared {
            bits,
            signed,
            param: false,
            integer: true,
            truth: false,
        };
        return Some(crate::render::expr::print_declared_value(value, ctx, Some(declared)).text);
    }
    // A recovered parameter pointing to a structure is declared untyped, as
    // the function's own output names the structure apart; a pointer typed
    // otherwise is converted to it explicitly, as the definition beside it
    // takes its own structure.
    let void = CType::pointer_to(CType::Void);
    if known.recovered && ty.pointee_struct().is_some() {
        let printed = print_value_at(value, ctx, 64, false);
        if printed.is_pointer()
            && let Some(target) = crate::render::naming::pointer_target(value, ctx)
            && target != CType::Void
        {
            if CType::pointer_to(target) == *ty {
                return Some(printed.text);
            }
            return Some(format!("(void *){}", printed.within(12, false).text));
        }
        return Some(conformed(value, printed, Some(&void), ctx).text);
    }
    let recovered_structure = ty.pointee_struct().is_some_and(|name| {
        ctx.ir
            .structures
            .iter()
            .any(|structure| structure.name == name)
    });
    let printed = print_value_at(value, ctx, 64, false);
    let pointer = if recovered_structure && !printed.is_pointer() {
        &void
    } else {
        ty
    };
    Some(conformed(value, printed, Some(pointer), ctx).text)
}

/// How `value` prints as the argument of a library function's parameter
/// of type `ty`; `retyped` says the type is not the one the function's
/// standard prototype gives the parameter.
fn prototype_argument(value: &Expr, ty: &CType, retyped: bool, ctx: &Ctx<'_>) -> String {
    if let Some(precision) = precision(Some(ty)) {
        return float_operand(value, precision, ctx, 0, false);
    }
    if let Some(text) = truth_value(value, ty, ctx) {
        return text;
    }
    // A newly typed pointer need not refer to a null-terminated byte string, and
    // memory a library function takes untyped may extend beyond the terminator.
    let untyped = matches!(ty, CType::Pointer(target) if target.unqualified() == CType::Void);
    let preserve_address = (untyped || ty.is_pointer() && retyped)
        && matches!(value, Expr::Const(address) if ctx.strings.contains_key(address));
    let printed = if preserve_address {
        print_address(value, ctx)
    } else {
        let bits = ty.integer().map_or(64, |(width, _)| width.max(32));
        print_value_at(value, ctx, bits, false)
    };
    conformed(value, printed, Some(ty), ctx).text
}

/// `value`, printed as `text`, cast to the width of its register where the
/// machine code extends its sign and C would pass an `int`: nothing declares
/// the parameter, so C does not convert to it, and the ABI leaves the bits
/// above an `int` undefined unless the convention extends one itself.
fn extended_argument(
    value: &Expr,
    text: &str,
    convention: Convention,
    ctx: &Ctx<'_>,
) -> Option<String> {
    if vlk_arch::arch::pointer_bytes(ctx.isa) != 8
        || convention
            .argument_extension(&CType::I32)
            .is_some_and(|extension| extension.width == 64)
    {
        return None;
    }
    // A parameter handed on whole brings what its caller left above it.
    if matches!(value, Expr::Reg { .. }) && ctx.ir.params.iter().any(|param| param.name == text) {
        return None;
    }
    let printed = print_value_at(value, ctx, 64, false);
    let extends = printed.kind == crate::render::int::ValueKind::Integer
        && printed.ty == crate::render::int::Int::INT
        && printed.exact == 64
        && printed.unsigned_bits() == crate::render::int::ALL;
    (extends && printed.text == text).then(|| printed.cast(64, true, 64).text)
}

/// As [`extended_argument`], where C would pass an `unsigned int` to a
/// parameter the callee reads whole.
fn zero_extended_argument(
    value: &Expr,
    text: &str,
    convention: Convention,
    ctx: &Ctx<'_>,
) -> Option<String> {
    if matches!(value, Expr::Const(_))
        || convention
            .argument_extension(&CType::U32)
            .is_some_and(|extension| extension.width == 64 && !extension.signed)
    {
        return None;
    }
    let printed = print_value_at(value, ctx, 64, false);
    let narrow = printed.kind == crate::render::int::ValueKind::Integer
        && printed.ty == crate::render::int::Int::promoted(32, false)
        && printed.exact >= 64;
    (narrow && printed.text == text).then(|| printed.cast(64, false, 64).text)
}

/// The conversion a call's constant format makes of each value it converts, by the
/// value's position.
fn conversions(
    values: &[Expr],
    prototype: &Prototype,
    convention: Convention,
    ctx: &Ctx<'_>,
) -> FxHashMap<usize, (Conversion, vlk_arch::arch::DataModel)> {
    use vlk_prototypes::prototypes::Dialect;
    let Some(Expr::Const(address)) = prototype.format.and_then(|format| values.get(format)) else {
        return FxHashMap::default();
    };
    let Some(format) = ctx.strings.get(address) else {
        return FxHashMap::default();
    };
    let target = ctx
        .symbols
        .target_format
        .unwrap_or(vlk_base::target::Format::Elf);
    let dialect = if target == vlk_base::target::Format::Pe {
        Dialect::Microsoft
    } else {
        Dialect::Posix
    };
    let model = vlk_arch::arch::DataModel::of(ctx.isa, target);
    let fixed = prototype.fixed();
    vlk_prototypes::prototypes::placed_conversions(
        format,
        prototype.scans,
        dialect,
        convention,
        model,
    )
    .filter(|unnamed| fixed + unnamed.len() == values.len())
    .into_iter()
    .flatten()
    .enumerate()
    .map(|(position, conversion)| (fixed + position, (conversion, model)))
    .collect()
}

/// `value` as the type its conversion takes, as C converts no argument to it: a floating
/// one as a double, or a `long double`, which is one on targets where it is no wider.
/// `None` where C passes it as it is.
fn converted(
    value: &Expr,
    conversion: &Conversion,
    model: vlk_arch::arch::DataModel,
    ctx: &Ctx<'_>,
) -> Option<String> {
    if !conversion.floating() {
        return format_argument(value, conversion, model, ctx);
    }
    if conversion.width.bytes(model) > 8 {
        return None;
    }
    let double = float_operand(value, Precision::Double, ctx, 0, false);
    Some(
        if conversion.width == vlk_prototypes::prototypes::Width::LongDouble {
            format!("(long double)({double})")
        } else {
            double
        },
    )
}

/// `value` as the integer or the pointer `conversion` takes; `None` keeps the
/// text it has as a pointer or as a value whose type the printer does not
/// follow.
fn format_argument(
    value: &Expr,
    conversion: &Conversion,
    model: vlk_arch::arch::DataModel,
    ctx: &Ctx<'_>,
) -> Option<String> {
    use crate::render::int::ValueKind;
    if conversion.ty.is_pointer() {
        let printed = print_value_at(value, ctx, 64, false);
        return (printed.kind == ValueKind::Integer)
            .then(|| prototype_argument(value, &conversion.ty, false, ctx));
    }
    let bits = u32::from(conversion.width.bytes(model)) * 8;
    let printed = print_value_at(value, ctx, bits, true);
    if printed.kind != ValueKind::Integer {
        return None;
    }
    if printed.ty.bits == bits {
        return Some(printed.text);
    }
    let ty = conversion.ty.to_string();
    let ty = match ty.as_str() {
        "long" | "unsigned long" | "long long" | "unsigned long long" => ty,
        _ => vlk_types::types::type_of(
            conversion.width.bytes(model),
            conversion.ty.integer().is_none_or(|(_, signed)| signed),
        )
        .to_string(),
    };
    Some(format!(
        "({ty}){}",
        printed.uncast(bits).within(12, false).text
    ))
}
