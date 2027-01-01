use rustc_hash::FxHashMap;

use super::super::expr::{
    float, float_argument, print_address, print_declared_value, print_value_at,
};
use super::super::int::{ALL, Form, Int, Printed, ValueKind};
use super::super::naming::whole;
use super::super::stmt::value_precision;
use super::super::{argument, conformed, variadic};
use super::{Call, Ctx, Expr, Stmt};
use vlk_prototypes::prototypes::{Conversion, Prototype, optional};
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
    /// Of a list of pointers that goes on after the named parameters.
    Further(&'a CType),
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
        /// It is what the code of a variadic function of the program shows.
        recovered: bool,
    },
    Unknown,
    /// Of a callee that reads none of them, whose declaration leaves them open.
    Untyped,
}

/// The arguments of `call` in the order the callee's declaration in C has them. `declared` are the
/// parameter types known for the callee, also where their number does not fit the call.
pub(super) fn arguments<'a>(
    call: &'a Stmt,
    parameters: &Parameters<'a>,
    declared: Option<&[&'a CType]>,
    ctx: &'a Ctx<'_>,
) -> Vec<Argument<'a>> {
    let Some(Call {
        target,
        through,
        args: Some(values),
        convention,
        ..
    }) = call.call()
    else {
        return Vec::new();
    };
    let direct = target.filter(|_| through.is_none());
    let callee = direct.and_then(|target| ctx.ir.callee(target));
    let numbers = numbers(call, values, ctx);
    let list = variadic::takes_list(call, ctx.isa, ctx.symbols);
    let conversions = match parameters {
        Parameters::Library { prototype, .. } => conversions(values, prototype, *convention, ctx),
        _ => FxHashMap::default(),
    };
    let null = null_of_list(call, values, ctx);
    let mut placed: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(position, value)| {
            let place = callee.map_or(position, |callee| {
                callee.declared_position(position, values.len())
            });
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
            } else if callee.is_some_and(|callee| callee.untyped.contains(&position))
                && longer_than_literal(value, values.get(position + 1), ctx)
            {
                Kind::Memory
            } else {
                match parameters {
                    Parameters::Types(types, known) => Kind::Declared(types[position], *known),
                    Parameters::Library {
                        prototype,
                        standard,
                        recovered,
                    } => match (prototype.params.get(place), conversions.get(&position)) {
                        (_, Some((conversion, model))) => {
                            Kind::Converted(conversion.clone(), *model)
                        }
                        (Some(ty), None) if *recovered => Kind::Declared(
                            ty,
                            ParameterTypes {
                                recovered: true,
                                unread: false,
                            },
                        ),
                        (Some(ty), None) => Kind::Library {
                            ty,
                            retyped: standard.and_then(|prototype| prototype.params.get(position))
                                != Some(ty),
                        },
                        (None, None) => match prototype.params.last() {
                            Some(ty) if null.is_some_and(|null| position <= null) => {
                                Kind::Further(ty)
                            }
                            _ => Kind::Value,
                        },
                    },
                    Parameters::Untyped => unreachable!("handled above"),
                    Parameters::Unknown => Kind::Undeclared {
                        convention: *convention,
                        whole: callee.is_some_and(|callee| callee.wide.contains(&position)),
                    },
                }
            };
            let argument = Argument {
                value: Some(value),
                number: numbers[position],
                kind,
                untyped: false,
                note: None,
            };
            (place, argument)
        })
        .collect();
    placed.sort_by_key(|(place, _)| *place);
    placed.into_iter().map(|(_, argument)| argument).collect()
}

/// Which of `values` ends the list that `call` passes, where the callee takes one up to a null.
fn null_of_list(call: &Stmt, values: &[Expr], ctx: &Ctx<'_>) -> Option<usize> {
    let sent = call.call()?;
    let takes_list = match sent.message {
        Some(message) => {
            let selector = ctx.symbols.objc_selectors.get(&message.selector?)?;
            optional::objects_up_to_null(selector)
        }
        None => {
            let callee = super::named_address(call, ctx.isa)?;
            optional::strings_up_to_null(&ctx.symbols.function_name(callee))
        }
    };
    let null = |value: &Expr| matches!(value, Expr::Const(0, _));
    values.iter().position(null).filter(|_| takes_list)
}

/// Whether `value`, a float argument, is that of a float register, not of a word of the
/// stack.
fn in_float_register(value: &Expr) -> bool {
    !matches!(value, Expr::Load { width: 4, .. })
}

/// The precision of the float whose bits `value` is, as far as its width tells: a constant
/// of 32 bits may be of either.
fn precision_of_bits(value: &Expr, ctx: &Ctx<'_>) -> Option<Precision> {
    let bits = match value {
        Expr::Reg { index, .. } => ctx
            .known(*index)
            .declared
            .map_or(64, |declared| declared.bits),
        Expr::Load { width, .. } => u32::from(*width) * 8,
        Expr::Const(value, _) if *value == 0 || *value > u64::from(u32::MAX) => 64,
        _ => return None,
    };
    [Precision::Single, Precision::Double]
        .into_iter()
        .find(|precision| u32::from(precision.bits()) == bits)
}

/// For each value of a call, the precision of the number whose bits it passes.
fn numbers(call: &Stmt, values: &[Expr], ctx: &Ctx<'_>) -> Vec<Option<Precision>> {
    let mut numbers = vec![None; values.len()];
    let at = &call.at;
    let Some(Call {
        target, through, ..
    }) = call.call()
    else {
        return numbers;
    };
    // The arguments a Go function takes in floating-point registers are numbers, not their
    // bits.
    if through.is_none()
        && let Some(callee) = target.and_then(|target| ctx.ir.callee(target))
    {
        for &position in &callee.floats {
            if let Some(value) = values.get(position) {
                numbers[position] =
                    value_precision(value, ctx).or_else(|| precision_of_bits(value, ctx));
            }
        }
    }
    // The doubles in float registers and those a variadic function takes are passed as raw
    // bits.
    let doubles = at
        .as_ref()
        .and_then(|at| ctx.ir.calls.double_arguments.get(at));
    for position in doubles.into_iter().flatten() {
        if let Some(number) = numbers.get_mut(*position) {
            *number = Some(Precision::Double);
        }
    }
    // So are the floats of a callee, in an integer or a float register, which its name may tell
    // to be single.
    if let Some(floats) = super::named_address(call, ctx.isa)
        .and_then(|callee| ctx.ir.callee(callee)?.float_bits.as_ref())
    {
        for (number, precision) in numbers.iter_mut().zip(&floats.arguments) {
            *number = precision
                .map(|precision| precision.held(ctx.isa, ctx.ir.float_abi))
                .or(*number);
        }
    }
    numbers
}

/// The types of what a message passes, where nothing declares them.
pub(super) fn message_parameters(call: &Stmt, ctx: &Ctx<'_>) -> Vec<CType> {
    let Some(Call {
        args: Some(values), ..
    }) = call.call()
    else {
        return Vec::new();
    };
    let numbers = numbers(call, values, ctx);
    let types = values.iter().zip(numbers).map(|(value, number)| {
        match number.or_else(|| value_precision(value, ctx)) {
            Some(precision) => CType::Named(precision.name().to_owned()),
            None if print_value_at(value, ctx, 64, false).is_pointer() => {
                CType::pointer_to(CType::Void)
            }
            None => CType::U64,
        }
    });
    types.collect()
}

/// The function a message goes to that takes further arguments after those its selector
/// names: a constant format tells them, or the call passes some.
pub(super) fn message_prototype(call: &Stmt, ctx: &Ctx<'_>) -> Option<Prototype> {
    let sent = call.call()?;
    let message = sent.message?;
    let selector = ctx.symbols.objc_selectors.get(&message.selector?)?;
    let named = message.selector_position() + 1 + selector.matches(':').count();
    // Structures take several registers, and are no further arguments.
    let further = sent.args.as_ref().is_some_and(|args| args.len() > named)
        && (optional::takes_format(selector) || optional::objects_up_to_null(selector));
    if !sent.formatted && !further {
        return None;
    }
    let mut params = message_parameters(call, ctx);
    params.truncate(named);
    if optional::objects_up_to_null(selector) {
        params[named - 1] = CType::pointer_to(CType::Void);
    }
    Some(Prototype {
        params,
        parameter_names: Vec::new(),
        ret: CType::U64,
        variadic: true,
        format: sent.formatted.then_some(named - 1),
        scans: false,
    })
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
        self.noted_text(&self.converted(ctx))
    }

    /// The text of an argument whose parameter the definition of `callee` types.
    pub(super) fn open_text(&self, callee: &str, position: usize, ctx: &Ctx<'_>) -> String {
        let mut printed = self.converted(ctx);
        let text = whole(self.noted_text(&printed));
        if self.note.is_some() {
            printed.form = Form::Plain;
        }
        let open = match self.kind {
            Kind::Value | Kind::Memory | Kind::Undeclared { .. } => self.value.is_some(),
            Kind::Declared(_, known) => known.recovered,
            _ => false,
        };
        if open {
            super::open::argument(callee, position, &printed, text, &ctx.opened)
        } else {
            text
        }
    }

    fn converted(&self, ctx: &Ctx<'_>) -> Printed {
        let mut printed = match self.value {
            Some(value) => self.printed(value, ctx),
            None => Printed::new("0".to_owned(), Int::INT, ALL, 13),
        };
        if self.untyped
            && !matches!(&printed.kind, ValueKind::Pointer(Some(target))
                if target.unqualified() == CType::Void)
        {
            printed = printed.pointing(&CType::Void);
        }
        printed
    }

    fn noted_text(&self, printed: &Printed) -> String {
        match &self.note {
            // A selector that prints as a text shows its name.
            Some(note) if !printed.text.starts_with('"') => {
                format!("{} /* {note} */", printed.text)
            }
            _ => printed.text.clone(),
        }
    }

    fn printed(&self, value: &Expr, ctx: &Ctx<'_>) -> Printed {
        // A vector in one register.
        if let Expr::Apply {
            op: vlk_ir::ir::Operation::Results,
            args,
        } = value
        {
            let ty = CType::vector(args.len() as u64 * 8);
            return Printed::opaque(super::composites::gathered(&ty, args, ctx), 13);
        }
        let plain = || match self.number {
            Some(precision) => float(value, precision, ctx),
            None => in_both_words(value, argument(value, ctx), ctx),
        };
        match &self.kind {
            Kind::List { taken: true, .. } => Printed::opaque(variadic::handed(value, ctx), 13),
            Kind::List {
                ty: Some(ty @ CType::Pointer(target)),
                ..
            } => Printed::pointer(
                format!("({ty}){}", variadic::pointer(value, ctx)),
                12,
                Some(target.as_ref().clone()),
            ),
            Kind::List { .. } => Printed::opaque(variadic::address(value, ctx), 12),
            Kind::Memory => {
                let ty = CType::pointer_to(CType::Named("const void".to_owned()));
                conformed(value, print_address(value, ctx), Some(&ty), ctx)
            }
            Kind::Declared(ty, known) => match (ty.precision(), self.number) {
                (Some(precision), _) => {
                    float_argument(value, precision, in_float_register(value), ctx)
                }
                (None, Some(precision)) if keeps_own_text(value, ty, *known, ctx) => {
                    float(value, precision, ctx)
                }
                _ => declared_argument(value, ty, *known, ctx),
            },
            Kind::Library { ty, retyped } => prototype_argument(value, ty, *retyped, ctx),
            Kind::Further(ty) => further_pointer(value, ty, ctx),
            Kind::Converted(conversion, model) => {
                converted(value, conversion, *model, ctx).unwrap_or_else(plain)
            }
            // On the stack of i386 a double takes the two words its bits do.
            Kind::Undeclared { .. }
                if ctx.isa == vlk_base::target::Isa::I386
                    && value_precision(value, ctx) == Some(Precision::Double) =>
            {
                float(value, Precision::Double, ctx)
            }
            Kind::Undeclared { convention, whole } => {
                extended_argument(value, plain(), *convention, *whole, ctx)
            }
            Kind::Value => plain(),
        }
    }
}

/// `value`, printed as `printed`, where C would pass the low word alone of one extended to two.
fn in_both_words(value: &Expr, printed: Printed, ctx: &Ctx<'_>) -> Printed {
    if vlk_arch::arch::register_pairs(ctx.isa)
        && matches!(value, Expr::SignExtend { width: 4, .. })
        && printed.kind == ValueKind::Integer
        && printed.ty.bits <= 32
    {
        printed.cast(64, true, 64)
    } else {
        printed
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
    let (Expr::Const(address, _), Some(Expr::Const(length, _))) = (value, next) else {
        return false;
    };
    ctx.strings
        .get(address)
        .is_some_and(|text| *length > text.len() as u64 + 1)
}

/// The low byte of `value` for a `_Bool` parameter, where the value may have other bits set:
/// several conventions leave those undefined, while C makes one of any nonzero value.
fn truth_value(value: &Expr, ty: &CType, ctx: &Ctx<'_>) -> Option<Printed> {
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
            ..
        } if matches!(rhs.as_ref(), Expr::Const(mask, _) if mask & 0xff == 0xff) => lhs,
        _ => value,
    };
    let low = Expr::bin(vlk_ir::ir::BinOp::And, low.clone(), Expr::number(0xff));
    Some(print_value_at(&low, ctx, 64, false))
}

/// Whether the parameter's type changes nothing about how `value` prints: that of a
/// recovered integer, which any integer is passed as.
fn keeps_own_text(value: &Expr, ty: &CType, known: ParameterTypes, ctx: &Ctx<'_>) -> bool {
    known.recovered
        && ty.integer().is_some()
        && !matches!(value, Expr::Reg { index, .. } if ctx.known(*index).go_word.is_some())
        && (ty.is_bool() || !print_value_at(value, ctx, 64, false).is_pointer())
}

/// How `value` prints as the argument of a parameter of type `ty`.
pub(super) fn declared_argument(
    value: &Expr,
    ty: &CType,
    known: ParameterTypes,
    ctx: &Ctx<'_>,
) -> Printed {
    if !known.unread
        && let Some(printed) = truth_value(value, ty, ctx)
    {
        return printed;
    }
    if keeps_own_text(value, ty, known, ctx) {
        // C keeps what the parameter holds, except that a `_Bool` tests the whole value.
        let bits = match ty.integer() {
            Some((bits, _)) if !ty.is_bool() => bits.max(32),
            _ => 64,
        };
        return print_value_at(value, ctx, bits, false);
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
        return print_declared_value(value, ctx, Some(declared));
    }
    // A recovered parameter pointing to a structure is declared untyped: which structure
    // only the definition beside it tells.
    let void = CType::pointer_to(CType::Void);
    let printed = print_value_at(value, ctx, 64, false);
    let recovered_structure = ty.pointee_struct().is_some_and(|name| {
        ctx.ir
            .types
            .structures
            .iter()
            .any(|structure| structure.name == name)
    });
    let pointer = if known.recovered && ty.pointee_struct().is_some() {
        if matches!(printed.kind, ValueKind::Pointer(Some(_))) {
            return printed;
        }
        &void
    } else if recovered_structure && !printed.is_pointer() {
        &void
    } else {
        ty
    };
    conformed(value, printed, Some(pointer), ctx)
}

/// `value` as a pointer past the named parameters, where C passes a plain 0 as an `int`.
fn further_pointer(value: &Expr, ty: &CType, ctx: &Ctx<'_>) -> Printed {
    if matches!(value, Expr::Const(0, _)) {
        return Printed::opaque(format!("({ty})0"), 12);
    }
    prototype_argument(value, ty, false, ctx)
}

/// How `value` prints as the argument of a library function's parameter
/// of type `ty`; `retyped` says the type is not the one the function's
/// standard prototype gives the parameter.
fn prototype_argument(value: &Expr, ty: &CType, retyped: bool, ctx: &Ctx<'_>) -> Printed {
    if let Some(precision) = ty.precision() {
        return float_argument(value, precision, in_float_register(value), ctx);
    }
    if let Some(printed) = truth_value(value, ty, ctx) {
        return printed;
    }
    // A newly typed pointer need not refer to a null-terminated byte string, and
    // memory a library function takes untyped may extend beyond the terminator.
    let untyped = ty.is_void_pointer();
    let preserve_address = (untyped || ty.is_pointer() && retyped)
        && value
            .place()
            .is_some_and(|address| ctx.strings.contains_key(&address));
    let printed = if preserve_address {
        print_address(value, ctx)
    } else {
        let bits = ty.integer().map_or(64, |(width, _)| width.max(32));
        print_value_at(value, ctx, bits, false)
    };
    conformed(value, printed, Some(ty), ctx)
}

/// `value`, printed as `printed`, for a parameter nothing declares, so that C passes an
/// `int` as it is. The ABI leaves the bits above one undefined unless the convention extends
/// it itself, so it is cast to the width of its register where the machine code extends its
/// sign, and an `unsigned int` where the callee reads the `whole` register.
fn extended_argument(
    value: &Expr,
    printed: Printed,
    convention: Convention,
    whole: bool,
    ctx: &Ctx<'_>,
) -> Printed {
    let extension = |ty| convention.argument_extension(ty);
    if vlk_arch::arch::pointer_bytes(ctx.isa) != 8 || printed.kind != ValueKind::Integer {
        return printed;
    }
    let extends = |ty| extension(ty).is_some_and(|extension| extension.width == 64);
    // Bits an `int` leaves undefined need no conversion that clears them.
    if !whole
        && !extends(&CType::U32)
        && !matches!(value, Expr::Const(..))
        && crate::render::int::value_width(value, ctx) <= 32
    {
        let word = print_value_at(value, ctx, 32, false);
        if word.kind == ValueKind::Integer && word.ty.bits <= 32 {
            return word;
        }
    }
    // A parameter handed on whole brings what its caller left above it.
    let handed_on = matches!(value, Expr::Reg { .. }
        if ctx.ir.declaration.params.iter().any(|param| param.name == printed.text));
    let signed = printed.ty == Int::INT
        && printed.exact == 64
        && printed.unsigned_bits() == ALL
        && !handed_on
        && !extends(&CType::I32);
    let unsigned = whole
        && printed.ty == Int::U32
        && printed.exact >= 64
        && !matches!(value, Expr::Const(..))
        && extension(&CType::U32).is_none_or(|extension| extension.width != 64 || extension.signed);
    if signed || unsigned {
        printed.cast(64, signed, 64)
    } else {
        printed
    }
}

/// The conversion a call's constant format makes of each value it converts, by the
/// value's position.
fn conversions(
    values: &[Expr],
    prototype: &Prototype,
    convention: Convention,
    ctx: &Ctx<'_>,
) -> FxHashMap<usize, (Conversion, vlk_arch::arch::DataModel)> {
    let Some(Expr::Const(address, _)) = prototype.format.and_then(|format| values.get(format))
    else {
        return FxHashMap::default();
    };
    let format = ctx.strings.get(address);
    let Some(format) = format.or_else(|| ctx.string_objects.get(address)) else {
        return FxHashMap::default();
    };
    let target = ctx
        .symbols
        .target_format
        .unwrap_or(vlk_base::target::Format::Elf);
    let model = vlk_arch::arch::DataModel::of(ctx.isa, target);
    let fixed = prototype.fixed();
    vlk_prototypes::prototypes::placed_conversions(
        format,
        prototype.scans,
        ctx.symbols.dialect,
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
) -> Option<Printed> {
    if !conversion.floating() {
        return format_argument(value, conversion, model, ctx);
    }
    if conversion.width.bytes(model) > 8 {
        return None;
    }
    let double = float(value, Precision::Double, ctx);
    Some(
        if conversion.width == vlk_prototypes::prototypes::Width::LongDouble {
            Printed::opaque(
                format!("(long double){}", double.within(12, false).text),
                12,
            )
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
) -> Option<Printed> {
    if conversion.ty.is_pointer() {
        let printed = print_value_at(value, ctx, 64, false);
        return (printed.kind == ValueKind::Integer)
            .then(|| further_pointer(value, &conversion.ty, ctx));
    }
    let bits = u32::from(conversion.width.bytes(model)) * 8;
    let printed = print_value_at(value, ctx, bits, true);
    if printed.kind != ValueKind::Integer {
        return None;
    }
    if printed.ty.bits == bits {
        return Some(printed);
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
    Some(Printed::new(
        format!("({ty}){}", printed.uncast(bits).within(12, false).text),
        Int::promoted(bits, true),
        bits,
        12,
    ))
}
