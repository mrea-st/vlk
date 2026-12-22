use super::{
    Ctx, Expr, Stmt, identity_output, pointer_function, pointer_type, precision, results,
    return_type,
};
use crate::render::interface::Interface;
use vlk_analysis::analysis::Passed;

/// The expression that names the function a call reaches; `named_syscall`
/// is the system call a wrapper function stands for.
fn callee_expression(call: &Stmt, named_syscall: Option<&str>, ctx: &Ctx<'_>) -> String {
    if let Some(callee) = ctx.virtual_tables.callee(call, ctx) {
        return callee;
    }
    let Stmt::Call {
        target,
        through,
        convention,
        ..
    } = call
    else {
        unreachable!("a call expression requires a call");
    };
    let word_type = if vlk_arch::arch::pointer_bytes(ctx.isa) == 4 {
        "uint32_t"
    } else {
        "uint64_t"
    };
    match (through, target) {
        _ if syscall(*convention) => {
            named_syscall.map_or_else(|| "syscall".to_owned(), |name| format!("linux_{name}"))
        }
        (Some(Expr::Load { addr, width, .. }), _)
            if *width == vlk_arch::arch::pointer_bytes(ctx.isa)
                && let Expr::Const(slot) = addr.as_ref()
                && let Some(name) = ctx.symbols.import_name(slot) =>
        {
            vlk_types::types::sanitize(name)
        }
        (Some(through), _) if let Some(function) = pointer_type(call, ctx) => {
            // A word that holds the pointer is no function.
            let printed = crate::render::expr::print_value_at(through, ctx, 64, false);
            let text = if printed.is_pointer() {
                super::super::render_value(through, ctx)
            } else {
                let pointer = vlk_types::types::CType::pointer_to(function.clone()).to_string();
                super::super::conformed(through, printed, Some(&pointer), ctx)
            };
            // A call binds tighter than any operator but a member's or an
            // element's access.
            if text.contains(char::is_whitespace)
                || text.starts_with(['*', '&', '(', '-', '!', '~'])
            {
                format!("({text})")
            } else {
                text
            }
        }
        (Some(through), _) => {
            let text = crate::render::expr::pointer_source(
                through,
                crate::render::expr::print_value_at(through, ctx, 64, false),
            )
            .text;
            let returned = results(call, ctx)
                .map_or_else(|| word_type.to_owned(), super::super::results::type_name);
            if text.contains(char::is_whitespace) {
                format!("(({returned} (*)())({text}))")
            } else {
                format!("(({returned} (*)()){text})")
            }
        }
        (None, Some(target)) => ctx.symbols.function_name(*target),
        (None, None) => format!(
            "(({} (*)())(uintptr_t){}())",
            results(call, ctx)
                .map_or_else(|| word_type.to_owned(), super::super::results::type_name),
            ctx.call_outputs.dynamic_target
        ),
    }
}

fn syscall(convention: vlk_types::types::Convention) -> bool {
    matches!(
        convention,
        vlk_types::types::Convention::SyscallI386
            | vlk_types::types::Convention::SyscallX86
            | vlk_types::types::Convention::SyscallArm
            | vlk_types::types::Convention::SyscallRiscv
            | vlk_types::types::Convention::SyscallMips
            | vlk_types::types::Convention::SyscallMips64
            | vlk_types::types::Convention::SyscallPowerPc
            | vlk_types::types::Convention::SyscallPowerPc64
    )
}

/// Whether the call prints as a cast to a function returning a machine word, which
/// is its result's type when no other is known.
pub(super) fn returns_word(call: &Stmt, ctx: &Ctx<'_>) -> bool {
    let Stmt::Call {
        target,
        through,
        convention,
        ..
    } = call
    else {
        return false;
    };
    if syscall(*convention) || ctx.virtual_tables.callee(call, ctx).is_some() {
        return false;
    }
    match (through, target) {
        (Some(Expr::Load { addr, width, .. }), _)
            if *width == vlk_arch::arch::pointer_bytes(ctx.isa)
                && let Expr::Const(slot) = addr.as_ref()
                && ctx.symbols.import_name(slot).is_some() =>
        {
            false
        }
        (Some(_), _) | (None, None) => true,
        (None, Some(_)) => false,
    }
}

/// The types of the function's own parameters in the order it declares
/// them, stack parameters at their positions and registers in between.
fn own_parameters(interface: &Interface) -> Vec<&vlk_types::types::CType> {
    let mut parameters = Vec::new();
    let mut registers = interface.params.iter();
    for position in 0..interface
        .params
        .len()
        .saturating_add(interface.stack_params.len())
    {
        if let Some(param) = interface
            .stack_params
            .iter()
            .find(|param| param.position == position)
        {
            parameters.push(&param.ty);
        } else if let Some(param) = registers.next() {
            parameters.push(&param.ty);
        }
    }
    parameters
}

/// Where an argument stands: the callee's name, the argument's position,
/// and whether the parameter types were recovered rather than declared.
struct ArgumentSite<'a> {
    callee: &'a str,
    position: usize,
    recovered: bool,
    /// The callee reads none of its parameters, whose types only take what
    /// its callers pass.
    unread: bool,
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
fn truth_value(value: &Expr, ty: &vlk_types::types::CType, ctx: &Ctx<'_>) -> Option<String> {
    let truth = matches!(ty, vlk_types::types::CType::Named(name)
        if name.split_whitespace().any(|word| matches!(word, "_Bool" | "bool")))
        && !ty.is_pointer();
    if !truth || crate::render::int::value_width(value, ctx) <= 8 {
        return None;
    }
    let printed = super::super::expr::print_value_at(value, ctx, 64, false);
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
    Some(super::super::expr::print_value_at(&low, ctx, 64, false).text)
}

/// How `value` prints as the argument of a parameter of type `ty`; `None`
/// keeps the text it has without the parameter's type.
fn declared_argument(
    value: &Expr,
    ty: &vlk_types::types::CType,
    site: &ArgumentSite<'_>,
    ctx: &Ctx<'_>,
) -> Option<String> {
    if !site.unread
        && let Some(text) = truth_value(value, ty, ctx)
    {
        return Some(text);
    }
    if site.recovered
        && let Some(precision) = precision(Some(ty))
    {
        return Some(super::super::expr::float_operand(
            value, precision, ctx, 0, false,
        ));
    }
    if site.recovered
        && ty.integer().is_some()
        && !matches!(value, Expr::Reg { index, .. } if ctx.go_word_types.contains_key(index))
        && (matches!(ty, vlk_types::types::CType::Named(name) if matches!(name.as_str(), "_Bool" | "bool"))
            || !super::super::expr::print_value_at(value, ctx, 64, false).is_pointer())
    {
        // A parameter of two words reads the bits above the first.
        return ty
            .integer()
            .filter(|(bits, _)| *bits > u32::from(vlk_arch::arch::pointer_bytes(ctx.isa)) * 8)
            .map(|_| super::super::expr::render_value_at(value, ctx, 64, false));
    }
    if let Some((bits, signed)) = ty.integer()
        && !ty.is_pointer()
    {
        let declared = super::super::expr::Declared {
            bits,
            signed,
            param: false,
            integer: true,
            truth: false,
        };
        return Some(super::super::expr::print_declared_value(value, ctx, Some(declared)).text);
    }
    // A recovered parameter pointing to a structure is declared untyped, as
    // the function's own output names the structure apart; a pointer typed
    // otherwise is converted to it explicitly, as the definition beside it
    // takes its own structure.
    if site.recovered && ty.pointee_struct().is_some() {
        let printed = super::super::expr::print_value_at(value, ctx, 64, false);
        if printed.is_pointer()
            && let Some(target) = super::super::naming::pointer_target(value, ctx)
            && target != vlk_types::types::CType::Void
        {
            if vlk_types::types::CType::pointer_to(target) == *ty {
                return Some(printed.text);
            }
            return Some(format!("(void *){}", printed.within(12, false).text));
        }
        return Some(super::super::conformed(value, printed, Some("void *"), ctx));
    }
    let recovered_structure = ty.pointee_struct().is_some_and(|name| {
        ctx.ir
            .structures
            .iter()
            .any(|structure| structure.name == name)
    });
    let printed = super::super::expr::print_value_at(value, ctx, 64, false);
    // These buffers carry a separate byte count.
    if ty.to_string() == "const void *"
        && printed.is_pointer()
        && printed.text.starts_with('"')
        && matches!(
            (site.callee, site.position),
            (
                "runtime_printstring" | "runtime_throw" | "runtime_convTstring",
                0
            ) | ("runtime_mapaccess1_faststr", 2)
        )
    {
        return Some(printed.text);
    }
    let pointer = if recovered_structure && !printed.is_pointer() {
        "void *".to_owned()
    } else {
        ty.to_string()
    };
    Some(super::super::conformed(value, printed, Some(&pointer), ctx))
}

/// How `value` prints as the argument of a library function's parameter
/// of type `ty`; `retyped` says the type is not the one the function's
/// standard prototype gives the parameter.
fn prototype_argument(
    value: &Expr,
    ty: &vlk_types::types::CType,
    retyped: bool,
    ctx: &Ctx<'_>,
) -> String {
    if let Some(precision) = precision(Some(ty)) {
        return super::super::expr::float_operand(value, precision, ctx, 0, false);
    }
    if let Some(text) = truth_value(value, ty, ctx) {
        return text;
    }
    let pointer = ty.is_pointer().then(|| ty.to_string());
    // A newly typed pointer need not refer to a null-terminated byte string, and
    // memory a library function takes untyped may extend beyond the terminator.
    let untyped = matches!(pointer.as_deref(), Some("void *" | "const void *"));
    let preserve_address = (untyped || pointer.is_some() && retyped)
        && matches!(value, Expr::Const(address) if ctx.strings.contains_key(address));
    let printed = if preserve_address {
        super::super::expr::print_address(value, ctx)
    } else {
        let bits = ty.integer().map_or(64, |(width, _)| width.max(32));
        super::super::expr::print_value_at(value, ctx, bits, false)
    };
    super::super::conformed(value, printed, pointer.as_deref(), ctx)
}

/// The selector a message send passes as `argument`, read from its slot
/// directly or through the register that holds it.
fn selector<'a>(argument: Option<&Expr>, ctx: &'a Ctx<'_>) -> Option<&'a String> {
    let slot = match argument {
        Some(Expr::Load { addr, width: 8, .. }) => match addr.as_ref() {
            Expr::Const(slot) => Some(*slot),
            _ => None,
        },
        Some(Expr::Reg { index, width: 64 }) => ctx.call_outputs.selector_slots.get(index).copied(),
        _ => None,
    };
    slot.and_then(|slot| ctx.symbols.objc_selectors.get(&slot))
}

/// How many leading arguments remain when the trailing ones the caller
/// left unset are dropped.
fn set_arguments(values: &[Expr]) -> usize {
    let unset = |value: &Expr| {
        matches!(
            value,
            Expr::Apply {
                op: vlk_ir::ir::Operation::Undefined,
                ..
            }
        )
    };
    values
        .iter()
        .rposition(|value| !unset(value))
        .map_or(0, |last| last + 1)
}

const UNKNOWN_ARGUMENTS: &str = "/* unknown call arguments */";

/// The address of the slot an import is called through, or that of the callee.
fn callee_address(call: &Stmt, ctx: &Ctx<'_>) -> Option<u64> {
    match call {
        Stmt::Call {
            through: Some(Expr::Load { addr, width, .. }),
            ..
        } if *width == vlk_arch::arch::pointer_bytes(ctx.isa) => match addr.as_ref() {
            Expr::Const(slot) => Some(*slot),
            _ => None,
        },
        Stmt::Call {
            target,
            through: None,
            ..
        } => *target,
        _ => None,
    }
}

pub(in crate::render) fn expression(call: &Stmt, ctx: &Ctx<'_>) -> String {
    let text = typed_expression(call, ctx);
    let text = if let Stmt::Call { at: Some(at), .. } = call
        && ctx.ir.undecided_calls.contains_key(at)
        && !text.contains(UNKNOWN_ARGUMENTS)
    {
        format!("{UNKNOWN_ARGUMENTS} {text}")
    } else {
        text
    };
    // A float returned as raw bits, in an integer or a float register, comes back as them.
    match call {
        Stmt::Call {
            target: Some(target),
            through: None,
            ..
        } => match ctx.ir.callee_float_bits.get(target) {
            Some((_, Some(precision))) => super::super::expr::float_bits(text, *precision).text,
            _ => text,
        },
        _ => text,
    }
}

fn typed_expression(call: &Stmt, ctx: &Ctx<'_>) -> String {
    if let Some(expression) = super::super::com_calls::expression(call, ctx) {
        return expression;
    }
    let Stmt::Call {
        target,
        through,
        args,
        convention,
        ..
    } = call
    else {
        unreachable!("a call expression requires a call");
    };
    if let Some(signature) = super::composites::signature(call, ctx) {
        let callee = callee_expression(call, None, ctx);
        let site = ArgumentSite {
            callee: &callee,
            position: 0,
            recovered: super::composites::recovered(signature, ctx.ir),
            unread: false,
        };
        let scalar = |value: &Expr, ty: &vlk_types::types::CType| match precision(Some(ty)) {
            Some(precision) => super::super::expr::float_operand(value, precision, ctx, 0, false),
            None => declared_argument(value, ty, &site, ctx)
                .unwrap_or_else(|| super::super::argument(value, ctx)),
        };
        if let Some((_, arguments)) = super::composites::arguments(call, signature, &scalar, ctx) {
            ctx.taken.borrow_mut().insert(callee.clone());
            let returns_used = call.call_outputs().iter().any(|output| {
                ctx.call_outputs.used(call, output) && !identity_output(call, output, ctx)
            });
            ctx.call_returns_used
                .borrow_mut()
                .entry(callee.clone())
                .and_modify(|seen| *seen |= returns_used)
                .or_insert(returns_used);
            return format!("{callee}({})", whole(arguments, ctx));
        }
    }
    let unknown_arguments = args.is_none() && ctx.isa == vlk_base::target::Isa::I386;
    let number = match args.as_ref().and_then(|values| values.first()) {
        Some(Expr::Const(number)) => {
            vlk_prototypes::prototypes::syscalls::name(*convention, *number)
        }
        _ => None,
    };
    let values = args;
    let mut args: Vec<String> = args
        .iter()
        .flatten()
        .map(|arg| super::super::argument(arg, ctx))
        .collect();
    // The last arguments of a Go function that takes some in
    // floating-point registers are numbers, not their bits.
    if through.is_none()
        && let Some(floats) = target.and_then(|target| ctx.ir.callee_floats.get(&target))
        && let Some(values) = values
        && let Some(first) = values.len().checked_sub(*floats)
    {
        for (text, value) in args.iter_mut().zip(values).skip(first) {
            if let Some(precision) = super::super::stmt::value_precision(value, ctx) {
                *text = super::super::expr::float_operand(value, precision, ctx, 0, false);
            }
        }
    }
    // A float passed as raw bits, in an integer or a float register, goes as them.
    if let Some((floats, _)) =
        callee_address(call, ctx).and_then(|callee| ctx.ir.callee_float_bits.get(&callee))
        && let Some(values) = values
    {
        for ((text, value), precision) in args.iter_mut().zip(values).zip(floats) {
            if let Some(precision) = precision {
                *text = super::super::expr::float_operand(value, *precision, ctx, 0, false);
            }
        }
    }
    // So do the parameters handed on in float registers.
    if let Stmt::Call { at: Some(at), .. } = call
        && let Some(floats) = ctx.ir.undecided_calls.get(at)
        && let Some(values) = values
    {
        for position in floats {
            if let (Some(text), Some(value)) = (args.get_mut(*position), values.get(*position)) {
                let double = vlk_types::types::Precision::Double;
                *text = super::super::expr::float_operand(value, double, ctx, 0, false);
            }
        }
    }
    let named_syscall = number.and_then(|name| match name {
        "read" | "write" => Some((name, 3)),
        "exit" | "exit_group" => Some((name, 1)),
        _ => None,
    });
    if let Some((_, count)) = named_syscall {
        args.remove(0);
        args.truncate(count);
    } else if let (Some(name), Some(first)) = (number, args.first_mut()) {
        *first = format!("{first} /* SYS_{name} */");
    }
    let callee = callee_expression(call, named_syscall.map(|(name, _)| name), ctx);
    let returns_used = call
        .call_outputs()
        .iter()
        .any(|output| ctx.call_outputs.used(call, output) && !identity_output(call, output, ctx));
    if !callee.contains(['(', ')', ' ', '*'])
        && !callee.starts_with("__builtin_")
        && pointer_function(call, ctx).is_none()
    {
        ctx.taken.borrow_mut().insert(callee.clone());
        ctx.call_returns_used
            .borrow_mut()
            .entry(callee.clone())
            .and_modify(|seen| *seen |= returns_used)
            .or_insert(returns_used);
    }
    let semantic_name = if through.is_none() {
        target
            .and_then(|target| ctx.symbols.original_functions.get(&target))
            .map(|name| vlk_types::types::sanitize(name))
    } else {
        None
    };
    let own = through.is_none() && *target == Some(ctx.ir.addr);
    if !unknown_arguments
        && through.is_none()
        && !target.is_some_and(|address| ctx.callee_signatures.contains_key(&address))
        && let Some(types) = target.and_then(|address| ctx.symbols.unused_parameters.get(&address))
    {
        while args.len() < types.params.len() {
            args.push("0".into());
        }
        if !types
            .params
            .iter()
            .any(vlk_types::types::promoted_parameter)
        {
            return format!("{callee}({})", whole(args, ctx));
        }
    }
    let recovered_parameters = target
        .and_then(|address| ctx.symbols.unused_parameters.get(&address))
        .filter(|types| {
            types
                .params
                .iter()
                .any(vlk_types::types::promoted_parameter)
        });
    let promoted_parameters =
        target.and_then(|address| ctx.symbols.function_parameters.get(&address));
    let virtual_signature = ctx.virtual_tables.signature(call, ctx);
    let parameters: Option<Vec<&vlk_types::types::CType>> =
        if let Some(signature) = virtual_signature {
            Some(signature.params.iter().map(|(_, ty)| ty).collect())
        } else if let Some((params, _)) = pointer_function(call, ctx) {
            Some(params.iter().collect())
        } else if own {
            if let Some(plan) = ctx.abi {
                Some(plan.params.iter().map(|(_, ty)| ty).collect())
            } else {
                Some(own_parameters(ctx.interface))
            }
        } else {
            target
                .and_then(|target| ctx.callee_signatures.get(&target))
                .map(|signature| signature.params.iter().map(|(_, ty)| ty).collect())
                .or_else(|| recovered_parameters.map(|types| types.params.iter().collect()))
                .or_else(|| promoted_parameters.map(|types| types.iter().collect()))
        };
    let recovered = virtual_signature.is_none()
        && !own
        && !target.is_some_and(|address| ctx.callee_signatures.contains_key(&address))
        && (recovered_parameters.is_some() || promoted_parameters.is_some());
    // A callee whose declaration is known takes each argument as the type
    // it declares: an integer converts to its parameter's width as C
    // converts it, and a pointer is passed as one.
    if (through.is_none() || virtual_signature.is_some() || pointer_function(call, ctx).is_some())
        && let Some(parameters) = &parameters
        && parameters.len() == args.len()
    {
        let arguments = args.iter_mut().zip(values.iter().flatten()).zip(parameters);
        for (position, ((text, value), ty)) in arguments.enumerate() {
            let site = ArgumentSite {
                callee: semantic_name.as_deref().unwrap_or(&callee),
                position,
                recovered,
                unread: recovered && recovered_parameters.is_some(),
            };
            if let Some(argument) = declared_argument(value, ty, &site, ctx) {
                *text = argument;
            }
        }
    } else if let Some(prototype) = ctx.symbols.library_prototypes.get(&callee).or_else(|| {
        vlk_prototypes::prototypes::of(
            semantic_name.as_deref().unwrap_or(&callee),
            ctx.symbols.target_format == Some(vlk_base::target::Format::MachO),
        )
    }) {
        let fallback = vlk_prototypes::prototypes::of(
            semantic_name.as_deref().unwrap_or(&callee),
            ctx.symbols.target_format == Some(vlk_base::target::Format::MachO),
        );
        for (index, ((text, value), ty)) in args
            .iter_mut()
            .zip(values.iter().flatten())
            .zip(&prototype.params)
            .enumerate()
        {
            let retyped = ctx.symbols.library_prototypes.contains_key(&callee)
                && fallback.and_then(|prototype| prototype.params.get(index)) != Some(ty);
            *text = prototype_argument(value, ty, retyped, ctx);
        }
        if let Some(values) = values {
            format_arguments(&mut args, values, prototype, *convention, ctx);
        }
    } else {
        for (position, (text, value)) in args.iter_mut().zip(values.iter().flatten()).enumerate() {
            // On the stack of i386 a double takes the two words its bits do.
            let double = vlk_types::types::Precision::Double;
            if ctx.isa == vlk_base::target::Isa::I386
                && super::super::stmt::value_precision(value, ctx) == Some(double)
            {
                *text = super::super::expr::float_operand(value, double, ctx, 0, false);
                continue;
            }
            let wide = through.is_none()
                && target
                    .is_some_and(|target| ctx.ir.wide_parameters.contains(&(target, position)));
            if let Some(whole) = extended_argument(value, text, *convention, ctx).or_else(|| {
                wide.then(|| zero_extended_argument(value, text, *convention, ctx))
                    .flatten()
            }) {
                *text = whole;
            }
        }
    }
    if through.is_none()
        && let (Some(target), Some(values)) = (target, values)
    {
        for (position, (text, value)) in args.iter_mut().zip(values).enumerate() {
            if ctx.ir.untyped_parameters.contains(&(*target, position))
                && longer_than_literal(value, values.get(position + 1), ctx)
            {
                let address = super::super::expr::print_address(value, ctx);
                *text = super::super::conformed(value, address, Some("const void *"), ctx);
            }
        }
    }
    // A callee not known to take a list gets its address as it declares it.
    for (position, (text, value)) in args.iter_mut().zip(values.iter().flatten()).enumerate() {
        if !vlk_ir::ir::va_list::is_list(value) {
            continue;
        }
        let name = super::super::variadic::list_name(ctx);
        *text = if super::super::variadic::takes_list(call, ctx.symbols) == Some(position) {
            name
        } else {
            parameters
                .as_ref()
                .and_then(|parameters| parameters.get(position))
                .filter(|ty| ty.is_pointer())
                .map_or_else(
                    || super::super::variadic::address(ctx),
                    |ty| format!("({ty}){name}"),
                )
        };
    }
    // A list left as the frame object it is has a type of its own; where
    // `va_list` is a structure, no cast makes it one.
    let list = super::super::variadic::takes_list(call, ctx.symbols).filter(|position| {
        values
            .as_ref()
            .and_then(|values| values.get(*position))
            .is_none_or(|value| !vlk_ir::ir::va_list::is_list(value))
    });
    let unlike_list = list.is_some() && super::super::variadic::is_structure(ctx.ir, ctx.symbols);
    if !unlike_list
        && let Some(text) = list.and_then(|position| args.get_mut(position))
        && !text.starts_with("(void *)")
    {
        *text = format!("(void *)({text})");
    }
    if callee == "objc_msgSend"
        && let Some(selector) = selector(values.as_ref().and_then(|args| args.get(1)), ctx)
        && let Some(text) = args.get_mut(1)
    {
        *text = format!("{text} /* @selector({selector}) */");
    }
    let prototype = ctx.symbols.library_prototypes.get(&callee).or_else(|| {
        vlk_prototypes::prototypes::of(
            semantic_name.as_deref().unwrap_or(&callee),
            ctx.symbols.target_format == Some(vlk_base::target::Format::MachO),
        )
        .filter(|prototype| {
            return_type(call, ctx) == Some(&prototype.ret)
                || (return_type(call, ctx).is_none() && !returns_used)
        })
    });
    let unmatched = if unknown_arguments {
        Some(return_type(call, ctx).unwrap_or(&vlk_types::types::CType::U64))
    } else if own
        && parameters
            .as_ref()
            .is_some_and(|params| params.len() != args.len())
    {
        Some(&ctx.interface.ret_type)
    } else if unlike_list
        || prototype.is_none()
            && super::super::support::header_declares_import(&callee, ctx.symbols)
    {
        Some(return_type(call, ctx).unwrap_or(&vlk_types::types::CType::U64))
    } else if let Some(prototype) = prototype
        && (args.len() < prototype.params.len()
            || (!prototype.variadic && args.len() != prototype.params.len()))
    {
        Some(&prototype.ret)
    } else {
        None
    };
    let callee = if let Some(ret) = unmatched {
        let ret = results(call, ctx).map_or_else(
            || ret.clone(),
            |count| vlk_types::types::CType::Named(super::super::results::type_name(count)),
        );
        let pointer = super::super::declaration(&ret, "(*)()");
        format!("/* unresolved call signature */ (({pointer}){callee})")
    } else {
        callee
    };
    if unknown_arguments {
        return format!("{UNKNOWN_ARGUMENTS} {callee}()");
    }
    // Where nothing declares how many arguments the callee takes, the
    // last registers the caller left unset pass none.
    if parameters.is_none()
        && !own
        && through.is_none()
        && let Some(values) = values
        && values.len() == args.len()
    {
        args.truncate(set_arguments(values));
    }
    if recovered
        && let Some(order) = target.and_then(|address| ctx.symbols.function_orders.get(&address))
        && let Some(values) = values
        && values.len() == args.len()
        && Passed::cover(order, args.len())
    {
        args = order
            .iter()
            .map(|passed| match passed {
                Passed::Argument(at) => args[*at].clone(),
                Passed::Structure(ty, words) => {
                    super::composites::gathered(ty, &values[words.clone()], ctx)
                }
            })
            .collect();
    }
    format!("{callee}({})", whole(args, ctx))
}

/// `value`, printed as `text`, cast to the width of its register where the
/// machine code extends its sign and C would pass an `int`: nothing declares
/// the parameter, so C does not convert to it, and the ABI leaves the bits
/// above an `int` undefined unless the convention extends one itself.
fn extended_argument(
    value: &Expr,
    text: &str,
    convention: vlk_types::types::Convention,
    ctx: &Ctx<'_>,
) -> Option<String> {
    let format = ctx
        .symbols
        .target_format
        .unwrap_or(vlk_base::target::Format::Elf);
    if vlk_arch::arch::pointer_bytes(ctx.isa) != 8
        || convention
            .argument_extension(&vlk_types::types::CType::I32, format)
            .is_some_and(|extension| extension.width == 64)
    {
        return None;
    }
    // A parameter handed on whole brings what its caller left above it.
    if matches!(value, Expr::Reg { .. }) && ctx.ir.params.iter().any(|param| param.name == text) {
        return None;
    }
    let printed = super::super::expr::print_value_at(value, ctx, 64, false);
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
    convention: vlk_types::types::Convention,
    ctx: &Ctx<'_>,
) -> Option<String> {
    let format = ctx
        .symbols
        .target_format
        .unwrap_or(vlk_base::target::Format::Elf);
    if matches!(value, Expr::Const(_))
        || convention
            .argument_extension(&vlk_types::types::CType::U32, format)
            .is_some_and(|extension| extension.width == 64 && !extension.signed)
    {
        return None;
    }
    let printed = super::super::expr::print_value_at(value, ctx, 64, false);
    let narrow = printed.kind == crate::render::int::ValueKind::Integer
        && printed.ty == crate::render::int::Int::promoted(32, false)
        && printed.exact >= 64;
    (narrow && printed.text == text).then(|| printed.cast(64, false, 64).text)
}

/// The values a call passes for the conversions of its constant format, each
/// as the type it converts, as C converts no argument to it: a floating one
/// as a double, or a `long double`, which is one on targets where it is no
/// wider.
fn format_arguments(
    args: &mut [String],
    values: &[Expr],
    prototype: &vlk_prototypes::prototypes::Prototype,
    convention: vlk_types::types::Convention,
    ctx: &Ctx<'_>,
) {
    use vlk_prototypes::prototypes::{Dialect, Width};
    let Some(Expr::Const(address)) = prototype.format.and_then(|format| values.get(format)) else {
        return;
    };
    let Some(format) = ctx.strings.get(address) else {
        return;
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
    let Some(unnamed) = vlk_prototypes::prototypes::placed_conversions(
        format,
        prototype.scans,
        dialect,
        convention,
        model,
    ) else {
        return;
    };
    let fixed = prototype.fixed();
    if fixed + unnamed.len() != args.len() {
        return;
    }
    let passed = args[fixed..].iter_mut().zip(&values[fixed..]).zip(&unnamed);
    for ((text, value), conversion) in passed {
        if !conversion.floating() {
            if let Some(converted) = format_argument(value, conversion, model, ctx) {
                *text = converted;
            }
            continue;
        }
        if conversion.width.bytes(model) > 8 {
            continue;
        }
        let double = super::super::expr::float_operand(
            value,
            vlk_types::types::Precision::Double,
            ctx,
            0,
            false,
        );
        *text = if conversion.width == Width::LongDouble {
            format!("(long double)({double})")
        } else {
            double
        };
    }
}

/// `value` as the integer or the pointer `conversion` takes; `None` keeps the
/// text it has as a pointer or as a value whose type the printer does not
/// follow.
fn format_argument(
    value: &Expr,
    conversion: &vlk_prototypes::prototypes::Conversion,
    model: vlk_arch::arch::DataModel,
    ctx: &Ctx<'_>,
) -> Option<String> {
    use crate::render::int::ValueKind;
    if conversion.ty.is_pointer() {
        let printed = super::super::expr::print_value_at(value, ctx, 64, false);
        return (printed.kind == ValueKind::Integer)
            .then(|| prototype_argument(value, &conversion.ty, false, ctx));
    }
    let bits = u32::from(conversion.width.bytes(model)) * 8;
    let printed = super::super::expr::print_value_at(value, ctx, bits, true);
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

fn whole(arguments: Vec<String>, ctx: &Ctx<'_>) -> String {
    arguments
        .into_iter()
        .map(|argument| super::super::naming::whole(argument, ctx))
        .collect::<Vec<_>>()
        .join(", ")
}
